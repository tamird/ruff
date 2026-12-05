use std::cell::{Cell, RefCell};
use std::marker::PhantomData;
use std::ops::{ControlFlow, Range};

use indexmap::map::Slice;
use ruff_index::Idx;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

use crate::types::constraints::PathBoundSolution;
use crate::types::constraints::paths::PathAssignments;
use crate::types::constraints::projection::{ProjectionTypeBudget, SolutionBudget};
use crate::types::constraints::resolution::{SolutionType, resolve_solution};
use crate::types::constraints::sequents::SequentMap;
use crate::types::constraints::support::Support;
use crate::types::constraints::variables::{
    AtomicConstraint, ConcreteEquivalenceBound, Constraint, ConstraintProvenance,
    UnsatisfiableBound, UnspecializedTypeVarPolicy,
};
use crate::types::constraints::{
    ALWAYS_FALSE, ALWAYS_TRUE, Assignment, AtomicConstraintId, BoundedSolutionLimits,
    CandidateResidual, CandidateSearch, CandidateSolution, CandidateSolutions,
    CandidateTypeVarSolution, CandidateTypeVarSolver, ConstraintFailureEvidence, ConstraintId,
    ConstraintSet, ConstraintSetBuilder, ConstraintSetStorage, ConstructionBudget, EvidenceSource,
    InteriorNodeData, Node, NodeId, OwnedConstraintSet, OwnedConstraintSetBuilder, ProjectionError,
    SolutionContext, SolutionLimits, SolutionValidity, SolutionViolation, SolutionViolationKind,
    SourceOrderId, TypeVarId, TypeVarSolution, continue_if_ok,
};
use crate::types::typevar::{
    TypeVarBoundOrConstraints, TypeVarConstraints, TypeVarDomain, TypeVarSet,
};
use crate::types::visitor::any_over_type_expanding_aliases;
use crate::types::{BoundTypeVarIdentity, BoundTypeVarInstance, Type, UnionType, any_over_type};
use crate::{Db, FxIndexMap, FxIndexSet, ProgramEnvironment};

/// A callback used by [`visit_node_and_then`][SolutionWalker::visit_node_and_then] to determine
/// whether we've already processed a node in an equivalent situation. If so, we don't need to
/// reproduce whatever results we calculated previously, and can return early.
///
/// If you are performing a BDD walk where you always want to process every node, use the
/// [`never_cache`] callback.
///
/// The "in an equivalent situation" part is important. We will often encounter the same BDD node
/// multiple times when walking a BDD, and how we interpret that node will depend on which other
/// nodes we've already processed on this path, and what partial solution we've calculated so far
/// for those other nodes. When constructing a cache key, you should take into account both `path`
/// and `node`.
///
/// Returns `true` if this is the first time we've seen this node in this situation, and should
/// process it. Returns `false` if this is _not_ the first time we've seen them, and can reuse any
/// cached results.
type ProcessNode<'a, 'db, 'budget, B, R> = dyn Fn(
        &mut SolutionWalker<'db, 'budget>,
        &mut ConstraintSetStorage<'db>,
        &mut PathAssignments,
        Polarity,
        NodeId,
    ) -> ControlFlow<B, R>
    + 'a;

type CheckCache<'a, 'db, 'budget, B> = dyn Fn(
        &mut SolutionWalker<'db, 'budget>,
        &mut ConstraintSetStorage<'db>,
        &mut PathAssignments,
        Polarity,
        NodeId,
    ) -> ControlFlow<B, bool>
    + 'a;

/// A [`CheckCache`] callback that never caches anything, and always processes every node
/// encountered when walking a BDD.
fn never_cache<'db, 'budget, B>(
    _this: &mut SolutionWalker<'db, 'budget>,
    _storage: &mut ConstraintSetStorage<'db>,
    _path: &mut PathAssignments,
    _polarity: Polarity,
    _node: NodeId,
) -> ControlFlow<B, bool> {
    ControlFlow::Continue(true)
}

/// A callback used by [`visit_node_and_then`][SolutionWalker::visit_node_and_then] to determine
/// whether the current node can affect the partial solution that we've calculated so far for the
/// current path. If not, we don't need to descend into the node's subtree, and can return early.
///
/// If you are performing a BDD walk where you always want to process every node, use the
/// [`never_prune`] callback.
///
/// The current node and its descendents have a fixed set of constraints and typevars that they
/// check. (We track this in the node's _support_, so that we don't have to calculate it on the
/// fly.) If those typevars are not inferable, and there are no cross-typevar relationships between
/// them and any other inferable typevars, then this node's subtree cannot possibly affect the
/// current solution. There is one exception: if there is no possible way to satisfy the current
/// node, that contradiction does "carry through" and invalidate the current solution.
///
/// Together, this gives three possible outcomes:
///
/// - We can skip this node's subtree, because the current solution is valid, and the subtree
///   cannot affect that solution. ([`PathIs::Satisfied`])
/// - We can skip this node's subtree, because the subtree is unsatisfiable, and the so the overall
///   solution is invalid. ([`PathIs::Unsatisfied`])
/// - The node's subtree can affect the current solution, and so we have to descend into the
///   subtree to determine which extensions of the current solution are valid.
///   ([`PathIs::Uncertain`])
type PrunePath<'a, 'db, 'budget, B> = dyn Fn(
        &mut SolutionWalker<'db, 'budget>,
        &mut ConstraintSetStorage<'db>,
        &mut PathAssignments,
        Polarity,
        NodeId,
    ) -> ControlFlow<B, PathIs>
    + 'a;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum PathIs {
    /// The current path is already satisfied, and the current node (and its descendants) cannot
    /// affect the solution.
    Satisfied,
    /// The current path is currently satisfied, but all paths from the current node introduce
    /// contradictions that make it unsatisfied.
    Unsatisfied,
    /// This subtree contains no certified path, but some branches remain unresolved.
    Incomplete,
    /// The current path is currently satisfied, but the current node can influence the solutions
    /// that we report, and so we must walk its outgoing edges in full.
    Uncertain,
}

/// A [`PrunePath`] callback that never prunes anything, and always processes the descendants of
/// every node encountered when walking a BDD.
fn never_prune<'db, 'budget, B>(
    _this: &mut SolutionWalker<'db, 'budget>,
    _storage: &mut ConstraintSetStorage<'db>,
    _paths: &mut PathAssignments,
    _polarity: Polarity,
    _node: NodeId,
) -> ControlFlow<B, PathIs> {
    ControlFlow::Continue(PathIs::Uncertain)
}

/// A callback that is invoked by [`visit_node_and_then`][SolutionWalker::visit_node_and_then]
/// whenever a satisfied path to the `true` terminal is found.
type ProcessSatisfied<'a, 'db, 'budget, B> = dyn Fn(
        &mut SolutionWalker<'db, 'budget>,
        &mut ConstraintSetStorage<'db>,
        &mut PathAssignments,
    ) -> ControlFlow<B>
    + 'a;

/// Whether [`SolutionWalker`] walks a BDD or its negation. (We can walk the negation of a BDD
/// lazily, which is more efficient than actually constructing the negation and then walking it
/// normally.)
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum Polarity {
    Positive,
    Negative,
}

type ExploredNodeKey = (
    Polarity,
    NodeId,
    Box<[(Assignment<AtomicConstraintId>, AtomicConstraintId)]>,
);

/// Whether a path was proved satisfiable, refuted, or requires a proof we cannot complete.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Satisfiability {
    Satisfiable,
    Unsatisfiable,
    Incomplete,
}

enum ExistentialProof {
    Satisfiable,
    Unsatisfiable,
    /// These whole-witness conditions imply existence, but do not cover the outer path.
    Incomplete {
        covered: NodeId,
    },
}

enum Break {
    Limits(ProjectionError),
    EarlyBreak,
}

impl From<ProjectionError> for Break {
    fn from(error: ProjectionError) -> Self {
        Self::Limits(error)
    }
}

impl Break {
    #[track_caller]
    fn expect_limits(self) -> ProjectionError {
        match self {
            Break::Limits(b) => b,
            Break::EarlyBreak => panic!("EarlyBreak should not leak"),
        }
    }
}

pub(super) struct SolutionWalker<'db, 'budget> {
    source_orders: FxIndexSet<AtomicConstraintId>,
    /// The logical relation being solved, independent of traversal polarity. Used for replay
    /// and to recover original upper bounds for diagnostics, since projected paths can contain
    /// derived bounds that obscure the original evidence.
    original_node: NodeId,
    original_source_order: Option<SourceOrderId>,
    inferable: TypeVarSet<'db>,
    context: SolutionContext<'budget, 'db>,
    /// Number of valid candidates still needed, if the caller can stop early.
    remaining_valid: Option<usize>,
    /// How many rejected paths can be rechecked within the traversal budget.
    remaining_failed_paths: Option<usize>,

    inferable_support: Support,
    positive_locals: Support,
    /// Typevars whose declarations are checked by the root validation pass. Derived
    /// relations can introduce additional scoped locals after this pass is prepared.
    validation_support: Option<Support>,
    negative_scopes: Vec<ConstraintId>,

    declared_constraint_solutions: FxHashMap<BoundTypeVarIdentity<'db>, Type<'db>>,

    /// Different paths often share atoms. Cache only facts that are independent
    /// of the path, and compute them lazily so pruned paths do no extra work.
    candidate_subjects: FxHashMap<AtomicConstraintId, [Option<BoundTypeVarInstance<'db>>; 2]>,

    /// Whether each lower bound contains a type variable after expanding type aliases.
    symbolic_lowers: FxHashMap<Type<'db>, bool>,

    /// Nodes that we have already explored. We can't cache this only on the node ID, since the
    /// constraints that are in scope when we encounter the node can affect how we interpret its
    /// downstream edges. Even assignments to variables absent from the remaining subtree
    /// can determine whether a solution satisfies the variables' declared bounds.
    explored_nodes: FxHashSet<ExploredNodeKey>,

    /// Nodes that we have already checked the satisfiability of.
    node_is_satisfiable_on_path_cache: FxHashMap<(usize, ExploredNodeKey), bool>,
    ordinary_proof_contexts: Vec<OrdinaryProofContext<'db>>,

    /// Candidate solutions for each satisfiable path in the BDD.
    ///
    /// We check each path against the declared bounds and constraints of the typevars in scope.
    /// A satisfiable path that violates a declaration can still produce a candidate whose
    /// [`validity`][CandidateSolution::validity] is [`Invalid`][SolutionValidity::Invalid].
    pending: Vec<PendingCandidateSolution<'db>>,
    /// Some branches could not be certified or refuted. Their absence from `pending` must
    /// not be mistaken for a complete enumeration of the solutions.
    incomplete: bool,
    /// Boolean proof needs logical domain alternatives. Candidate collection instead leaves
    /// finite-domain preference and gradual families to post-body validation.
    proving_satisfiability: bool,
    /// Cumulative temporary witness types in this walk, including nested queries and
    /// backtracking. Projections separately account for types retained in their result.
    witness_budget: ProjectionTypeBudget,

    unspecialized_type_var_policy: UnspecializedTypeVarPolicy,

    _phantom: PhantomData<&'db ()>,
}

struct PendingCandidateSolution<'db> {
    /// The candidate solution for a satisfiable path in the BDD
    candidate: CandidateSolution<'db>,

    /// The `source_orders` of the constraints in the path that this candidate solution was created
    /// from. We retain this so that our final result is sorted in a stable order.
    source_orders: Vec<usize>,
}

impl<'db, 'budget> SolutionWalker<'db, 'budget> {
    pub(super) fn for_node(
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        source_orders: FxIndexSet<AtomicConstraintId>,
        inferable: TypeVarSet<'db>,
        context: SolutionContext<'budget, 'db>,
        (original_node, original_source_order): (NodeId, Option<SourceOrderId>),
    ) -> (Self, PathAssignments) {
        // Sequent discovery must also happen in source order. Sorting the collected paths is
        // too late: sequent pairs are not commutative, and TDD traversal order can otherwise
        // discard gradual evidence before solution extraction.
        let path = original_node.path_assignments(db, env, storage, &source_orders);
        let captures = inferable.captured_typevars(db, storage, || path.discovered_constraints());
        let inferable = inferable.merge(db, captures);
        let inferable_support = if inferable == TypeVarSet::All {
            storage
                .node_support(original_node)
                .cloned()
                .unwrap_or_default()
        } else {
            Support::from_typevar_set(db, storage, inferable)
        };
        let walker = Self {
            source_orders,
            original_node,
            original_source_order,
            inferable,
            context,
            remaining_valid: None,
            remaining_failed_paths: None,
            inferable_support,
            positive_locals: Support::default(),
            validation_support: None,
            negative_scopes: Vec::new(),
            declared_constraint_solutions: FxHashMap::default(),
            candidate_subjects: FxHashMap::default(),
            symbolic_lowers: FxHashMap::default(),
            explored_nodes: FxHashSet::default(),
            node_is_satisfiable_on_path_cache: FxHashMap::default(),
            ordinary_proof_contexts: Vec::new(),
            pending: Vec::default(),
            unspecialized_type_var_policy: UnspecializedTypeVarPolicy::Ignore,
            incomplete: false,
            proving_satisfiability: false,
            witness_budget: ProjectionTypeBudget::new(SolutionBudget::default().type_terms),
            _phantom: PhantomData,
        };
        (walker, path)
    }

    pub(super) fn limits(&self) -> SolutionLimits<'budget> {
        self.context.limits
    }

    pub(super) fn with_search(mut self, search: CandidateSearch) -> Self {
        self.remaining_valid = match search {
            CandidateSearch::All(_) => None,
            CandidateSearch::FirstValid(limit) => Some(limit),
        };
        self
    }

    pub(super) fn with_unspecialized_type_var_policy(
        mut self,
        unspecialized_type_var_policy: UnspecializedTypeVarPolicy,
    ) -> Self {
        self.candidate_subjects.clear();
        self.unspecialized_type_var_policy = unspecialized_type_var_policy;
        self
    }

    /// Returns an iterator of the positive and negative constraints on the current path
    fn constrained_assignments(
        path: &PathAssignments,
    ) -> impl Iterator<Item = AtomicConstraintId> + Clone {
        path.assignments
            .iter()
            .filter_map(|(assignment, _)| assignment.as_constrained())
    }
}

impl<'db, 'budget> SolutionWalker<'db, 'budget> {
    /// With every atom on this path false, the diagram reaches its false terminal.
    /// Add those assignments to the path and check whether they can hold together.
    fn has_all_negative_counterexample(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        atoms: &[AtomicConstraintId],
    ) -> ControlFlow<ProjectionError, bool> {
        for atom in atoms {
            if !continue_if_ok(path.assume(
                db,
                env,
                storage,
                self.inferable,
                atom.when_false(),
                self.unspecialized_type_var_policy,
                self.context.limits.construction,
            ))? {
                return ControlFlow::Continue(false);
            }
        }
        let candidate = self.pending_candidate_solution(
            db,
            env,
            storage,
            path,
            self.inferable,
            &Support::default(),
            None,
        )?;
        ControlFlow::Continue(candidate.is_some())
    }

    pub(super) fn is_never_satisfied(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        polarity: Polarity,
    ) -> ControlFlow<ProjectionError, Satisfiability> {
        let node = self.original_node;
        // Bounded callers account for each visit in the exact traversal.
        if polarity == Polarity::Negative
            && self.context.limits.traversal.is_none()
            && let Some(atoms) = node.all_negative_path_to_false(storage)
        {
            let snapshot = path.snapshot();
            if self.has_all_negative_counterexample(db, env, storage, path, &atoms)? {
                return ControlFlow::Continue(Satisfiability::Satisfiable);
            }
            // Keep discovered rules for the fallback, as when backtracking to a sibling.
            path.truncate(&snapshot);
        }
        self.node_is_satisfiable_on_path(db, env, storage, path, polarity, node, None)
    }

    /// Visit a BDD node and all of its descendants. We will add pending candidate solutions for
    /// any satisfiable path we discover from the node.
    #[expect(clippy::too_many_arguments)]
    pub(super) fn visit_node(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        all_typevars: Option<&Support>,
        polarity: Polarity,
        node: NodeId,
    ) -> ControlFlow<ProjectionError> {
        let validations = all_typevars.map(|all_typevars| {
            Validations::from_support(
                db,
                env,
                storage,
                self.inferable,
                all_typevars,
                TypeVarSet::None,
            )
        });
        self.validation_support = validations.as_ref().map(|validations| {
            Support::from_typevars(
                validations
                    .upper_bounds
                    .keys()
                    .chain(validations.constrained.keys())
                    .map(|&typevar| storage.typevar_id(db, typevar)),
            )
        });
        let validations = validations.as_ref();
        self.remaining_failed_paths = None;
        if polarity == Polarity::Positive
            && path.assignments.is_empty()
            && self.explored_nodes.is_empty()
            && let Some(validations) = validations
            && let Some(limits) = &self.context.limits.traversal
            && let Some((visits, bounds_per_path)) =
                self.binary_lower_bound_visits(db, env, storage, node, validations, limits)
        {
            let Some(extra_visits) = limits.remaining_visits.checked_sub(visits) else {
                return ControlFlow::Break(ProjectionError::TraversalBudgetExceeded);
            };
            self.remaining_failed_paths = Some(extra_visits / bounds_per_path);
        }
        self.visit_node_and_then(
            db,
            env,
            storage,
            path,
            polarity,
            node,
            &|this, storage, path, polarity, node| {
                // Quantified bodies and validation subwalks use `never_cache`.
                debug_assert!(this.positive_locals.iter().next().is_none());
                debug_assert!(this.negative_scopes.is_empty());
                let key = this.explored_node_key(storage, path, polarity, node, validations);
                ControlFlow::Continue(this.explored_nodes.insert(key))
            },
            &|this, storage, path, polarity, node| {
                // Next see if anything in this node can affect the solution we've already
                // calculated on the current path.
                let mut visible_typevars = this.inferable_support.clone();
                visible_typevars.close_over_constraints(
                    storage,
                    Self::constrained_assignments(path)
                        .chain(validations.into_iter().flat_map(Validations::constraints))
                        .map(AtomicConstraintId::into_inner),
                );
                if let Some(node_support) = storage.node_support(node)
                    && visible_typevars.overlaps_with(node_support)
                {
                    return ControlFlow::Continue(PathIs::Uncertain);
                }

                // This node cannot affect the solution we've found. Make sure that the node has
                // _at least one_ satisfiable path, without walking them all. As long as it does,
                // we can report the solution we have so far as-is.
                match this
                    .node_is_satisfiable_on_path(
                        db,
                        env,
                        storage,
                        path,
                        polarity,
                        node,
                        validations,
                    )
                    .map_break(Break::Limits)?
                {
                    Satisfiability::Satisfiable => ControlFlow::Continue(PathIs::Satisfied),
                    Satisfiability::Unsatisfiable => ControlFlow::Continue(PathIs::Unsatisfied),
                    Satisfiability::Incomplete => ControlFlow::Continue(PathIs::Incomplete),
                }
            },
            &|this, storage, path| {
                let satisfied = Cell::new(false);
                let initially_pending = this.pending.len();
                this.validate_satisfied_path(
                    db,
                    env,
                    storage,
                    path,
                    validations,
                    &|this, storage, path| {
                        if this.found_satisfied_path(db, env, storage, path)? {
                            satisfied.set(true);
                        }
                        ControlFlow::Continue(())
                    },
                )?;

                if let Some(remaining) = &mut this.remaining_valid {
                    *remaining = remaining.saturating_sub(this.pending.len() - initially_pending);
                }

                // If this path is not satisfied, we want to identify which particular upper
                // bounds or constraints were violated. To do that, we have to re-check this
                // path against each one individually.
                if let Some(validations) = validations
                    && !satisfied.into_inner()
                {
                    let upper_bounds = validations.upper_bounds.as_slice();
                    let constrained = validations.constrained.as_slice();
                    this.attribute_typevar_failures(
                        db,
                        env,
                        storage,
                        path,
                        upper_bounds,
                        constrained,
                    )?;
                }

                ControlFlow::Continue(())
            },
        )
        .map_break(Break::expect_limits)
    }

    /// Count the visits required to validate independent binary choices of lower bounds, e.g.
    /// `(A ≤ T or B ≤ T) and (C ≤ T or D ≤ T)`. Each rejected path repeats its lower-bound
    /// scan during failure attribution.
    fn binary_lower_bound_visits(
        &self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &ConstraintSetStorage<'db>,
        mut node: NodeId,
        validations: &Validations<'db>,
        limits: &BoundedSolutionLimits,
    ) -> Option<(usize, usize)> {
        let path_limit = limits
            .remaining_paths
            .min(self.remaining_valid.unwrap_or(usize::MAX));
        if path_limit == 0
            || validations.upper_bounds.len() != 1
            || !validations.constrained.is_empty()
        {
            return None;
        }
        let (typevar, upper) = validations.upper_bounds.first()?;
        let [upper] = upper.constraints.as_deref()? else {
            return None;
        };
        if !typevar.is_inferable(db, self.inferable) {
            return None;
        }

        let mut atoms = Vec::new();
        let mut paths = 1usize;
        // Checking pairs for sequents costs quadratic work in the number of atoms.
        let max_atoms = limits.remaining_visits.isqrt();
        while !node.is_terminal() {
            if atoms.len() + 2 > max_atoms {
                return None;
            }
            let first = storage.interior_node_data(node);
            if first.if_false != ALWAYS_FALSE || first.if_uncertain.is_terminal() {
                return None;
            }
            let second = storage.interior_node_data(first.if_uncertain);
            if second.if_true != first.if_true
                || second.if_uncertain != ALWAYS_FALSE
                || second.if_false != ALWAYS_FALSE
            {
                return None;
            }
            // The single upper bound produces at most one candidate per leaf. The walk must
            // visit at least this many leaves to satisfy the request or exhaust the path budget.
            paths = paths.saturating_mul(2).min(path_limit);
            atoms.extend([
                first.constraint.as_atomic(storage)?,
                second.constraint.as_atomic(storage)?,
            ]);
            node = first.if_true;
        }
        if node != ALWAYS_TRUE || atoms.is_empty() {
            return None;
        }
        // The subtree connecting any P leaves has P - 1 forks where both sides are visited.
        // Each such fork visits both TDD nodes. Each leaf visits its terminal and scans one
        // lower bound per choice, even when only part of the full tree fits the path budget.
        let bounds_per_path = atoms.len() / 2;
        let visits = paths
            .checked_mul(bounds_per_path + 1)?
            .checked_add(2 * (paths - 1))?;
        if visits.saturating_add(paths * bounds_per_path) <= limits.remaining_visits {
            return None;
        }
        if !atoms.iter().all(|&atom| {
            matches!(storage.atomic_constraint_data(atom), AtomicConstraint::ConcreteLower(lower)
                if lower.typevar == *typevar
                    && !any_over_type_expanding_aliases(db, env, lower.bound, Type::is_type_var))
        }) {
            return None;
        }

        // Without any sequent, each choice takes the ordinary edge and the positive constraints
        // distinguish all visited states. Include the declared bound, which is added at every
        // terminal, and use the same pair orientation as PathAssignments.
        atoms.sort_unstable_by_key(|atom| self.source_orders.get_index_of(atom));
        atoms.push(*upper);
        for (i, &id) in atoms.iter().enumerate() {
            let atom = storage.atomic_constraint_data(id);
            if SequentMap::for_constraint(db, env, atom, self.inferable)
                .is_some_and(|map| !map.sequents.is_empty())
                || atoms[i + 1..].iter().any(|&other| {
                    SequentMap::for_constraint_pair(
                        db,
                        env,
                        atom,
                        storage.atomic_constraint_data(other),
                        self.inferable,
                    )
                    .is_some_and(|map| !map.sequents.is_empty())
                })
            {
                return None;
            }
        }
        Some((visits, bounds_per_path))
    }

    /// Visit a BDD node and all of its descendants, invoking the `process_satisfied` callback for
    /// any satisfiable path that is discovered.
    #[expect(clippy::too_many_arguments)]
    fn visit_node_and_then(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        polarity: Polarity,
        node: NodeId,
        check_cache: &CheckCache<'_, 'db, 'budget, Break>,
        prune_path: &PrunePath<'_, 'db, 'budget, Break>,
        process_satisfied: &ProcessSatisfied<'_, 'db, 'budget, Break>,
    ) -> ControlFlow<Break> {
        if self.remaining_valid == Some(0) {
            return ControlFlow::Continue(());
        }
        self.context.limits.visit_node().map_break(Break::Limits)?;
        if let (Polarity::Positive, ALWAYS_FALSE) | (Polarity::Negative, ALWAYS_TRUE) =
            (polarity, node)
        {
            return ControlFlow::Continue(());
        }

        // Atomic antecedents can imply a whole quantified relation. Visit it before
        // pruning, memoization, or terminal success, retaining its witnesses through the
        // original continuation. The consequence holds positively under either polarity.
        if let Some((index, relation, source_order)) = path.pending_relation() {
            self.source_orders
                .extend(storage.calculate_source_orders(source_order));
            return path.with_relation(index, |path, previous_fuel| {
                self.visit_node_and_then(
                    db,
                    env,
                    storage,
                    path,
                    Polarity::Positive,
                    relation,
                    &never_cache,
                    &never_prune,
                    &|this, storage, path| {
                        path.with_origin_fuel(previous_fuel, |path| {
                            this.visit_node_and_then(
                                db,
                                env,
                                storage,
                                path,
                                polarity,
                                node,
                                &never_cache,
                                &never_prune,
                                process_satisfied,
                            )
                        })
                    },
                )
            });
        }

        if !check_cache(self, storage, path, polarity, node)? {
            return ControlFlow::Continue(());
        }

        // If the current node is ALWAYS_TRUE, we can immediately report the current solution.
        if let (Polarity::Positive, ALWAYS_TRUE) | (Polarity::Negative, ALWAYS_FALSE) =
            (polarity, node)
        {
            return process_satisfied(self, storage, path);
        }

        match prune_path(self, storage, path, polarity, node)? {
            PathIs::Satisfied => return process_satisfied(self, storage, path),
            PathIs::Unsatisfied => return ControlFlow::Continue(()),
            PathIs::Incomplete => {
                self.incomplete = true;
                return ControlFlow::Continue(());
            }
            PathIs::Uncertain => {}
        }

        // At this point we actually have to walk the outgoing edges of this node.
        let interior = storage.interior_node_data(node);
        let constraint_id = interior.constraint;
        let constraint = storage.constraint_data(constraint_id);
        match constraint {
            Constraint::Atomic(_) => self.visit_atomic_constraint(
                db,
                env,
                storage,
                path,
                polarity,
                interior,
                AtomicConstraintId(constraint_id),
                check_cache,
                prune_path,
                process_satisfied,
            ),
            Constraint::Existential(existential) => {
                let locals = existential.locals.clone();
                let body = existential.body;
                path.with_quantified_typevars(&locals, |path| {
                    self.visit_existential_constraint(
                        db,
                        env,
                        storage,
                        path,
                        polarity,
                        interior,
                        body,
                        check_cache,
                        prune_path,
                        process_satisfied,
                    )
                })
            }
        }
    }

    #[expect(clippy::too_many_arguments)]
    fn visit_atomic_constraint(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        polarity: Polarity,
        interior: InteriorNodeData,
        constraint: AtomicConstraintId,
        check_cache: &CheckCache<'_, 'db, 'budget, Break>,
        prune_path: &PrunePath<'_, 'db, 'budget, Break>,
        process_satisfied: &ProcessSatisfied<'_, 'db, 'budget, Break>,
    ) -> ControlFlow<Break> {
        self.visit_atomic_constraint_and_then(
            db,
            env,
            storage,
            path,
            polarity,
            interior,
            constraint,
            &|this, storage, path, polarity, child| {
                this.visit_node_and_then(
                    db,
                    env,
                    storage,
                    path,
                    polarity,
                    child,
                    check_cache,
                    prune_path,
                    process_satisfied,
                )
            },
        )
    }

    /// Returns whether there is _any_ satisfiable path in `node`, assuming that the assignments in
    /// `path` already hold. Avoids walking the entire subtree if possible, by returning early once
    /// we find the first satisfied path.
    #[expect(clippy::too_many_arguments)]
    pub(super) fn node_is_satisfiable_on_path(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        polarity: Polarity,
        node: NodeId,
        validations: Option<&Validations<'db>>,
    ) -> ControlFlow<ProjectionError, Satisfiability> {
        if let Some(budget) = &self.context.limits.traversal
            && budget.remaining_visits == 0
        {
            return ControlFlow::Break(ProjectionError::TraversalBudgetExceeded);
        }
        let context = self.ordinary_proof_context(path, validations);
        // A certified witness settles this query even if another branch was incomplete.
        // Keep that local answer separate from completeness of the outer candidate family.
        let previous_proving = std::mem::replace(&mut self.proving_satisfiability, true);
        let previous_incomplete = std::mem::take(&mut self.incomplete);
        let result = self.node_is_satisfiable_on_path_inner(
            db,
            env,
            storage,
            path,
            polarity,
            node,
            validations,
            context,
        );
        self.proving_satisfiability = previous_proving;
        self.finish_satisfiability_query(previous_incomplete, result)
    }

    fn ordinary_proof_context(
        &mut self,
        path: &PathAssignments,
        validations: Option<&Validations<'db>>,
    ) -> Option<usize> {
        if !self.can_memoize_proof(path) {
            return None;
        }
        let context = OrdinaryProofContext {
            policy: self.unspecialized_type_var_policy,
            validation_support: self.validation_support.clone(),
            validations: validations.cloned(),
        };
        if let Some(index) = self
            .ordinary_proof_contexts
            .iter()
            .position(|existing| *existing == context)
        {
            return Some(index);
        }
        let index = self.ordinary_proof_contexts.len();
        self.ordinary_proof_contexts.push(context);
        Some(index)
    }

    fn can_memoize_proof(&self, path: &PathAssignments) -> bool {
        self.positive_locals.is_complete()
            && self.positive_locals.iter().next().is_none()
            && self.negative_scopes.is_empty()
            && path.quantified_typevars.is_complete()
            && path.quantified_typevars.iter().next().is_none()
            && self.declared_constraint_solutions.is_empty()
            && !path.has_relation_context()
    }

    #[expect(clippy::too_many_arguments)]
    fn visit_satisfiable_subtree(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        polarity: Polarity,
        node: NodeId,
        validations: Option<&Validations<'db>>,
    ) -> ControlFlow<Break> {
        self.visit_node_and_then(
            db,
            env,
            storage,
            path,
            polarity,
            node,
            &never_cache,
            &never_prune,
            &|this, storage, path| {
                this.validate_satisfied_path(
                    db,
                    env,
                    storage,
                    path,
                    validations,
                    &|this, storage, path| {
                        if this
                            .pending_candidate_solution(
                                db,
                                env,
                                storage,
                                path,
                                this.inferable,
                                &path.quantified_typevars,
                                None,
                            )?
                            .is_some()
                        {
                            // break when we find the first solution
                            ControlFlow::Break(Break::EarlyBreak)
                        } else {
                            ControlFlow::Continue(())
                        }
                    },
                )
            },
        )
    }

    #[expect(clippy::too_many_arguments)]
    fn node_is_satisfiable_on_path_inner(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        polarity: Polarity,
        node: NodeId,
        validations: Option<&Validations<'db>>,
        context: Option<usize>,
    ) -> ControlFlow<Break, ()> {
        if !self.can_memoize_proof(path)
            || (!node.is_terminal()
                && matches!(
                    storage.constraint_data(storage.interior_node_data(node).constraint),
                    Constraint::Existential(_)
                ))
        {
            return self.visit_satisfiable_subtree(
                db,
                env,
                storage,
                path,
                polarity,
                node,
                validations,
            );
        }
        self.context.limits.visit_node().map_break(Break::Limits)?;
        let break_into_bool = |result: &ControlFlow<Break, ()>| match result {
            ControlFlow::Break(Break::Limits(_)) => None,
            ControlFlow::Break(Break::EarlyBreak) => Some(true),
            ControlFlow::Continue(()) => Some(false),
        };
        let bool_into_break = |result: bool| {
            if result {
                // break when we find the first solution
                ControlFlow::Break(Break::EarlyBreak)
            } else {
                ControlFlow::Continue(())
            }
        };

        if let (Polarity::Positive, ALWAYS_FALSE) | (Polarity::Negative, ALWAYS_TRUE) =
            (polarity, node)
        {
            return ControlFlow::Continue(());
        }

        let key = context.map(|context| {
            (
                context,
                self.explored_node_key(storage, path, polarity, node, validations),
            )
        });
        if let Some(result) = key
            .as_ref()
            .and_then(|key| self.node_is_satisfiable_on_path_cache.get(key))
        {
            return bool_into_break(*result);
        }
        let result = if let (Polarity::Positive, ALWAYS_TRUE) | (Polarity::Negative, ALWAYS_FALSE) =
            (polarity, node)
        {
            self.validate_satisfied_path(
                db,
                env,
                storage,
                path,
                validations,
                &|this, storage, path| {
                    let has_solution = this
                        .pending_candidate_solution(
                            db,
                            env,
                            storage,
                            path,
                            this.inferable,
                            &path.quantified_typevars,
                            None,
                        )?
                        .is_some();
                    bool_into_break(has_solution)
                },
            )
        } else {
            let interior = storage.interior_node_data(node);
            let constraint = interior.constraint.expect_atomic(storage);
            self.visit_atomic_constraint_and_then(
                db,
                env,
                storage,
                path,
                polarity,
                interior,
                constraint,
                &|this, storage, path, polarity, child| {
                    this.node_is_satisfiable_on_path_inner(
                        db,
                        env,
                        storage,
                        path,
                        polarity,
                        child,
                        validations,
                        context,
                    )
                },
            )
        };

        if let Some(key) = key
            && let Some(cached) = break_into_bool(&result)
            && (cached || !self.incomplete)
        {
            self.node_is_satisfiable_on_path_cache.insert(key, cached);
        }
        result
    }

    #[expect(clippy::too_many_arguments)]
    fn visit_atomic_constraint_and_then<B: From<ProjectionError>>(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        polarity: Polarity,
        interior: InteriorNodeData,
        constraint: AtomicConstraintId,
        process_node: &ProcessNode<'_, 'db, 'budget, B, ()>,
    ) -> ControlFlow<B> {
        // The repetitive nature of the visit_atomic_edge calls is intentional; in the negative
        // polarity case, it's important that we not construct the `if_false` edge sink unless we
        // actually need to visit it.
        let if_true = if polarity == Polarity::Positive {
            interior.if_true
        } else {
            continue_if_ok(interior.if_true.or(
                storage,
                interior.if_uncertain,
                self.context.limits.construction,
            ))?
        };
        self.visit_atomic_edge_and_then(
            db,
            env,
            storage,
            path,
            polarity,
            constraint.when_true(),
            if_true,
            process_node,
        )?;

        if polarity == Polarity::Positive {
            self.visit_atomic_edge_and_then(
                db,
                env,
                storage,
                path,
                polarity,
                constraint.when_unconstrained(),
                interior.if_uncertain,
                process_node,
            )?;
        }

        let if_false = if polarity == Polarity::Positive {
            interior.if_false
        } else {
            continue_if_ok(interior.if_false.or(
                storage,
                interior.if_uncertain,
                self.context.limits.construction,
            ))?
        };
        self.visit_atomic_edge_and_then(
            db,
            env,
            storage,
            path,
            polarity,
            constraint.when_false(),
            if_false,
            process_node,
        )?;

        ControlFlow::Continue(())
    }

    /// Visits one of the outgoing edges from a BDD node.
    #[expect(clippy::too_many_arguments)]
    fn visit_atomic_edge_and_then<B: From<ProjectionError>>(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        polarity: Polarity,
        assignment: Assignment<AtomicConstraintId>,
        child: NodeId,
        process_node: &ProcessNode<'_, 'db, 'budget, B, ()>,
    ) -> ControlFlow<B> {
        // Don't bother adding the assignment and checking the sequent map if the edge takes us to
        // the ALWAYS_FALSE terminal.
        if let (Polarity::Positive, ALWAYS_FALSE) | (Polarity::Negative, ALWAYS_TRUE) =
            (polarity, child)
        {
            return ControlFlow::Continue(());
        }

        continue_if_ok(path.walk_edge(
            db,
            env,
            storage,
            self.inferable,
            assignment,
            self.unspecialized_type_var_policy,
            self.context.limits.construction,
            |storage, path, _new_range, found_conflict| {
                if found_conflict {
                    return ControlFlow::Continue(());
                }
                process_node(self, storage, path, polarity, child)
            },
        ))?
    }

    fn finish_satisfiability_query(
        &mut self,
        previous_incomplete: bool,
        result: ControlFlow<Break>,
    ) -> ControlFlow<ProjectionError, Satisfiability> {
        let incomplete = std::mem::replace(&mut self.incomplete, previous_incomplete);
        match result {
            ControlFlow::Break(Break::Limits(b)) => ControlFlow::Break(b),
            ControlFlow::Break(Break::EarlyBreak) => {
                ControlFlow::Continue(Satisfiability::Satisfiable)
            }
            ControlFlow::Continue(()) => ControlFlow::Continue(if incomplete {
                Satisfiability::Incomplete
            } else {
                Satisfiability::Unsatisfiable
            }),
        }
    }

    fn explored_node_key(
        &mut self,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        polarity: Polarity,
        node: NodeId,
        validations: Option<&Validations<'db>>,
    ) -> ExploredNodeKey {
        let mut relevant_typevars = self.inferable_support.clone();
        // Declared domains can invalidate a path even when their typevars neither
        // contribute a solution nor occur in the remaining subtree. Such paths must
        // not share a cache entry with paths that satisfy those domains.
        if let Some(validations) = validations {
            relevant_typevars |= &validations.support;
        }
        let node_support = storage.node_support(node);
        if let Some(node_support) = node_support {
            relevant_typevars |= node_support;
        }
        let all_relevant = relevant_typevars.close_over_constraints(
            storage,
            Self::constrained_assignments(path)
                .chain(validations.into_iter().flat_map(Validations::constraints))
                .map(AtomicConstraintId::into_inner),
        );

        // Every constraint has a subject type variable. If all variables are relevant,
        // every positive or negative assignment on the path belongs in the key.
        let mut relevant_path = Vec::with_capacity(path.assignments.len());
        for (assignment, (source, _)) in &path.assignments {
            if let Some(constraint) = assignment.as_constrained()
                && (all_relevant
                    || storage
                        .constraint_support(constraint.into_inner())
                        .overlaps_with(&relevant_typevars))
            {
                relevant_path.push((*assignment, *source));
            }
        }
        // Constraint IDs give us a canonical order within this walk.
        relevant_path.sort_unstable_by_key(|(assignment, _)| assignment.constraint().index());
        (polarity, node, relevant_path.into_boxed_slice())
    }

    #[expect(clippy::too_many_arguments)]
    fn visit_existential_constraint(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        polarity: Polarity,
        interior: InteriorNodeData,
        existential_body: NodeId,
        check_cache: &CheckCache<'_, 'db, 'budget, Break>,
        prune_path: &PrunePath<'_, 'db, 'budget, Break>,
        process_satisfied: &ProcessSatisfied<'_, 'db, 'budget, Break>,
    ) -> ControlFlow<Break> {
        let (if_holds, if_not_holds) = match polarity {
            Polarity::Positive => (interior.if_true, interior.if_false),
            Polarity::Negative => (
                continue_if_ok(interior.if_true.or(
                    storage,
                    interior.if_uncertain,
                    self.context.limits.construction,
                ))?,
                continue_if_ok(interior.if_false.or(
                    storage,
                    interior.if_uncertain,
                    self.context.limits.construction,
                ))?,
            ),
        };

        // Walk the outgoing edge that depends on the existential holding. If we find any candidate
        // solutions, walk the existential's body to make sure there are valid existential
        // solutions that are compatible with that candidate solution.
        // The continuation checks this binder's body, so visits under another binder cannot
        // reuse cached results for the same outgoing node and path.
        self.visit_node_and_then(
            db,
            env,
            storage,
            path,
            polarity,
            if_holds,
            &never_cache,
            prune_path,
            &|this, storage, path| {
                // Note that we never negate existential's body, even when we are walking the
                // negation of the existential _node_.
                let Constraint::Existential(existential) =
                    storage.constraint_data(interior.constraint)
                else {
                    unreachable!("existential visitor requires an existential constraint");
                };
                let locals = existential.locals.clone();
                let new_locals = this
                    .validation_support
                    .as_ref()
                    .map_or_else(|| locals.clone(), |validated| &locals - validated);
                let validations = Validations::from_locals(db, env, storage, &new_locals);
                let previous = this.positive_locals.clone();
                this.positive_locals |= &locals;
                let visit_body = |this: &mut Self,
                                  storage: &mut ConstraintSetStorage<'db>,
                                  path: &mut PathAssignments| {
                    this.visit_node_and_then(
                        db,
                        env,
                        storage,
                        path,
                        Polarity::Positive,
                        existential_body,
                        &never_cache,
                        // A local's evidence can constrain a caller through its declaration.
                        // Keep the body until those declarations have been checked on this path.
                        &never_prune,
                        &|this, storage, path| {
                            this.validate_satisfied_path(
                                db,
                                env,
                                storage,
                                path,
                                Some(&validations),
                                process_satisfied,
                            )
                        },
                    )
                };
                let result = if this.proving_satisfiability {
                    let domains = Validations::from_locals(db, env, storage, &locals);
                    this.visit_domains_and_then(db, env, storage, path, &domains, &visit_body)
                } else {
                    visit_body(this, storage, path)
                };
                this.positive_locals = previous;
                result
            },
        )?;

        // Under positive polarity, the existential's `if_uncertain` edge holds regardless of
        // whether the quantifier itself holds, so we don't need to check the body.
        if polarity == Polarity::Positive {
            self.visit_node_and_then(
                db,
                env,
                storage,
                path,
                polarity,
                interior.if_uncertain,
                check_cache,
                prune_path,
                process_satisfied,
            )?;
        }

        // Last, walk the outgoing edge that depends on the existential _not_ holding. For each
        // candidate solution, we check whether the existential's body has any solutions _given
        // that candidate solution_.
        self.visit_node_and_then(
            db,
            env,
            storage,
            path,
            polarity,
            if_not_holds,
            &never_cache,
            prune_path,
            &|this, storage, path| {
                let prove = |this: &mut Self,
                             storage: &mut ConstraintSetStorage<'db>,
                             path: &mut PathAssignments| {
                    let previous = std::mem::replace(&mut this.proving_satisfiability, true);
                    let result = this.existential_holds_on_path(
                        db,
                        env,
                        storage,
                        path,
                        interior.constraint,
                        existential_body,
                    );
                    this.proving_satisfiability = previous;
                    result.map_break(Break::Limits)
                };
                let process_refuted =
                    |this: &mut Self,
                     storage: &mut ConstraintSetStorage<'db>,
                     path: &mut PathAssignments| {
                        this.negative_scopes.push(interior.constraint);
                        let result = process_satisfied(this, storage, path);
                        this.negative_scopes.pop();
                        result
                    };
                match prove(this, storage, path)? {
                    ExistentialProof::Satisfiable => ControlFlow::Continue(()),
                    ExistentialProof::Unsatisfiable => process_refuted(this, storage, path),
                    ExistentialProof::Incomplete { covered } => {
                        // Candidate inference can restrict caller choices. A Boolean proof
                        // must keep the current outer assumptions fixed.
                        if this.proving_satisfiability || covered == ALWAYS_FALSE {
                            this.incomplete = true;
                            return ControlFlow::Continue(());
                        }
                        // A negative existential must exclude every known witness. Walk that
                        // necessary caller condition, then prove the original scope impossible
                        // before emitting a candidate. Refine only once: a conditional proof on
                        // the refined path remains incomplete.
                        this.visit_node_and_then(
                            db,
                            env,
                            storage,
                            path,
                            Polarity::Negative,
                            covered,
                            &never_cache,
                            &never_prune,
                            &|this, storage, path| match prove(this, storage, path)? {
                                ExistentialProof::Satisfiable => ControlFlow::Continue(()),
                                ExistentialProof::Unsatisfiable => {
                                    process_refuted(this, storage, path)
                                }
                                ExistentialProof::Incomplete { covered: _ } => {
                                    this.incomplete = true;
                                    ControlFlow::Continue(())
                                }
                            },
                        )
                    }
                }
            },
        )
    }

    /// Proves that a quantified body holds throughout the current outer path, or that it
    /// cannot hold anywhere on that path. A conditional witness proves neither statement.
    fn existential_holds_on_path(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        constraint: ConstraintId,
        body: NodeId,
    ) -> ControlFlow<ProjectionError, ExistentialProof> {
        let Constraint::Existential(existential) = storage.constraint_data(constraint) else {
            unreachable!("existential proof requires a quantified constraint");
        };
        let locals = existential.locals.clone();
        let validations = Validations::from_locals(db, env, storage, &locals);
        let mut support = storage.constraint_support(constraint).clone();
        for constraint in validations.constraints() {
            support |= storage.constraint_support(constraint.into_inner());
        }
        let free = &support - &locals;
        if free.is_complete() && free.iter().next().is_none() {
            let previous_incomplete = std::mem::take(&mut self.incomplete);
            let result = self.visit_domains_and_then(
                db,
                env,
                storage,
                path,
                &validations,
                &|this, storage, path| match this
                    .node_is_satisfiable_on_path(
                        db,
                        env,
                        storage,
                        path,
                        Polarity::Positive,
                        body,
                        Some(&validations),
                    )
                    .map_break(Break::Limits)?
                {
                    Satisfiability::Satisfiable => ControlFlow::Break(Break::EarlyBreak),
                    Satisfiability::Unsatisfiable => ControlFlow::Continue(()),
                    Satisfiability::Incomplete => {
                        this.incomplete = true;
                        ControlFlow::Continue(())
                    }
                },
            );
            return self
                .finish_satisfiability_query(previous_incomplete, result)
                .map_continue(|outcome| match outcome {
                    Satisfiability::Satisfiable => ExistentialProof::Satisfiable,
                    Satisfiability::Unsatisfiable => ExistentialProof::Unsatisfiable,
                    Satisfiability::Incomplete => ExistentialProof::Incomplete {
                        covered: ALWAYS_FALSE,
                    },
                });
        }

        let previous_locals = self.positive_locals.clone();
        self.positive_locals |= &locals;
        let negative_scopes_from = self.negative_scopes.len();
        let previous_incomplete = std::mem::take(&mut self.incomplete);
        let witnesses = RefCell::new(Vec::new());
        // Collect body evidence before choosing a local's declared constraint. A caller variable
        // with matching choices can witness the body without committing to one concrete choice.
        let result = self.visit_node_and_then(
            db,
            env,
            storage,
            path,
            Polarity::Positive,
            body,
            &never_cache,
            &never_prune,
            &|this, storage, path| {
                this.validate_satisfied_path(
                    db,
                    env,
                    storage,
                    path,
                    Some(&validations),
                    &|this, storage, path| {
                        let locals = &this.positive_locals - &previous_locals;
                        let locals = TypeVarSet::from_typevars(
                            db,
                            locals.iter().map(|id| storage.typevar_data(id)),
                        );
                        let Some(pending) = this.pending_candidate_solution(
                            db,
                            env,
                            storage,
                            path,
                            locals,
                            &Support::default(),
                            None,
                        )?
                        else {
                            return ControlFlow::Continue(());
                        };
                        this.context
                            .limits
                            .satisfied_path()
                            .map_break(Break::Limits)?;
                        let relation =
                            continue_if_ok(this.signed_path(storage, path, negative_scopes_from))?;
                        witnesses
                            .borrow_mut()
                            .push((pending.candidate, locals, relation));
                        ControlFlow::Continue(())
                    },
                )
            },
        );
        self.positive_locals = previous_locals;
        let incomplete = std::mem::replace(&mut self.incomplete, previous_incomplete);
        result.map_break(Break::expect_limits)?;
        let witnesses = witnesses.into_inner();
        if witnesses.is_empty() {
            return ControlFlow::Continue(if incomplete {
                ExistentialProof::Incomplete {
                    covered: ALWAYS_FALSE,
                }
            } else {
                ExistentialProof::Unsatisfiable
            });
        }

        // These are sufficient conditions for whole witnesses, not independent local bounds.
        // Their union may cover the outer path even when no single witness covers it alone.
        let mut covered = ALWAYS_FALSE;
        let has_type_endpoint =
            |variable: BoundTypeVarInstance<'db>| variable.domain(db) == TypeVarDomain::Type;
        for (candidate, locals, (node, source_order)) in witnesses {
            // Reuse normal bound selection and specialization in the same arenas. A witness
            // can mention rigid outer variables, but only scoped locals may be substituted.
            let builder = ConstraintSetBuilder::new();
            *builder.storage.borrow_mut() = std::mem::take(storage);
            let replay = (|| {
                let selected: Option<Vec<_>> = candidate
                    .typevars
                    .iter()
                    .filter(|bound| bound.bound_typevar.is_inferable(db, locals))
                    .map(|bound| {
                        match CandidateSolutions::default_solve(db, env, &builder, bound) {
                            PathBoundSolution::Solved(solution) => Some(TypeVarSolution {
                                bound_typevar: bound.bound_typevar,
                                solution,
                            }),
                            PathBoundSolution::Unsolved | PathBoundSolution::Unsatisfiable => {
                                // A lower endpoint may witness the body only under a condition
                                // on a rigid variable. Replay tests that entire condition.
                                // Signature and tuple packs need a witness in their own domain.
                                has_type_endpoint(bound.bound_typevar).then(|| TypeVarSolution {
                                    bound_typevar: bound.bound_typevar,
                                    solution: bound.effective_lower(
                                        db,
                                        env,
                                        super::EvidenceSource::All,
                                    ),
                                })
                            }
                            PathBoundSolution::BudgetExceeded { fallback: _ } => None,
                        }
                    })
                    .collect();
                let mut selected = selected?;
                for local in locals.iter(db) {
                    if has_type_endpoint(local)
                        && !selected
                            .iter()
                            .any(|binding| binding.bound_typevar.is_same_typevar_as(db, local))
                    {
                        selected.push(TypeVarSolution {
                            bound_typevar: local,
                            solution: Type::Never,
                        });
                    }
                }
                let relation = ConstraintSet::from_node(&builder, node, source_order);
                let outcome = CandidateResidual::specialize_witness(
                    db,
                    env,
                    relation,
                    locals,
                    locals,
                    &selected,
                    &mut self.witness_budget,
                );
                let replay = match outcome.ok()? {
                    Some((replay, _)) => replay,
                    None => {
                        let alternate = Self::lower_bound_alias_witness(
                            db, env, &candidate, locals, &selected,
                        )?;
                        let (replay, _) = CandidateResidual::specialize_witness(
                            db,
                            env,
                            relation,
                            locals,
                            locals,
                            &alternate,
                            &mut self.witness_budget,
                        )
                        .ok()??;
                        replay
                    }
                };
                let replay = replay.diagram().ok()?;
                Some((replay.node, replay.source_order))
            })();
            *storage = std::mem::take(&mut *builder.storage.borrow_mut());
            let Some((replay, source_order)) = replay else {
                continue;
            };
            self.source_orders
                .extend(storage.calculate_source_orders(source_order));
            covered =
                continue_if_ok(covered.or(storage, replay, self.context.limits.construction))?;
            // A counterexample to the replay must still satisfy the free variables' declarations.
            let outer_domains = storage.node_support(covered).cloned().map(|support| {
                Validations::from_support(
                    db,
                    env,
                    storage,
                    TypeVarSet::All,
                    &support,
                    TypeVarSet::None,
                )
            });
            let outcome = self.node_is_satisfiable_on_path(
                db,
                env,
                storage,
                path,
                Polarity::Negative,
                covered,
                outer_domains.as_ref(),
            )?;
            if outcome == Satisfiability::Unsatisfiable {
                return ControlFlow::Continue(ExistentialProof::Satisfiable);
            }
        }
        // Refuting these choices does not refute every possible witness.
        ControlFlow::Continue(ExistentialProof::Incomplete { covered })
    }

    /// Tries logical lower endpoints when ordinary inference selected a local alias cycle.
    /// This is one alternative witness for a proof; its full relation must still be replayed.
    fn lower_bound_alias_witness(
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        candidate: &CandidateSolution<'db>,
        locals: TypeVarSet<'db>,
        selected: &[TypeVarSolution<'db>],
    ) -> Option<Vec<TypeVarSolution<'db>>> {
        let resolved = resolve_solution(db, env, locals, selected);
        let mut alternate = selected.to_vec();
        let mut changed = false;
        for (binding, resolved) in alternate.iter_mut().zip(&resolved) {
            let SolutionType::Unresolved(solution) = resolved else {
                continue;
            };
            let Type::TypeVar(target) = solution else {
                return None;
            };
            let ordinary_local = |variable: BoundTypeVarInstance<'db>| {
                variable.is_inferable(db, locals)
                    && !variable.is_paramspec(db)
                    && !variable.is_typevartuple(db)
            };
            if !ordinary_local(binding.bound_typevar)
                || !ordinary_local(*target)
                || !selected
                    .iter()
                    .any(|other| other.bound_typevar.identity(db) == target.identity(db))
            {
                return None;
            }
            let bound = candidate.typevars.iter().find(|bound| {
                bound.bound_typevar.identity(db) == binding.bound_typevar.identity(db)
            })?;
            if bound.selected_declared_constraint.is_some() {
                return None;
            }
            binding.solution = bound.effective_lower(db, env, super::EvidenceSource::All);
            changed = true;
        }
        changed.then_some(alternate)
    }

    fn with_declared_constraint_solution<R>(
        &mut self,
        db: &'db dyn Db,
        bound_typevar: BoundTypeVarInstance<'db>,
        declared_constraint_solution: Type<'db>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let identity = bound_typevar.identity(db);
        self.declared_constraint_solutions
            .insert(identity, declared_constraint_solution);
        let result = f(self);
        self.declared_constraint_solutions.remove(&identity);
        result
    }

    /// Quantifier domains are logical assumptions while walking the body. Candidate validation
    /// separately chooses promoted constraints or preserves inference families after the body.
    fn visit_domains_and_then(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        domains: &Validations<'db>,
        process_satisfied: &ProcessSatisfied<'_, 'db, 'budget, Break>,
    ) -> ControlFlow<Break> {
        let (node, source_order) =
            continue_if_ok(domains.as_constraint_set(storage, self.context.limits.construction))?;
        self.source_orders
            .extend(storage.calculate_source_orders(source_order));
        self.visit_node_and_then(
            db,
            env,
            storage,
            path,
            Polarity::Positive,
            node,
            &never_cache,
            &never_prune,
            process_satisfied,
        )
    }

    fn visit_constraints_and_then(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        constraints: &[AtomicConstraintId],
        process_satisfied: &ProcessSatisfied<'_, 'db, 'budget, Break>,
    ) -> ControlFlow<Break> {
        let Some((constraint, constraints)) = constraints.split_first() else {
            if path.pending_relation().is_none() {
                return process_satisfied(self, storage, path);
            }
            return self.visit_node_and_then(
                db,
                env,
                storage,
                path,
                Polarity::Positive,
                ALWAYS_TRUE,
                &never_cache,
                &never_prune,
                process_satisfied,
            );
        };
        self.source_orders.insert(*constraint);
        continue_if_ok(path.walk_edge(
            db,
            env,
            storage,
            self.inferable,
            constraint.when_true(),
            self.unspecialized_type_var_policy,
            self.context.limits.construction,
            |storage, path, _new_range, found_conflict| {
                if !found_conflict {
                    self.visit_constraints_and_then(
                        db,
                        env,
                        storage,
                        path,
                        constraints,
                        process_satisfied,
                    )?;
                }
                ControlFlow::Continue(())
            },
        ))?
    }

    fn candidate_evidence<B: From<ProjectionError>>(
        &self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        constraints: impl Iterator<Item = AtomicConstraintId>,
        bound_typevar: BoundTypeVarInstance<'db>,
    ) -> ControlFlow<B, Option<CandidateTypeVarSolution<'db>>> {
        let mut evidence = CandidateTypeVarSolver::default();
        for constraint in constraints {
            let constraint = storage.atomic_constraint_data(constraint);
            if constraint
                .subjects()
                .any(|subject| subject.is_same_typevar_as(db, bound_typevar))
                && constraint.provides_candidate_evidence(
                    db,
                    env,
                    constraint.as_concrete().map(|(_, bound)| bound),
                    UnspecializedTypeVarPolicy::Ignore,
                )
            {
                evidence.add_constraint(db, bound_typevar, constraint);
            }
        }
        continue_if_ok(evidence.finish(db, env, bound_typevar, self.inferable, &self.context))
    }

    /// Check an inferable variable's lower bound against its declared upper bound without
    /// restricting caller-fixed variables.
    ///
    /// For example, if `S <= T`, `T: str`, `T` is inferable, and `S` is fixed by the caller, the
    /// ordinary path walk can derive `S <= str` and accept the path under that condition. That
    /// condition must instead hold for every specialization permitted by `S`'s own declaration;
    /// an unconstrained `S` might be `int`.
    ///
    /// TODO(#29027): Scoped quantifiers may allow this check to be expressed more directly by
    /// universally quantifying the caller-fixed variables.
    fn inferred_lower_satisfies_upper_bound(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        bound_typevar: BoundTypeVarInstance<'db>,
    ) -> ControlFlow<Break, Option<bool>> {
        if !bound_typevar.is_inferable(db, self.inferable) {
            return ControlFlow::Continue(Some(true));
        }
        let Some(bound) = bound_typevar.typevar(db).upper_bound(db, env) else {
            return ControlFlow::Continue(Some(true));
        };
        // TODO: ParamSpecs can capture generic callables whose type variables need to be solved
        // together with the forwarded arguments and return type. Until then, this check can reject
        // valid calls by treating those variables as fixed. Preserve the existing behavior whenever
        // a ParamSpec is inferable. See https://github.com/astral-sh/ty/issues/4508.
        if self
            .inferable_support
            .iter()
            .any(|id| storage.typevar_data(id).is_paramspec(db))
        {
            return ControlFlow::Continue(Some(true));
        }
        let mut lower_bounds = SmallVec::<[(AtomicConstraintId, Type<'db>); 4]>::new();
        let mut has_lower_inference = false;
        let mut has_symbolic_lower = false;
        // Inference or mixed lower bounds determine whether a solution is chosen, but validity
        // lower bounds also contribute to that solution.
        for (constraint, source) in path.positive_constraints() {
            // `binary_lower_bound_visits` counts this visit for every bound on an eligible path.
            self.context.limits.visit_node().map_break(Break::Limits)?;
            if path.constraint_is_substituted(constraint) {
                continue;
            }
            let data = storage.atomic_constraint_data(constraint);
            if let Some(lower) = data.lower_bound_for(db, bound_typevar) {
                has_lower_inference |= data.provenance() != ConstraintProvenance::VALIDITY;
                has_symbolic_lower |= *self.symbolic_lowers.entry(lower).or_insert_with(|| {
                    any_over_type_expanding_aliases(db, env, lower, Type::is_type_var)
                });
                lower_bounds.push((source, lower));
            }
        }
        if !has_lower_inference || !has_symbolic_lower {
            return ControlFlow::Continue(Some(true));
        }
        lower_bounds.sort_by_cached_key(|(source, _)| {
            self.source_orders
                .get_index_of(source)
                .unwrap_or(usize::MAX)
        });
        let lower = UnionType::from_elements(db, env, lower_bounds.into_iter().map(|(_, ty)| ty));
        // Normalization can remove all type variables, as in `S | object`.
        if !any_over_type_expanding_aliases(db, env, lower, Type::is_type_var) {
            return ControlFlow::Continue(Some(true));
        }

        // Leave relationships involving variables still being inferred to the path walk, which
        // can solve them jointly. Checking them independently would lose those relationships.
        let has_inferable = |nested: Type<'db>| {
            nested
                .as_typevar()
                .is_some_and(|typevar| typevar.is_inferable(db, self.inferable))
        };
        if any_over_type_expanding_aliases(db, env, lower, has_inferable)
            || any_over_type_expanding_aliases(db, env, bound, has_inferable)
        {
            return ControlFlow::Continue(Some(true));
        }

        let relation =
            lower.when_constraint_set_assignable_to_owned(db, env, bound, TypeVarSet::All);
        let (node, source_order) =
            continue_if_ok(storage.load(db, env, &relation, self.context.limits.construction))?;
        if node == ALWAYS_TRUE {
            return ControlFlow::Continue(Some(true));
        }
        if node == ALWAYS_FALSE {
            return ControlFlow::Continue(Some(lower.is_assignable_to(db, env, bound)));
        }
        let source_orders = storage.calculate_source_orders(source_order);
        self.source_orders.extend(&source_orders);
        // Test the negation from an empty path: the evidence path may itself constrain a fixed
        // typevar, but the declared bound has to hold for every allowed specialization of it.
        let validations = storage.node_support(node).cloned().map(|support| {
            Validations::from_support(db, env, storage, TypeVarSet::All, &support, self.inferable)
        });
        let mut relation_path = node.path_assignments(db, env, storage, &source_orders);
        let has_counterexample = self
            .node_is_satisfiable_on_path(
                db,
                env,
                storage,
                &mut relation_path,
                Polarity::Negative,
                node,
                validations.as_ref(),
            )
            .map_break(Break::Limits)?;
        let satisfied = match has_counterexample {
            Satisfiability::Unsatisfiable => Some(true),
            // Ordinary assignability can accept a gradual bound even when the
            // symbolic comparison finds a counterexample.
            Satisfiability::Satisfiable => Some(lower.is_assignable_to(db, env, bound)),
            Satisfiability::Incomplete => {
                self.incomplete = true;
                None
            }
        };
        ControlFlow::Continue(satisfied)
    }

    fn evidence_satisfies_declared_constraint<B: From<ProjectionError>>(
        &self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        evidence: &CandidateTypeVarSolution<'db>,
        constrained_ty: Type<'db>,
    ) -> ControlFlow<B, bool> {
        continue_if_ok(
            self.declared_constraint_accepts_bounds(
                db,
                env,
                storage,
                constrained_ty,
                evidence.evidence_lower,
                evidence
                    .upper
                    .iter_evidence_without_validity(EvidenceSource::All),
            ),
        )
    }

    fn declared_constraint_accepts_bounds(
        &self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        constrained_ty: Type<'db>,
        lower: Option<Type<'db>>,
        uppers: impl Iterator<Item = Type<'db>>,
    ) -> Result<bool, ProjectionError> {
        let construction = self.context.limits.construction;
        let assignable = |storage: &mut ConstraintSetStorage<'db>, lower: Type<'db>, upper| {
            let relation = lower.when_assignable_to_owned(db, env, upper, self.inferable);
            storage.load(db, env, &relation, construction)
        };
        let (when_lower, lower_order) = match lower {
            Some(lower) => assignable(storage, lower, constrained_ty.top_materialization(db, env))?,
            None => (ALWAYS_TRUE, None),
        };
        let mut uppers = uppers.peekable();
        let (mut when_upper, mut upper_order) = (ALWAYS_TRUE, None);
        if uppers.peek().is_some() {
            let constraint_lower = constrained_ty.bottom_materialization(db, env);
            for upper in uppers {
                let (next, next_order) = assignable(storage, constraint_lower, upper)?;
                when_upper = when_upper.and(storage, next, construction)?;
                upper_order = storage.ordered_source_order(upper_order, next_order);
            }
        }
        let when = when_lower.and(storage, when_upper, construction)?;
        let when_source_order = storage.ordered_source_order(lower_order, upper_order);
        Ok(!when.is_unsatisfiable(
            db,
            env,
            storage,
            self.inferable,
            when_source_order,
            Polarity::Positive,
            self.context.nested(),
        )?)
    }

    /// Finds evidence that excludes every declared constraint without relying on both sides of
    /// the inferred range together. A conflict between otherwise valid bounds is not itself a
    /// violation of the type variable's declaration.
    fn constraint_failure_evidence(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        evidence: &CandidateTypeVarSolution<'db>,
        constrained: &Constrained<'db>,
    ) -> Result<Option<ConstraintFailureEvidence<'db>>, ProjectionError> {
        let excludes_all = |this: &Self,
                            storage: &mut ConstraintSetStorage<'db>,
                            lower: Option<Type<'db>>,
                            upper: &[Type<'db>]| {
            if lower.is_none() && upper.is_empty() {
                return Ok(false);
            }
            for declared in &constrained.declared_constraints {
                if this.declared_constraint_accepts_bounds(
                    db,
                    env,
                    storage,
                    declared.constrained_ty,
                    lower,
                    upper.iter().copied(),
                )? {
                    return Ok(false);
                }
            }
            Ok::<_, ProjectionError>(true)
        };
        if let Some(lower) = evidence.inference_lower()
            && excludes_all(self, storage, Some(lower), &[])?
        {
            return Ok(Some(ConstraintFailureEvidence::Lower(lower)));
        }

        // The projected path may contain derived constraints such as `T <= Never`, and source
        // order also contains constraints from other alternatives. Only collect individual bounds
        // from the original relation when it is a single conjunction: then each positive edge
        // necessarily applies to the whole relation. As in `NodeId::is_single_conjunction`, both
        // a second live branch and an uncertain branch rule out that interpretation. Charge this
        // scan to the traversal budget because diagnostic collection can occur on many paths.
        let bound_typevar = evidence.bound_typevar;
        let mut upper_bounds = Vec::new();
        let mut current = self.original_node;
        loop {
            self.context.limits.visit_node().continue_ok()?;
            let interior = match current.node() {
                Node::AlwaysTrue => break,
                Node::AlwaysFalse => {
                    upper_bounds.clear();
                    break;
                }
                Node::Interior(_) => storage.interior_node_data(current),
            };
            if interior.if_uncertain != ALWAYS_FALSE
                || (interior.if_true != ALWAYS_FALSE && interior.if_false != ALWAYS_FALSE)
            {
                upper_bounds.clear();
                break;
            }
            if interior.if_true == ALWAYS_FALSE {
                current = interior.if_false;
                continue;
            }
            current = interior.if_true;
            let Some(constraint_id) = interior.constraint.as_atomic(storage) else {
                continue;
            };
            let constraint = storage.atomic_constraint_data(constraint_id);
            if let Some(upper) = constraint.upper_bound_for(db, bound_typevar)
                && constraint.provides_candidate_evidence(
                    db,
                    env,
                    Some(upper),
                    UnspecializedTypeVarPolicy::Ignore,
                )
            {
                let order = self
                    .source_orders
                    .get_index_of(&constraint_id)
                    .unwrap_or(usize::MAX);
                upper_bounds.push((order, upper));
            }
        }
        upper_bounds.sort_by_key(|(order, _)| *order);
        let mut unique = FxIndexSet::default();
        unique.extend(upper_bounds.into_iter().map(|(_, upper)| upper));
        let has_never = unique.shift_remove(&Type::Never);
        let upper_bounds: Box<[_]> = unique.into_iter().collect();

        if excludes_all(self, storage, None, &upper_bounds)? {
            return Ok(Some(ConstraintFailureEvidence::Upper(upper_bounds)));
        }
        if has_never && excludes_all(self, storage, None, &[Type::Never])? {
            return Ok(Some(ConstraintFailureEvidence::Upper(Box::new([
                Type::Never,
            ]))));
        }
        // The solver can still establish an upper-bound failure after projection, even when the
        // original relation has alternatives or no longer contains the individual clauses.
        let inferred_upper: Vec<_> = evidence
            .upper
            .iter_evidence_without_validity(EvidenceSource::All)
            .collect();
        Ok(excludes_all(self, storage, None, &inferred_upper)?
            .then_some(ConstraintFailureEvidence::UpperUnknown))
    }

    /// Having found a satisfiable path in the BDD, validates that path against the declared upper
    /// bound (TODO and constraints) of all relevant typevars.
    fn validate_satisfied_path(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        validations: Option<&Validations<'db>>,
        process_satisfied: &ProcessSatisfied<'_, 'db, 'budget, Break>,
    ) -> ControlFlow<Break> {
        let Some(validations) = validations else {
            return process_satisfied(self, storage, path);
        };

        // We have a path that represents a valid solution to the constraint set. Check if the
        // solution satisfies all of the typevars' declared upper bounds (TODO and constraints).
        let upper_bounds = validations.upper_bounds.as_slice();
        let constrained = validations.constrained.as_slice();
        self.validate_upper_bound(
            db,
            env,
            storage,
            path,
            upper_bounds,
            constrained,
            process_satisfied,
        )
    }

    #[expect(clippy::too_many_arguments)]
    fn validate_upper_bound(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        upper_bounds: &Slice<BoundTypeVarInstance<'db>, UpperBound>,
        constrained: &Slice<BoundTypeVarInstance<'db>, Constrained<'db>>,
        process_satisfied: &ProcessSatisfied<'_, 'db, 'budget, Break>,
    ) -> ControlFlow<Break> {
        let Some(((&bound_typevar, upper_bound), upper_bounds)) = upper_bounds.split_first() else {
            // We've checked all typevars that have an upper bound. Next check the typevars with
            // declared constraints.
            return self.validate_constrained(
                db,
                env,
                storage,
                path,
                constrained,
                process_satisfied,
            );
        };

        let Some(constraints) = upper_bound.constraints.as_deref() else {
            // This upper bound is entirely unsatisfiable.
            return ControlFlow::Continue(());
        };

        if self.inferred_lower_satisfies_upper_bound(db, env, storage, path, bound_typevar)?
            != Some(true)
        {
            return ControlFlow::Continue(());
        }

        // Verify that we can add all of the upper bound's constraints to the current path without
        // making it unsatisfiable. If we can, make a recursive call to check the next typevar with
        // an upper bound.
        self.visit_constraints_and_then(
            db,
            env,
            storage,
            path,
            constraints,
            &|this, storage, path| {
                this.validate_upper_bound(
                    db,
                    env,
                    storage,
                    path,
                    upper_bounds,
                    constrained,
                    process_satisfied,
                )
            },
        )
    }

    fn validate_constrained(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        constrained: &Slice<BoundTypeVarInstance<'db>, Constrained<'db>>,
        process_satisfied: &ProcessSatisfied<'_, 'db, 'budget, Break>,
    ) -> ControlFlow<Break> {
        let Some(((&bound_typevar, constrained_typevar), constrained)) = constrained.split_first()
        else {
            // We've checked all constrained typevars, and we now know that the candidate solution
            // is valid.
            return process_satisfied(self, storage, path);
        };

        // Constrained typevars are more complex than bounded typevars, since they introduce a
        // disjunction; and because they are _equivalence_ bounds, not _upper_ bounds. As long as
        // the candidate solution satisfies _at least one_ of the declared constraints, the
        // solution is valid.
        //
        // Naively, that means we would just check each of the declared constraints separately,
        // adding the respective equivalence bound to the current path. Because the constraint
        // gives an equivalence bound, this will "tighten" the solution to be exactly the declared
        // constraint, as long as the solution satisfies that constraint. If more than one declared
        // constraint is valid, we first prune them with a "tightest constraint wins" heuristic. If
        // there are still multiple valid declared constraints, it would be the caller's
        // responsibility to decide whether to report that as an ambiguous solve, or to do
        // something useful with the different possible solutions.
        //
        // However, if the candidate solution maps this typevar to a dynamic type, or to another
        // typevar, and that solution satisfies more than one declared constraint, then we _don't_
        // want to report separate tightened solutions for each compatible constraint. Rather, we
        // want to report the dynamic type or typevar itself as the solution.

        // First see if we should return a "family" solution. If multiple declared constraints are
        // satisfied, _and_ the solution is either dynamic or another typevar, then we can consider
        // using the solution as-is, rather than trying to force it to be exactly equal to one of
        // those constraints. (We call this a "family" solution since it's a single solution that
        // satisfies a family of compatible declared constraints.)
        //
        // Note that a fixed caller typevar can only be preserved when its constraints are a subset
        // of this typevar's constraints. A bounded typevar may specialize below its bound, so it
        // must be promoted to an individual declared constraint instead.
        let Some(evidence) = self.candidate_evidence(
            db,
            env,
            storage,
            path.positive_constraints()
                .map(|(constraint, _)| constraint),
            bound_typevar,
        )?
        else {
            // If the evidence is not satisfiable, then we can return early; none of the
            // constraints can possibly be satisfied.
            return ControlFlow::Continue(());
        };
        // A caller's constrained U can be the solution for T for every choice of U.
        // For example, U: (int, str) satisfies T: (int, str, bytes), even though neither
        // T = int nor T = str works for every U.
        let inferable = self.inferable;
        let is_witness = |ty: Type<'db>| {
            ty.as_typevar().is_some_and(|var| {
                !var.is_inferable(db, inferable)
                    && var.can_specialize_typevar(db, env, bound_typevar)
            })
        };
        let mut witnesses = SmallVec::<[_; 2]>::new();
        if inferable != TypeVarSet::All {
            let bounds = path.positive_constraints().filter_map(|(id, _)| {
                let (subject, ty) = storage.atomic_constraint_data(id).as_concrete()?;
                subject.is_same_typevar_as(db, bound_typevar).then_some(ty)
            });
            // Prefer the combined lower bound when both ends of the range are possible solutions.
            // A constrained caller variable in a lower intersection can witness that entire
            // lower bound. The remaining bounds still have to accept the same witness.
            let conjuncts = evidence.evidence_lower.into_iter().flat_map(|lower| {
                lower
                    .as_intersection()
                    .into_iter()
                    .flat_map(|intersection| intersection.iter_positive(db))
            });
            for ty in evidence
                .evidence_lower
                .into_iter()
                .chain(bounds)
                .chain(conjuncts)
            {
                if is_witness(ty) && !witnesses.contains(&ty) {
                    witnesses.push(ty);
                }
            }
        }
        let try_witness = |this: &mut Self,
                           storage: &mut ConstraintSetStorage<'db>,
                           path: &mut PathAssignments,
                           witness: Type<'db>| {
            let satisfied = Cell::new(false);
            let check_candidate: &ProcessSatisfied<'_, 'db, 'budget, Break> =
                &|this, storage, path| {
                    if this
                        .pending_candidate_solution(
                            db,
                            env,
                            storage,
                            path,
                            this.inferable,
                            &path.quantified_typevars,
                            None,
                        )?
                        .is_some()
                    {
                        satisfied.set(true);
                        return process_satisfied(this, storage, path);
                    }
                    ControlFlow::Continue(())
                };

            // With a lower bound L, prefer a declared choice C over a fixed U if
            // L <= C <= U for every specialization. If L is U itself, it is already
            // the narrowest possible solution.
            //
            // TODO: Rank viable fixed typevars and declared choices together in
            // `preferred_constraint`. Stop at the first valid candidate only when
            // it is preferred over all remaining candidates.
            if let Some(lower) = evidence.evidence_lower
                && lower != witness
                && let Some(preferred) =
                    constrained_typevar.preferred_constraint(db, env, true, |idx| {
                        let declared = &constrained_typevar.declared_constraints[idx];
                        declared.constraints.is_some()
                            && lower.is_subtype_of(db, env, declared.constrained_ty)
                            && declared.constrained_ty.is_subtype_of(db, env, witness)
                    })
            {
                this.validate_single_declared_constraint(
                    db,
                    env,
                    storage,
                    path,
                    bound_typevar,
                    &evidence,
                    &constrained_typevar.declared_constraints[preferred],
                    constrained,
                    check_candidate,
                )?;
                if satisfied.get() {
                    return ControlFlow::Continue(true);
                }
            }

            let equality = ConcreteEquivalenceBound::new(
                ConstraintProvenance::VALIDITY,
                bound_typevar,
                witness,
            );
            let equality = storage.intern_atomic_constraint(db, env, equality.into());
            this.visit_constraints_and_then(
                db,
                env,
                storage,
                path,
                &[equality],
                &|this, storage, path| {
                    this.validate_constrained(db, env, storage, path, constrained, check_candidate)
                },
            )?;
            ControlFlow::Continue(satisfied.into_inner())
        };
        for &witness in &witnesses {
            if try_witness(self, storage, path, witness)? {
                return ControlFlow::Continue(());
            }
        }

        let has_no_evidence = evidence.evidence_lower.is_none()
            && !evidence
                .upper
                .has_evidence_without_validity(EvidenceSource::All);
        let is_preservable_typevar = |typevar: BoundTypeVarInstance<'db>| {
            typevar.can_specialize_typevar(db, env, bound_typevar)
                || (typevar.is_inferable(db, self.inferable)
                    && bound_typevar.can_specialize_typevar(db, env, typevar))
        };
        let mut bounds = evidence
            .evidence_lower
            .into_iter()
            .chain(evidence.as_single_upper_bound(db, env));
        let mut try_family_solution =
            has_no_evidence || evidence.has_only_non_concrete_evidence == Some(true);
        for peer in bounds.clone().filter_map(Type::as_typevar) {
            if is_preservable_typevar(peer) {
                try_family_solution = true;
            } else if peer.is_inferable(db, self.inferable) {
                // Neither variable can stand for this family. Checking individual alternatives
                // retains directional assignments such as `bool <= int`.
                try_family_solution = false;
                break;
            }
        }

        let preserves_equivalent_family = evidence
            .family_equivalence
            .is_some_and(|peer| peer.can_specialize_typevar(db, env, bound_typevar));

        if try_family_solution {
            let has_preservable_typevar_evidence = bounds.any(|ty| {
                any_over_type(db, env, ty, false, |ty| {
                    ty.as_typevar().is_some_and(is_preservable_typevar)
                })
            });

            let mut potentially_satisfied_constraint_count = 0;
            for declared_constraint in &constrained_typevar.declared_constraints {
                let Some(constraints) = declared_constraint.constraints.as_deref() else {
                    continue;
                };

                let satisfied = Cell::new(false);
                self.visit_constraints_and_then(
                    db,
                    env,
                    storage,
                    path,
                    constraints,
                    &|_this, _storage, _path| {
                        // We don't need to use pending_candidate_solution here to verify that the
                        // solution is actually valid, because we can accept false positives. We
                        // will catch the failure when we fall through to the full family solution
                        // check below.
                        satisfied.set(true);
                        ControlFlow::Continue(())
                    },
                )?;

                if satisfied.into_inner() {
                    potentially_satisfied_constraint_count += 1;
                }
            }

            if potentially_satisfied_constraint_count > 1
                || (potentially_satisfied_constraint_count == 1 && preserves_equivalent_family)
            {
                // We're eligible to return a family solution, but first we need to find it! First
                // check any remaining constrained typevars with _no_ validity assignment for this
                // typevar.
                let previously_pending = self.pending.len();
                let has_family_solution = Cell::new(false);
                let individual_solution_is_required = Cell::new(false);
                self.validate_constrained(
                    db,
                    env,
                    storage,
                    path,
                    constrained,
                    &|this, storage, path| {
                        // Check which declared constraints are compatible with this complete
                        // solution for the remaining constrained typevars. Note that we _don't_
                        // update the candidate solution for those declared constraints — we want
                        // to return the family solution, after all. We just want to make sure that
                        // the individual declared constraints don't _invalidate_ that solution.
                        let mut satisfied_constraint_count = 0;
                        for declared_constraint in &constrained_typevar.declared_constraints {
                            let satisfied = Cell::new(false);
                            if let Some(constraints) = declared_constraint.constraints.as_deref() {
                                this.visit_constraints_and_then(
                                    db,
                                    env,
                                    storage,
                                    path,
                                    constraints,
                                    &|this, storage, path| {
                                        if !has_preservable_typevar_evidence
                                            && !this.evidence_satisfies_declared_constraint(
                                                db,
                                                env,
                                                storage,
                                                &evidence,
                                                declared_constraint.constrained_ty,
                                            )?
                                        {
                                            return ControlFlow::Continue(());
                                        }
                                        let solution = this.pending_candidate_solution(
                                            db,
                                            env,
                                            storage,
                                            path,
                                            this.inferable,
                                            &path.quantified_typevars,
                                            None,
                                        )?;
                                        if solution.is_some() {
                                            satisfied.set(true);
                                        }
                                        ControlFlow::Continue(())
                                    },
                                )?;
                            }
                            if satisfied.into_inner() {
                                satisfied_constraint_count += 1;
                            }
                        }

                        match satisfied_constraint_count {
                            0 => {
                                // This family solution does not satisfy _any_ of the declared
                                // constraints. It definitely cannot be used as a solution, and
                                // also does not affect whether any other potential family
                                // solutions can be used.
                                ControlFlow::Continue(())
                            }
                            1 => {
                                if preserves_equivalent_family {
                                    // A caller variable can remain a parametric witness even if
                                    // this path permits only one of its declared alternatives.
                                    has_family_solution.set(true);
                                    process_satisfied(this, storage, path)
                                } else {
                                    individual_solution_is_required.set(true);
                                    ControlFlow::Continue(())
                                }
                            }
                            _ => {
                                // This solution satisfies more than one declared constraint, so
                                // it's one of the eligible family solutions that we can report.
                                has_family_solution.set(true);
                                process_satisfied(this, storage, path)
                            }
                        }
                    },
                )?;

                // If we found at least one valid family solution, we can go ahead and return them.
                // If any potential family solution only matched a single declared constraint, we
                // need to fall through and find individual solutions
                // If every valid assignment for the remaining typevars admitted a family
                // solution, there is no need to also record the individual constraints.
                if has_family_solution.into_inner() && !individual_solution_is_required.into_inner()
                {
                    return ControlFlow::Continue(());
                }

                // If any family solution only matched a single declared constraint; or if we
                // didn't find any family solutions at all, we have to fall through and look for
                // individual solutions. Before proceeding, we remove any potential family
                // solutions we might have found during our search.
                self.pending.truncate(previously_pending);
            }
        }

        // We cannot return only family solutions, so also check which individual declared
        // constraints can be used in the solution.
        let previously_pending = self.pending.len();
        let has_lower_bound_evidence = path.positive_constraints().any(|(constraint, _)| {
            let constraint = storage.atomic_constraint_data(constraint);
            constraint.lower_bound_for(db, bound_typevar).is_some()
        });

        // A constraint preferred over every potentially valid alternative will also be preferred
        // over any subset of those alternatives. Try it first so that a successful branch can
        // discard the dominated alternatives before they multiply with later typevars.
        let preferred =
            constrained_typevar.preferred_constraint(db, env, has_lower_bound_evidence, |idx| {
                constrained_typevar.declared_constraints[idx]
                    .constraints
                    .is_some()
            });
        if let Some(preferred) = preferred
            && self.validate_single_declared_constraint(
                db,
                env,
                storage,
                path,
                bound_typevar,
                &evidence,
                &constrained_typevar.declared_constraints[preferred],
                constrained,
                process_satisfied,
            )?
        {
            return ControlFlow::Continue(());
        }

        let constraint_count = constrained_typevar.declared_constraints.len();
        let mut constraint_satisfied = SmallVec::<[bool; 4]>::with_capacity(constraint_count);
        let mut constraint_solutions =
            SmallVec::<[Range<usize>; 4]>::with_capacity(constraint_count);
        for (idx, declared_constraint) in
            constrained_typevar.declared_constraints.iter().enumerate()
        {
            let start = self.pending.len();
            if preferred == Some(idx) {
                // We already checked this one above.
                constraint_satisfied.push(false);
                constraint_solutions.push(start..start);
                continue;
            }

            let satisfied = self.validate_single_declared_constraint(
                db,
                env,
                storage,
                path,
                bound_typevar,
                &evidence,
                declared_constraint,
                constrained,
                process_satisfied,
            )?;
            let end = self.pending.len();
            constraint_satisfied.push(satisfied);
            constraint_solutions.push(start..end);
        }

        let satisfied_constraint_count = constraint_satisfied
            .iter()
            .filter(|satisfied| **satisfied)
            .count();
        // For `T <= U | None`, `T = U` may work even if no single declared choice does.
        // Try these witnesses last so `T <= U | int` can still select a declared `int`.
        // Keep the union intact when checking each witness against the full path.
        if satisfied_constraint_count == 0 && inferable != TypeVarSet::All {
            for witness in evidence
                .upper
                .iter_evidence(EvidenceSource::All)
                .filter_map(|ty| ty.resolve_type_alias(db).as_union())
                .flat_map(|union| union.elements(db).iter().copied())
            {
                if !is_witness(witness) || witnesses.contains(&witness) {
                    continue;
                }
                if try_witness(self, storage, path, witness)? {
                    return ControlFlow::Continue(());
                }
                witnesses.push(witness);
            }
        }
        if satisfied_constraint_count <= 1 {
            return ControlFlow::Continue(());
        }

        // At this point, we know that more than one constraint was satisfied. Check to see if any
        // one of them is preferred over all of the others. If so, we prefer that single solution.
        let preferred =
            constrained_typevar.preferred_constraint(db, env, has_lower_bound_evidence, |idx| {
                constraint_satisfied[idx]
            });

        // If there was a single preferred constraint, remove the solutions from the other
        // constraints. Otherwise keep them all, and let the caller decide how to handle the
        // ambiguity.
        if let Some(best) = preferred {
            let solutions = &constraint_solutions[best];
            self.pending.truncate(solutions.end);
            self.pending.drain(previously_pending..solutions.start);
        }

        ControlFlow::Continue(())
    }

    #[expect(clippy::too_many_arguments)]
    fn validate_single_declared_constraint(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        bound_typevar: BoundTypeVarInstance<'db>,
        evidence: &CandidateTypeVarSolution<'db>,
        declared_constraint: &DeclaredConstraint<'db>,
        constrained: &Slice<BoundTypeVarInstance<'db>, Constrained<'db>>,
        process_satisfied: &ProcessSatisfied<'_, 'db, 'budget, Break>,
    ) -> ControlFlow<Break, bool> {
        let satisfied = Cell::new(false);
        if let Some(constraints) = declared_constraint.constraints.as_deref() {
            self.with_declared_constraint_solution(
                db,
                bound_typevar,
                declared_constraint.constrained_ty,
                |this| {
                    this.visit_constraints_and_then(
                        db,
                        env,
                        storage,
                        path,
                        constraints,
                        &|this, storage, path| {
                            // Selecting a concrete constraint must not specialize a caller's fixed
                            // typevar: `S & str <= int` may hold for some `S`, but not for every `S`.
                            if !this.evidence_satisfies_declared_constraint(
                                db,
                                env,
                                storage,
                                evidence,
                                declared_constraint.constrained_ty,
                            )? {
                                return ControlFlow::Continue(());
                            }

                            // The candidate solution satisfies this declared constraint, but we still
                            // need to check any remaining constrained typevars.
                            this.validate_constrained(
                                db,
                                env,
                                storage,
                                path,
                                constrained,
                                &|this, storage, path| {
                                    satisfied.set(true);
                                    process_satisfied(this, storage, path)
                                },
                            )
                        },
                    )
                },
            )?;
        }
        ControlFlow::Continue(satisfied.into_inner())
    }

    /// Create a pending candidate solution for the current path.
    ///
    /// This method is fallible because a path to the `true` terminal might still be unsatisfiable,
    /// if it introduces conflicting bounds for a typevar. (The sequent map _should_ detect most
    /// cases of conflicting bounds, but we have some final last-minute checks here to catch cases
    /// that the sequent map can't handle yet.)
    ///
    /// TODO(dcreager): I consider this a bug in the sequent map, which should be addressed in its
    /// own right, since there are many other methods that assume that a path to `true` terminal
    /// indicates satisfiability.
    #[expect(clippy::too_many_arguments)]
    fn pending_candidate_solution<B: From<ProjectionError>>(
        &self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &PathAssignments,
        inferable: TypeVarSet<'db>,
        hidden: &Support,
        typevar_violations: Option<
            &FxHashMap<BoundTypeVarInstance<'db>, SolutionViolationKind<'db>>,
        >,
    ) -> ControlFlow<B, Option<PendingCandidateSolution<'db>>> {
        // Sort the constraints in each path by their `source_order`s, to ensure that we construct
        // any unions or intersections in our type mappings in a stable order. Constraints might
        // come out of `PathAssignments` with identical `source_order`s, but if they do, those
        // "tied" constraints will still be ordered in a stable way. So we need a stable sort to
        // retain that stable per-tie ordering.
        let mut typevars: Vec<_> = path
            .positive_constraints()
            // Ignore any constraints that were replaced with other constraints on this path due to
            // substituting an exact type for some typevar.
            .filter(|(constraint, _)| !path.constraint_is_substituted(*constraint))
            // Ignore any constraints that reference a quantified-away typevar. Those are local to
            // the existential's body, and should not leak outside. The sequent map should have
            // propagated any information about how the quantified-away typevars related to the
            // inferable typevars.
            .filter(|(constraint, _)| {
                let constraint_support = storage.constraint_support(constraint.into_inner());
                !hidden.overlaps_with(constraint_support)
            })
            .map(|(constraint, source_constraint)| {
                let source_order = self
                    .source_orders
                    .get_index_of(&source_constraint)
                    .expect("every TDD constraint should have a source order");
                (constraint, source_order)
            })
            .collect();
        typevars.sort_by_key(|(_, source_order)| *source_order);
        let source_orders = typevars
            .iter()
            .map(|(_, source_order)| *source_order)
            .collect();

        // Then collect the combined lower and upper bounds for each typevar.
        // Different materializations can refer to the same logical typevar. Group their
        // constraints by the identity used by the storage and its validity constraints.
        let mut mappings: FxIndexMap<TypeVarId, CandidateTypeVarSolver<'db>> =
            FxIndexMap::default();

        let is_useful_bound = |constraint: AtomicConstraint<'db>, bound: Type<'db>| {
            constraint.provides_candidate_bound(
                db,
                env,
                Some(bound),
                self.unspecialized_type_var_policy,
            )
        };

        for (constraint, _) in typevars {
            let constraint = storage.atomic_constraint_data(constraint);
            match constraint {
                AtomicConstraint::ConcreteLower(lower)
                    if lower.typevar.is_inferable(db, inferable)
                        && is_useful_bound(constraint, lower.bound) =>
                {
                    let solver = mappings
                        .entry(storage.typevar_id(db, lower.typevar))
                        .or_default();
                    solver.add_constraint(db, lower.typevar, constraint);
                }
                AtomicConstraint::ConcreteUpper(upper)
                    if upper.typevar.is_inferable(db, inferable)
                        && is_useful_bound(constraint, upper.bound) =>
                {
                    let solver = mappings
                        .entry(storage.typevar_id(db, upper.typevar))
                        .or_default();
                    solver.add_constraint(db, upper.typevar, constraint);
                }
                AtomicConstraint::ConcreteEquivalence(equivalence)
                    if equivalence.typevar.is_inferable(db, inferable)
                        && is_useful_bound(constraint, equivalence.bound) =>
                {
                    let solver = mappings
                        .entry(storage.typevar_id(db, equivalence.typevar))
                        .or_default();
                    solver.add_constraint(db, equivalence.typevar, constraint);
                }
                AtomicConstraint::TypeVarRange(bound) => {
                    // A direct relationship between an inferable and non-inferable typevar must
                    // contribute bounds for both endpoints. Contextual inference relies on the
                    // reverse, non-inferable binding to preserve relationships to outer typevars.
                    if !bound.left.is_inferable(db, inferable)
                        && !bound.right.is_inferable(db, inferable)
                    {
                        continue;
                    }
                    if is_useful_bound(constraint, Type::TypeVar(bound.right)) {
                        let solver = mappings
                            .entry(storage.typevar_id(db, bound.left))
                            .or_default();
                        solver.add_constraint(db, bound.left, constraint);
                    }
                    if is_useful_bound(constraint, Type::TypeVar(bound.left)) {
                        let solver = mappings
                            .entry(storage.typevar_id(db, bound.right))
                            .or_default();
                        solver.add_constraint(db, bound.right, constraint);
                    }
                }
                AtomicConstraint::TypeVarEquivalence(bound) => {
                    // A direct relationship between an inferable and non-inferable typevar must
                    // contribute bounds for both endpoints. Contextual inference relies on the
                    // reverse, non-inferable binding to preserve relationships to outer typevars.
                    let (left, right) = bound.in_builder(db, storage);
                    if !left.is_inferable(db, inferable) && !right.is_inferable(db, inferable) {
                        continue;
                    }
                    if is_useful_bound(constraint, Type::TypeVar(right)) {
                        let solver = mappings.entry(storage.typevar_id(db, left)).or_default();
                        solver.add_constraint(db, left, constraint);
                    }
                    if is_useful_bound(constraint, Type::TypeVar(left)) {
                        let solver = mappings.entry(storage.typevar_id(db, right)).or_default();
                        solver.add_constraint(db, right, constraint);
                    }
                }
                AtomicConstraint::ConcreteLower(_)
                | AtomicConstraint::ConcreteUpper(_)
                | AtomicConstraint::ConcreteEquivalence(_) => {}
            }
        }

        // Scoped paths are replayed with the full caller conditions. Reject a bound here
        // only if it cannot hold for any assignment, even when it constrains a caller variable.
        let bound_variables =
            if self.positive_locals.iter().next().is_some() || !self.negative_scopes.is_empty() {
                TypeVarSet::All
            } else {
                inferable
            };
        let mut violations = Vec::new();
        let mut typevars = Vec::with_capacity(mappings.len());
        for (typevar, solver) in mappings {
            let bound_typevar = storage.typevar_data(typevar);
            let Some(mut solution) = continue_if_ok(solver.finish(
                db,
                env,
                bound_typevar,
                bound_variables,
                &self.context,
            ))?
            else {
                return ControlFlow::Continue(None);
            };
            let argument = match self
                .declared_constraint_solutions
                .get(&bound_typevar.identity(db))
            {
                Some(&ty) => {
                    solution.selected_declared_constraint = Some(ty);
                    Some(ty)
                }
                None => solution
                    .has_lower_inference()
                    .then(|| solution.effective_lower(db, env, EvidenceSource::All)),
            };

            if let Some(typevar_violations) = typevar_violations
                && let Some(kind) = typevar_violations.get(&bound_typevar)
            {
                violations.push(SolutionViolation {
                    bound_typevar,
                    variance: solution.variance(),
                    kind: match kind {
                        SolutionViolationKind::UpperBound(_) => {
                            SolutionViolationKind::UpperBound(argument)
                        }
                        kind @ SolutionViolationKind::Constraints { .. } => kind.clone(),
                    },
                });
            }

            typevars.push(solution);
        }
        let typevars = typevars.into_boxed_slice();

        let validity = match typevar_violations {
            None => SolutionValidity::Valid,
            Some(_) if violations.is_empty() => return ControlFlow::Continue(None),
            Some(_) => SolutionValidity::Invalid(violations.into_boxed_slice()),
        };
        let candidate = CandidateSolution {
            typevars,
            validity,
            residual: None,
        };
        let pending = PendingCandidateSolution {
            candidate,
            source_orders,
        };
        ControlFlow::Continue(Some(pending))
    }

    fn signed_path(
        &self,
        storage: &mut ConstraintSetStorage<'db>,
        path: &PathAssignments,
        negative_scopes_from: usize,
    ) -> Result<(NodeId, Option<SourceOrderId>), ProjectionError> {
        let mut node = ALWAYS_TRUE;
        let mut source_order = None;
        let mut assignments: Vec<_> = path.assignments.iter().collect();
        // Keep the same evidence order as the independent candidate bounds, including
        // stable ordering between assignments derived from the same source constraint.
        assignments.sort_by_key(|(_, (source_constraint, _))| {
            self.source_orders
                .get_index_of(source_constraint)
                .expect("every TDD constraint should have a source order")
        });
        for (&assignment, _) in assignments {
            let (condition, order) = match assignment {
                Assignment::Positive(id) => Node::new_constraint(storage, id.into_inner()),
                Assignment::Negative(id) => {
                    let (condition, order) = Node::new_constraint(storage, id.into_inner());
                    (
                        condition.negate(storage, self.context.limits.construction)?,
                        order,
                    )
                }
                Assignment::Unconstrained(_) => continue,
            };
            node = node.and(storage, condition, self.context.limits.construction)?;
            source_order = storage.ordered_source_order(source_order, order);
        }
        self.include_negative_scopes(storage, node, source_order, negative_scopes_from)
    }

    fn include_negative_scopes(
        &self,
        storage: &mut ConstraintSetStorage<'db>,
        mut node: NodeId,
        mut source_order: Option<SourceOrderId>,
        from: usize,
    ) -> Result<(NodeId, Option<SourceOrderId>), ProjectionError> {
        for scope in &self.negative_scopes[from..] {
            let (condition, order) = Node::new_constraint(storage, *scope);
            let condition = condition.negate(storage, self.context.limits.construction)?;
            node = node.and(storage, condition, self.context.limits.construction)?;
            source_order = storage.ordered_source_order(source_order, order);
        }
        Ok((node, source_order))
    }

    fn found_satisfied_path(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &PathAssignments,
    ) -> ControlFlow<Break, bool> {
        let Some(mut pending) = self.pending_candidate_solution(
            db,
            env,
            storage,
            path,
            self.inferable,
            &path.quantified_typevars,
            None,
        )?
        else {
            return ControlFlow::Continue(false);
        };
        self.context
            .limits
            .satisfied_path()
            .map_break(Break::Limits)?;
        if self.positive_locals.iter().next().is_some() || !self.negative_scopes.is_empty() {
            let (node, source_order) =
                continue_if_ok(if self.positive_locals.iter().next().is_some() {
                    self.signed_path(storage, path, 0)
                } else {
                    // Refinement can split on an outer variable even when the selected callers
                    // satisfy the original relation on both sides of that split.
                    self.include_negative_scopes(
                        storage,
                        self.original_node,
                        self.original_source_order,
                        0,
                    )
                })?;
            let relation = match node.node() {
                Node::Interior(root) => OwnedConstraintSetBuilder::snapshot(
                    storage,
                    root,
                    source_order.expect("nonterminal path has source order"),
                ),
                Node::AlwaysTrue | Node::AlwaysFalse => OwnedConstraintSet {
                    node,
                    source_order: None,
                    inner: None,
                },
            };
            let locals = TypeVarSet::from_typevars(
                db,
                self.positive_locals
                    .iter()
                    .map(|id| storage.typevar_data(id)),
            );
            let inferable = if self.inferable == TypeVarSet::All {
                TypeVarSet::from_typevars(
                    db,
                    storage
                        .node_support(node)
                        .into_iter()
                        .flat_map(Support::iter)
                        .map(|id| storage.typevar_data(id))
                        .filter(|typevar| !typevar.is_inferable(db, locals)),
                )
            } else {
                self.inferable
            };
            pending.candidate.residual = Some(CandidateResidual {
                relation,
                locals,
                inferable,
                unspecialized_type_var_policy: self.unspecialized_type_var_policy,
            });
        }
        self.pending.push(pending);
        ControlFlow::Continue(true)
    }

    /// Having already determined that a satisfiable path violates the declared upper bounds (TODO
    /// and constraints) of the relevant typevars, determines _which particular_ upper bounds or
    /// constraints were violated. Adds an [`Invalid`][SolutionValidity::Invalid] candidate
    /// solution for the path recording those violations, so that a later stage can transform them
    /// into useful diagnostics.
    fn attribute_typevar_failures(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        path: &mut PathAssignments,
        upper_bounds: &Slice<BoundTypeVarInstance<'db>, UpperBound>,
        constrained: &Slice<BoundTypeVarInstance<'db>, Constrained<'db>>,
    ) -> ControlFlow<Break> {
        if let Some(remaining) = &mut self.remaining_failed_paths {
            let Some(next) = remaining.checked_sub(1) else {
                return ControlFlow::Break(Break::Limits(ProjectionError::TraversalBudgetExceeded));
            };
            *remaining = next;
        }
        let mut violations = FxHashMap::default();

        for (bound_typevar, upper_bound) in upper_bounds {
            let satisfied = Cell::new(false);
            let Some(lower_satisfied) =
                self.inferred_lower_satisfies_upper_bound(db, env, storage, path, *bound_typevar)?
            else {
                // An incomplete proof cannot justify attributing an upper-bound violation.
                return ControlFlow::Continue(());
            };
            if lower_satisfied && let Some(constraints) = upper_bound.constraints.as_deref() {
                self.visit_constraints_and_then(
                    db,
                    env,
                    storage,
                    path,
                    constraints,
                    &|this, storage, path| {
                        let pending = this.pending_candidate_solution(
                            db,
                            env,
                            storage,
                            path,
                            this.inferable,
                            &path.quantified_typevars,
                            None,
                        )?;
                        if pending.is_some() {
                            satisfied.set(true);
                        }
                        ControlFlow::Continue(())
                    },
                )?;
            }
            if !satisfied.into_inner() {
                violations.insert(*bound_typevar, SolutionViolationKind::UpperBound(None));
            }
        }

        // Only constrained variables need the original evidence in source order.
        let inference_constraints = if constrained.is_empty() {
            Vec::new()
        } else {
            let mut constraints: Vec<_> = path.positive_constraints().collect();
            constraints.sort_by_key(|(_, source)| self.source_orders.get_index_of(source));
            constraints
        };
        for (bound_typevar, constrained_typevar) in constrained {
            let Some(evidence) = self.candidate_evidence(
                db,
                env,
                storage,
                inference_constraints
                    .iter()
                    .map(|(constraint, _)| *constraint),
                *bound_typevar,
            )?
            else {
                continue;
            };

            let satisfied = Cell::new(false);
            for declared_constraint in &constrained_typevar.declared_constraints {
                if let Some(constraints) = declared_constraint.constraints.as_deref() {
                    self.visit_constraints_and_then(
                        db,
                        env,
                        storage,
                        path,
                        constraints,
                        &|this, storage, path| {
                            if !this.evidence_satisfies_declared_constraint(
                                db,
                                env,
                                storage,
                                &evidence,
                                declared_constraint.constrained_ty,
                            )? {
                                return ControlFlow::Continue(());
                            }
                            let pending = this.pending_candidate_solution(
                                db,
                                env,
                                storage,
                                path,
                                this.inferable,
                                &path.quantified_typevars,
                                None,
                            )?;
                            if pending.is_some() {
                                satisfied.set(true);
                            }
                            ControlFlow::Continue(())
                        },
                    )?;
                }
            }
            if !satisfied.into_inner()
                && let Some(evidence) = continue_if_ok(self.constraint_failure_evidence(
                    db,
                    env,
                    storage,
                    &evidence,
                    constrained_typevar,
                ))?
            {
                violations.insert(
                    *bound_typevar,
                    SolutionViolationKind::Constraints {
                        constraints: constrained_typevar.typevar_constraints,
                        evidence,
                    },
                );
            }
        }

        // Complete validation failed, but no single declaration explains why. The declarations
        // are only inconsistent in combination, so there is no attributable candidate to retain.
        if violations.is_empty() {
            return ControlFlow::Continue(());
        }

        if let Some(pending) = self.pending_candidate_solution(
            db,
            env,
            storage,
            path,
            self.inferable,
            &path.quantified_typevars,
            Some(&violations),
        )? {
            self.context
                .limits
                .satisfied_path()
                .map_break(Break::Limits)?;
            self.pending.push(pending);
        }
        ControlFlow::Continue(())
    }

    pub(super) fn finish(mut self) -> CandidateSolutions<'db> {
        if self.pending.is_empty() && !self.incomplete {
            return CandidateSolutions::Unsatisfiable;
        }
        if let [single] = self.pending.as_slice()
            && single.candidate.typevars.is_empty()
            && single.candidate.residual.is_none()
            && !self.incomplete
        {
            return CandidateSolutions::Unconstrained;
        }

        self.pending.sort_by(|pending1, pending2| {
            let source_orders1 = pending1.source_orders.iter().copied();
            let source_orders2 = pending2.source_orders.iter().copied();
            source_orders1.cmp(source_orders2)
        });

        let result = self
            .pending
            .drain(..)
            .map(|pending| pending.candidate)
            .collect();
        CandidateSolutions::Constrained {
            inferable: self.inferable,
            paths: result,
            incomplete: self.incomplete,
        }
    }
}

/// Validations that must be verified for each candidate solution.
/// Immutable declaration context shared by ordinary proof-cache entries.
#[derive(Clone, Eq, PartialEq)]
struct OrdinaryProofContext<'db> {
    policy: UnspecializedTypeVarPolicy,
    validation_support: Option<Support>,
    validations: Option<Validations<'db>>,
}

#[derive(Clone, Default, Eq, PartialEq)]
pub(super) struct Validations<'db> {
    /// Type variables whose assignments can affect declared-domain validation.
    support: Support,
    upper_bounds: FxIndexMap<BoundTypeVarInstance<'db>, UpperBound>,
    constrained: FxIndexMap<BoundTypeVarInstance<'db>, Constrained<'db>>,
}

type ValidationConstraints = Option<SmallVec<[AtomicConstraintId; 4]>>;

#[derive(Clone, Eq, PartialEq)]
struct UpperBound {
    constraints: ValidationConstraints,
}

#[derive(Clone, Eq, PartialEq)]
struct Constrained<'db> {
    typevar_constraints: TypeVarConstraints<'db>,
    declared_constraints: SmallVec<[DeclaredConstraint<'db>; 4]>,
}

#[derive(Clone, Eq, PartialEq)]
struct DeclaredConstraint<'db> {
    constraints: ValidationConstraints,
    constrained_ty: Type<'db>,
}

impl<'db> Validations<'db> {
    /// The declared domain used by proof traversal and witness replay.
    pub(super) fn as_constraint_set(
        &self,
        storage: &mut ConstraintSetStorage<'db>,
        budget: &ConstructionBudget,
    ) -> Result<(NodeId, Option<SourceOrderId>), ProjectionError> {
        let conjunction = |storage: &mut ConstraintSetStorage<'db>,
                           constraints: &ValidationConstraints| {
            let Some(constraints) = constraints else {
                return Ok((ALWAYS_FALSE, None));
            };
            constraints
                .iter()
                .try_fold((ALWAYS_TRUE, None), |(node, source_order), &constraint| {
                    let (next, next_order) = Node::new_constraint(storage, constraint.into_inner());
                    let node = node.and(storage, next, budget)?;
                    let source_order = storage.ordered_source_order(source_order, next_order);
                    Ok((node, source_order))
                })
        };
        let mut node = ALWAYS_TRUE;
        let mut source_order = None;
        for bound in self.upper_bounds.values() {
            let (next, next_order) = conjunction(storage, &bound.constraints)?;
            node = node.and(storage, next, budget)?;
            source_order = storage.ordered_source_order(source_order, next_order);
        }
        for domain in self.constrained.values() {
            let mut alternatives = ALWAYS_FALSE;
            let mut alternative_order = None;
            for declared in &domain.declared_constraints {
                let (next, next_order) = conjunction(storage, &declared.constraints)?;
                alternatives = alternatives.or(storage, next, budget)?;
                alternative_order = storage.ordered_source_order(alternative_order, next_order);
            }
            node = node.and(storage, alternatives, budget)?;
            source_order = storage.ordered_source_order(source_order, alternative_order);
        }
        Ok((node, source_order))
    }

    pub(super) fn constraints(&self) -> impl Iterator<Item = AtomicConstraintId> + Clone {
        self.upper_bounds
            .values()
            .map(|bound| &bound.constraints)
            .chain(
                self.constrained
                    .values()
                    .flat_map(|bound| &bound.declared_constraints)
                    .map(|bound| &bound.constraints),
            )
            .flat_map(|constraints| constraints.iter().flatten().copied())
    }

    /// A binder owns only its locals' declarations. Types mentioned by those declarations remain
    /// free, and their declarations follow the outer query's validation policy.
    pub(super) fn from_locals(
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        locals: &Support,
    ) -> Self {
        let mut result = Self::default();
        let mut dependencies = Support::default();
        let mut seen = locals.clone();
        for local in locals.iter() {
            let bound_typevar = storage.typevar_data(local);
            result.add_typevar(
                db,
                env,
                storage,
                TypeVarSet::All,
                &mut dependencies,
                &mut seen,
                bound_typevar,
            );
        }
        result
    }

    pub(super) fn from_support(
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        inferable: TypeVarSet<'db>,
        all_typevars: &Support,
        excluded: TypeVarSet<'db>,
    ) -> Self {
        let mut result = Self::default();
        let mut typevar_queue = all_typevars.clone();
        let mut seen_typevars = Support::default();
        while let Some(typevar) = typevar_queue.pop() {
            seen_typevars.insert(typevar);
            let bound_typevar = storage.typevar_data(typevar);
            if bound_typevar.is_inferable(db, excluded) {
                continue;
            }
            if !bound_typevar.is_inferable(db, inferable) {
                continue;
            }
            result.add_typevar(
                db,
                env,
                storage,
                inferable,
                &mut typevar_queue,
                &mut seen_typevars,
                bound_typevar,
            );
        }
        result
    }

    #[expect(clippy::too_many_arguments)]
    fn add_typevar(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        inferable: TypeVarSet<'db>,
        typevar_queue: &mut Support,
        seen_typevars: &mut Support,
        bound_typevar: BoundTypeVarInstance<'db>,
    ) {
        let Some(bound_or_constraints) = bound_typevar.typevar(db).bound_or_constraints(db, env)
        else {
            return;
        };
        match bound_or_constraints {
            TypeVarBoundOrConstraints::UpperBound(bound) => self.add_upper_bound(
                db,
                env,
                storage,
                inferable,
                typevar_queue,
                seen_typevars,
                bound_typevar,
                bound,
            ),
            TypeVarBoundOrConstraints::Constraints(declared_constraints) => self.add_constrained(
                db,
                env,
                storage,
                inferable,
                typevar_queue,
                seen_typevars,
                bound_typevar,
                declared_constraints,
            ),
        }
    }

    fn intern_typevar_constraints(
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        typevar_queue: &mut Support,
        seen_typevars: &mut Support,
        constraints: impl Iterator<Item = Result<AtomicConstraint<'db>, UnsatisfiableBound>>,
    ) -> ValidationConstraints {
        let constraints: ValidationConstraints = constraints
            .map(Result::ok)
            .map(|constraint| {
                constraint.map(|constraint| storage.intern_atomic_constraint(db, env, constraint))
            })
            .collect();

        // Outer-query validation also follows declarations of typevars mentioned in these bounds.
        // Binder validation only checks its owned locals and leaves this dependency queue unused.
        // TODO: Consider calculating dependencies at construction time.
        for constraint in constraints.iter().flatten() {
            let constraint_support = storage.constraint_support(constraint.into_inner());
            let new_typevars = constraint_support - &*seen_typevars;
            *typevar_queue |= &new_typevars;
        }

        constraints
    }

    #[expect(clippy::too_many_arguments)]
    fn add_upper_bound(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        inferable: TypeVarSet<'db>,
        typevar_queue: &mut Support,
        seen_typevars: &mut Support,
        bound_typevar: BoundTypeVarInstance<'db>,
        bound: Type<'db>,
    ) {
        self.upper_bounds.entry(bound_typevar).or_insert_with(|| {
            let constraints = AtomicConstraint::new_upper_bound(
                db,
                env,
                ConstraintProvenance::VALIDITY,
                bound_typevar,
                bound,
                inferable,
            );
            let constraints = Self::intern_typevar_constraints(
                db,
                env,
                storage,
                typevar_queue,
                seen_typevars,
                constraints,
            );
            UpperBound { constraints }
        });
    }

    #[expect(clippy::too_many_arguments)]
    fn add_constrained(
        &mut self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        storage: &mut ConstraintSetStorage<'db>,
        inferable: TypeVarSet<'db>,
        typevar_queue: &mut Support,
        seen_typevars: &mut Support,
        bound_typevar: BoundTypeVarInstance<'db>,
        declared_constraints: TypeVarConstraints<'db>,
    ) {
        self.constrained.entry(bound_typevar).or_insert_with(|| {
            let validations = declared_constraints
                .elements(db)
                .iter()
                .map(|&constrained_ty| {
                    let constraints = AtomicConstraint::new_equivalence_bound(
                        db,
                        env,
                        ConstraintProvenance::VALIDITY,
                        bound_typevar,
                        constrained_ty,
                        inferable,
                    );
                    let constraints = Self::intern_typevar_constraints(
                        db,
                        env,
                        storage,
                        typevar_queue,
                        seen_typevars,
                        constraints,
                    );
                    DeclaredConstraint {
                        constraints,
                        constrained_ty,
                    }
                })
                .collect();
            Constrained {
                typevar_constraints: declared_constraints,
                declared_constraints: validations,
            }
        });
    }
}

impl<'db> Constrained<'db> {
    fn preferred_constraint(
        &self,
        db: &'db dyn Db,
        env: &ProgramEnvironment<'db>,
        has_lower_bound_evidence: bool,
        is_eligible: impl Fn(usize) -> bool,
    ) -> Option<usize> {
        'candidate: for (candidate_idx, declared_constraint) in
            self.declared_constraints.iter().enumerate()
        {
            if !is_eligible(candidate_idx) {
                continue;
            }

            let candidate = declared_constraint.constrained_ty;
            for (other_idx, other_constraint) in self.declared_constraints.iter().enumerate() {
                if candidate_idx == other_idx || !is_eligible(other_idx) {
                    continue;
                }

                let other = other_constraint.constrained_ty;
                let candidate_assignable_to_other = candidate.is_assignable_to(db, env, other);
                let other_assignable_to_candidate = other.is_assignable_to(db, env, candidate);

                // Lower-bound evidence asks for the narrowest compatible declared constraint
                // above the lower bound. With only upper-bound evidence, ask for the widest
                // compatible declared constraint below the upper bound. If the candidates are
                // assignable in both directions, prefer a fully static constraint over a gradual
                // one. Equivalent constraints preserve declaration order.
                let candidate_is_at_least_as_good =
                    match (candidate_assignable_to_other, other_assignable_to_candidate) {
                        (false, false) => false,
                        (true, false) => has_lower_bound_evidence,
                        (false, true) => !has_lower_bound_evidence,
                        (true, true) => {
                            candidate.is_fully_static(db, env) || !other.is_fully_static(db, env)
                        }
                    };
                if !candidate_is_at_least_as_good {
                    continue 'candidate;
                }
            }

            return Some(candidate_idx);
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::db::tests::setup_db;
    use crate::types::TypeVarVariance;
    use crate::types::constraints::tests::quantify_constraint;
    use crate::types::constraints::{SolutionPaths, Solutions};
    use ruff_python_ast::name::Name;

    use crate::place::global_symbol;
    use ruff_db::files::system_path_to_file;
    use ruff_db::system::DbWithWritableSystem;
    use ty_python_core::ProgramFile;

    #[test]
    fn incomplete_fixed_upper_bound_is_not_a_diagnostic_violation() -> anyhow::Result<()> {
        let mut db = setup_db();
        db.write_dedented(
            "/src/a.py",
            r#"
            from collections.abc import Callable
            def identity[Local](value: Local) -> Local: ...
            def bound[Free](value: Callable[[str], Free]) -> None: ...
            "#,
        )?;
        let db = &db;
        let env = db.program_environment();
        let file = system_path_to_file(db, "/src/a.py")?;
        let file = ProgramFile::new(db, file, env.program(db));
        let identity = global_symbol(db, file, "identity").place.expect_type();
        let Type::FunctionLiteral(identity) = identity else {
            anyhow::bail!("expected generic identity function");
        };
        let [signature] = identity.signature(db).overloads.as_slice() else {
            anyhow::bail!("expected one generic identity signature");
        };
        let lower = Type::single_callable(db, signature.clone());
        let bound = global_symbol(db, file, "bound").place.expect_type();
        let bindings = bound.bindings(db, &env);
        let callable = bindings
            .single_element()
            .ok_or_else(|| anyhow::anyhow!("expected one bound callable"))?;
        let [binding] = callable.overloads() else {
            anyhow::bail!("expected one bound overload");
        };
        let [parameter] = binding.signature.parameters().iter().as_slice() else {
            anyhow::bail!("expected one bound parameter");
        };
        let upper = parameter.annotated_type();
        let target = BoundTypeVarInstance::synthetic(
            db,
            &env,
            Name::new_static("Target"),
            TypeVarVariance::Invariant,
        )
        .map_bound_or_constraints(db, |_| Some(TypeVarBoundOrConstraints::UpperBound(upper)));
        let inferable = TypeVarSet::from_typevars(db, [target]);
        let builder = ConstraintSetBuilder::new();
        let relation = ConstraintSet::constrain_typevar_lower_bound(
            db,
            &env,
            builder.unlimited(),
            ConstraintProvenance::INFERRED,
            TypeVarSet::All,
            target,
            lower,
        );
        let relation = relation.diagram().expect("unlimited fixture construction");
        let mut storage = builder.storage.borrow_mut();
        let root = storage.interior_node_data(relation.node);
        let lower_atom = root
            .constraint
            .as_atomic(&storage)
            .ok_or_else(|| anyhow::anyhow!("expected actual lower-bound evidence"))?;

        // The real callable comparison quantifies Local in str <= Local <= Free. Exhaust
        // witness work rather than fabricating a proof outcome. First assert that this
        // fixture reaches the fixed-upper-bound query itself, so another incomplete path
        // cannot make the caller assertions pass accidentally.
        let source_orders = storage.calculate_source_orders(relation.source_order);
        let mut path = relation
            .node
            .path_assignments(db, &env, &mut storage, &source_orders);
        assert!(
            path.assume(
                db,
                &env,
                &mut storage,
                inferable,
                lower_atom.when_true(),
                UnspecializedTypeVarPolicy::Ignore,
                &ConstructionBudget::Unlimited,
            )
            .expect("unlimited fixture construction")
        );
        let source_orders = storage.calculate_source_orders(relation.source_order);
        let cache = crate::types::constraints::SolutionCache::default();
        let (mut walker, _) = SolutionWalker::for_node(
            db,
            &env,
            &mut storage,
            source_orders,
            inferable,
            SolutionContext::unbounded(&ConstructionBudget::Unlimited, &cache),
            (relation.node, relation.source_order),
        );
        walker.witness_budget = ProjectionTypeBudget::new(0);
        let ControlFlow::Continue(result) =
            walker.inferred_lower_satisfies_upper_bound(db, &env, &mut storage, &mut path, target)
        else {
            anyhow::bail!("unbounded traversal unexpectedly stopped");
        };
        assert_eq!(result, None);
        assert!(walker.incomplete);

        // Walk the original relation with its real declaration support. The terminal owner
        // performs upper-bound validation, then failure attribution when no path was certified.
        let source_orders = storage.calculate_source_orders(relation.source_order);
        let cache = crate::types::constraints::SolutionCache::default();
        let (mut walker, mut path) = SolutionWalker::for_node(
            db,
            &env,
            &mut storage,
            source_orders,
            inferable,
            SolutionContext::unbounded(&ConstructionBudget::Unlimited, &cache),
            (relation.node, relation.source_order),
        );
        walker.witness_budget = ProjectionTypeBudget::new(0);
        let support = storage.node_support(relation.node).cloned();
        let ControlFlow::Continue(()) = walker.visit_node(
            db,
            &env,
            &mut storage,
            &mut path,
            support.as_ref(),
            Polarity::Positive,
            relation.node,
        ) else {
            anyhow::bail!("unbounded traversal unexpectedly stopped");
        };
        assert!(walker.incomplete);
        assert!(
            walker.pending.is_empty(),
            "incomplete proof fabricated a candidate or violation"
        );
        let CandidateSolutions::Constrained {
            inferable: _,
            paths,
            incomplete,
        } = walker.finish()
        else {
            anyhow::bail!("incomplete bound proof must remain constrained");
        };
        assert!(incomplete);
        assert!(paths.is_empty());
        Ok(())
    }

    #[test]
    fn existential_proof_budget_is_shared_across_queries() {
        let db = setup_db();
        let db = &db;
        let env = db.program_environment();
        let [local, free] = ["Local", "Free"].map(|name| {
            BoundTypeVarInstance::synthetic(
                db,
                &env,
                Name::new_static(name),
                TypeVarVariance::Invariant,
            )
        });
        let builder = ConstraintSetBuilder::new();
        let body = ConstraintSet::constrain_typevar_equivalence_bound(
            db,
            &env,
            builder.unlimited(),
            ConstraintProvenance::INFERRED,
            TypeVarSet::All,
            local,
            Type::TypeVar(free),
        );
        // Truth normalization would settle this query before the walker's budget is used.
        let scoped = quantify_constraint(db, body, TypeVarSet::from_typevars(db, [local]));
        let negative = scoped.negate(db, builder.unlimited()).diagram().unwrap();
        let mut storage = builder.storage.borrow_mut();
        let source_orders = storage.calculate_source_orders(negative.source_order);
        let cache = crate::types::constraints::SolutionCache::default();
        let (mut walker, _) = SolutionWalker::for_node(
            db,
            &env,
            &mut storage,
            source_orders.clone(),
            TypeVarSet::None,
            SolutionContext::unbounded(&ConstructionBudget::Unlimited, &cache),
            (negative.node, negative.source_order),
        );
        // Local=Free is a complete witness under every outer specialization. Proving it
        // again must consume the same temporary-type budget, rather than replenish it.
        walker.witness_budget = ProjectionTypeBudget::new(1);
        for expected in [Satisfiability::Unsatisfiable, Satisfiability::Incomplete] {
            let mut path = negative
                .node
                .path_assignments(db, &env, &mut storage, &source_orders);
            let ControlFlow::Continue(actual) = walker.node_is_satisfiable_on_path(
                db,
                &env,
                &mut storage,
                &mut path,
                Polarity::Positive,
                negative.node,
                None,
            ) else {
                panic!("unbounded traversal unexpectedly stopped");
            };
            assert_eq!(actual, expected);
        }
        // An unresolved sibling does not obscure an independently certified solution.
        let mut path = PathAssignments::default();
        let ControlFlow::Continue(actual) = walker.node_is_satisfiable_on_path(
            db,
            &env,
            &mut storage,
            &mut path,
            Polarity::Positive,
            ALWAYS_TRUE,
            None,
        ) else {
            panic!("unbounded traversal unexpectedly stopped");
        };
        assert_eq!(actual, Satisfiability::Satisfiable);
        let mut path = negative
            .node
            .path_assignments(db, &env, &mut storage, &source_orders);
        let ControlFlow::Continue(()) = walker.visit_node(
            db,
            &env,
            &mut storage,
            &mut path,
            None,
            Polarity::Positive,
            negative.node,
        ) else {
            panic!("unbounded traversal unexpectedly stopped");
        };
        let candidates = walker.finish();
        drop(storage);
        assert_eq!(
            candidates.solve(db, &env, &builder),
            Solutions::Constrained(SolutionPaths::Incomplete(vec![]))
        );
    }
}
