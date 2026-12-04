use crate::Db;
use crate::reachability::is_reachable;
use get_size2::GetSize;
use itertools::Itertools;
use ruff_text_size::TextRange;
use ty_python_core::ProgramFile;
use ty_python_core::reachability_constraints::ScopedReachabilityConstraintId;
use ty_python_core::semantic_index;

#[derive(Debug, Clone, Copy, Eq, PartialEq, Hash, GetSize)]
pub struct UnreachableRange {
    pub range: TextRange,
    pub kind: UnreachableKind,
}

/// Classification for unreachable-code hints.
///
/// `Unconditional` means the code is unreachable regardless of the checked
/// Python version or platform, for example after a terminal statement:
///
/// ```python
/// def test():
///     return True
///     print("unreachable")
/// ```
///
/// `CurrentAnalysis` means the code is unreachable under the current analysis,
/// for example because of the configured Python version:
///
/// ```python
/// import sys
///
/// if sys.version_info <= (3, 10):
///     print("unreachable when checking with Python 3.11+")
/// ```
#[derive(Debug, Clone, Copy, Eq, PartialEq, Hash, Ord, PartialOrd, GetSize)]
pub enum UnreachableKind {
    Unconditional,
    CurrentAnalysis,
}

/// Returns merged unreachable ranges for unnecessary-code hints, sorted by source order.
///
/// Collects all unreachable ranges recorded in each scope's use-def map.
/// `ALWAYS_FALSE` constraints are classified as unconditional; all others are
/// unreachable only under the current analysis.
#[salsa::tracked(returns(deref), heap_size=ruff_memory_usage::heap_size)]
pub fn unreachable_ranges(db: &dyn Db, file: ProgramFile<'_>) -> Box<[UnreachableRange]> {
    let index = semantic_index(db, file);
    let mut unreachable = Vec::new();
    for scope_id in index.scope_ids() {
        let use_def = index.use_def_map(db, scope_id.file_scope_id(db));
        unreachable.extend(
            use_def
                .range_reachability()
                .filter_map(|(range, constraint)| {
                    (!is_reachable(db, use_def, constraint)).then_some(UnreachableRange {
                        range,
                        kind: if constraint == ScopedReachabilityConstraintId::ALWAYS_FALSE {
                            UnreachableKind::Unconditional
                        } else {
                            UnreachableKind::CurrentAnalysis
                        },
                    })
                }),
        );
    }

    merge_overlapping_ranges(unreachable)
}

fn merge_overlapping_ranges(mut ranges: Vec<UnreachableRange>) -> Box<[UnreachableRange]> {
    ranges.sort_unstable_by_key(|range| (range.range.start(), range.range.end(), range.kind));

    ranges
        .into_iter()
        .coalesce(|mut previous, range| {
            if range.range.start() < previous.range.end() {
                previous.range = TextRange::new(
                    previous.range.start(),
                    previous.range.end().max(range.range.end()),
                );
                previous.kind = previous.kind.max(range.kind);
                Ok(previous)
            } else {
                Err((previous, range))
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::{UnreachableKind, unreachable_ranges};
    use crate::db::tests::{TestDb, TestDbBuilder};
    use crate::types::infer::{TypeContext, infer_definition_types, infer_expression_types};
    use crate::{Db as _, HasType, SemanticModel};
    use anyhow::Context;
    use insta::assert_snapshot;
    use ruff_db::diagnostic::render::{FullRenderer, Renderer};
    use ruff_db::diagnostic::{
        Annotation, Diagnostic, DiagnosticId, DisplayDiagnosticConfig, Severity,
    };
    use ruff_db::files::{FileRange, system_path_to_file};
    use ruff_db::parsed::parsed_module;
    use ruff_db::system::DbWithWritableSystem as _;
    use ruff_python_ast::visitor::{self, Visitor};
    use ruff_python_ast::{self as ast, PythonVersion};
    use ruff_python_trivia::textwrap::dedent;
    use ruff_text_size::Ranged;
    use ty_python_core::ProgramFile;
    use ty_python_core::platform::PythonPlatform;
    use ty_python_core::semantic_index;

    const TEST_PATH: &str = "/src/main.py";

    #[derive(Clone, Copy, Debug)]
    enum FirstQuery {
        Inference,
        Reachability,
        Callee,
        Call,
    }

    fn collection_types_after_query(
        source: &str,
        first: FirstQuery,
    ) -> anyhow::Result<Vec<String>> {
        struct Expressions<'a>(Vec<&'a ast::Expr>);

        impl<'a> Visitor<'a> for Expressions<'a> {
            fn visit_expr(&mut self, expression: &'a ast::Expr) {
                let Self(expressions) = self;
                expressions.push(expression);
                visitor::walk_expr(self, expression);
            }
        }

        let db = TestDbBuilder::new().with_file(TEST_PATH, source).build()?;
        let file = system_path_to_file(&db, TEST_PATH)?;
        let program = db.program_file(file);
        let parsed = parsed_module(&db, program.python_file(&db)).load(&db);
        let mut expressions = Expressions(Vec::new());
        expressions.visit_body(parsed.suite());
        let find_expression = |text: &str| {
            expressions
                .0
                .iter()
                .rev()
                .copied()
                .find(|expression| &source[expression.range()] == text)
                .with_context(|| format!("expected expression {text:?}"))
        };
        let model = SemanticModel::new(&db, program);
        let environment = model.program_environment();
        let queried_expression = match first {
            FirstQuery::Inference => None,
            FirstQuery::Reachability => {
                assert_eq!(unreachable_ranges(&db, program), []);
                None
            }
            FirstQuery::Callee => {
                let expression = find_expression("values.append")?;
                Some(expression)
            }
            FirstQuery::Call => {
                let expression = find_expression("values.append(artifact)")?;
                Some(expression)
            }
        };
        if let Some(expression) = queried_expression {
            let index = semantic_index(&db, program);
            let expression = index
                .try_expression(expression)
                .context("expected a separately tracked call expression")?;
            let _ = infer_expression_types(&db, expression, TypeContext::default());
        }
        let mut types = Vec::new();
        for text in [
            "{}",
            "grouped.get(coord, [])",
            "values.append",
            "values",
            "grouped",
        ] {
            let expression = find_expression(text)?;
            let ty = expression
                .inferred_type(&model)
                .context("expected inferred type")?;
            types.push(ty.display(&db, &environment).to_string());
        }
        assert_eq!(unreachable_ranges(&db, program), []);
        Ok(types)
    }

    #[test]
    fn collection_types_do_not_depend_on_reachability_query_order() -> anyhow::Result<()> {
        for (source, key) in [
            (
                r#"
                def example(artifact):
                    grouped = {}
                    coord = artifact['coord']
                    values = grouped.get(coord, [])
                    values.append(artifact)
                    grouped[coord] = values
                    return grouped
                "#,
                "Unknown",
            ),
            (
                r#"
                def example(artifacts: list[dict[str, str]]):
                    grouped = {}
                    for artifact in artifacts:
                        coord = artifact['coord']
                        values = grouped.get(coord, [])
                        values.append(artifact)
                        grouped[coord] = values
                    return grouped
                "#,
                "str",
            ),
            (
                r#"
                def example():
                    artifacts = [{'coord': 'a'}]
                    grouped = {}
                    for artifact in artifacts:
                        coord = artifact['coord']
                        values = grouped.get(coord, [])
                        values.append(artifact)
                        grouped[coord] = values
                    return grouped
                "#,
                "str",
            ),
        ] {
            let expected = [
                format!("dict[{key}, list[Unknown]]"),
                "list[Unknown]".to_owned(),
                "bound method list[Unknown].append(object: Unknown, /) -> None".to_owned(),
                "list[Unknown]".to_owned(),
                format!("dict[{key}, list[Unknown]]"),
            ];
            let source = dedent(source);
            for first in [
                FirstQuery::Inference,
                FirstQuery::Reachability,
                FirstQuery::Callee,
                FirstQuery::Call,
            ] {
                let actual = collection_types_after_query(&source, first)?;
                assert_eq!(actual, expected, "{first:?}:\n{source}");
            }

            // Assigning the call's result avoids the separately tracked statement-call
            // query. Both forms must retain the same collection evidence.
            let assigned = source.replace("values.append(artifact)", "_ = values.append(artifact)");
            for first in [FirstQuery::Inference, FirstQuery::Reachability] {
                let actual = collection_types_after_query(&assigned, first)?;
                assert_eq!(actual, expected, "{first:?}:\n{assigned}");
            }
        }
        Ok(())
    }

    #[test]
    fn later_collection_contexts_preserve_query_order() -> anyhow::Result<()> {
        let template = dedent(
            r#"
            from collections.abc import Hashable

            type Keys[K] = K | str

            def add[K: Hashable, V](*dictionaries: dict[K, V], **kwargs: V) -> dict[RETURN_KEY, V]:
                def consume(values: dict[CONSUMER_KEY, V]) -> None: ...

                result = {}
                for source in dictionaries:
                    result.update(source.items())
                result.update(kwargs)
                consume(result)
                return result
            "#,
        );
        let sources: Vec<_> = [
            ("K | str", "str | K"),
            ("Keys[K]", "str | K"),
            ("str | K", "Keys[K]"),
            ("K | str", "str | K"),
        ]
        .into_iter()
        .map(|(consumer, returned)| {
            template
                .replace("CONSUMER_KEY", consumer)
                .replace("RETURN_KEY", returned)
        })
        .collect();
        for first in [
            FirstQuery::Inference,
            FirstQuery::Reachability,
            FirstQuery::Callee,
            FirstQuery::Call,
        ] {
            let mut db = TestDbBuilder::new()
                .with_python_version(PythonVersion::PY313)
                .with_file(TEST_PATH, "")
                .build()?;
            for source in &sources {
                db.write_file(TEST_PATH, source)?;
                let file = system_path_to_file(&db, TEST_PATH)?;
                let program = db.program_file(file);
                let module = parsed_module(&db, program.python_file(&db)).load(&db);
                let statement = module.suite().last().context("expected add function")?;
                let function = statement
                    .as_function_def_stmt()
                    .context("expected add function")?;
                let [
                    _consumer,
                    initializer,
                    _copies,
                    _keywords,
                    consumer_call,
                    _returned,
                ] = function.body.as_slice()
                else {
                    anyhow::bail!("expected the six dictionary-inference statements");
                };
                let statement = consumer_call
                    .as_expr_stmt()
                    .context("expected consume call")?;
                let call = statement
                    .value
                    .as_call_expr()
                    .context("expected consume call")?;
                let model = SemanticModel::new(&db, program);
                let queried = match first {
                    FirstQuery::Inference => None,
                    FirstQuery::Reachability => {
                        assert_eq!(unreachable_ranges(&db, program), []);
                        None
                    }
                    FirstQuery::Callee => Some(call.func.as_ref()),
                    FirstQuery::Call => Some(statement.value.as_ref()),
                };
                if let Some(expression) = queried {
                    let _ = expression
                        .inferred_type(&model)
                        .context("expected call or callee type")?;
                }
                let assignment = initializer
                    .as_assign_stmt()
                    .context("expected empty dictionary initializer")?;
                let ty = assignment
                    .value
                    .inferred_type(&model)
                    .context("expected dictionary type")?;
                let environment = model.program_environment();
                let display = ty.display(&db, &environment).to_string();
                assert!(
                    ty.is_fully_static(&db, &environment),
                    "{first:?}: {display}"
                );
                assert!(display.starts_with("dict["), "{first:?}: {display}");
                assert!(!display.contains(" | dict["), "{first:?}: {display}");
                assert!(display.contains("K@add"), "{first:?}: {display}");
                assert!(display.contains("V@add"), "{first:?}: {display}");
                let diagnostics = crate::check_file_unwrap(&db, program);
                assert!(diagnostics.is_empty(), "{first:?}: {diagnostics:?}");
                assert_eq!(unreachable_ranges(&db, program), []);
            }
        }
        Ok(())
    }

    #[test]
    fn generic_loop_types_do_not_depend_on_reachability_query_order() -> anyhow::Result<()> {
        for guard in ["not isinstance(result, Bundle)", "tag(result) != 'Bundle'"] {
            let source = dedent(
                r#"
                from typing import Protocol

                class Bundle[T]:
                    values: list[T]

                    def __init__(self, values: list[T]) -> None:
                        self.values = values

                class Transformer(Protocol):
                    def __call__[T](self, value: Bundle[T], /) -> Bundle[T]: ...

                def wrap[T](values: list[T]) -> Bundle[T]:
                    return Bundle(values)

                def tag(value: object) -> str:
                    return type(value).__name__

                def run[T](transform: Transformer, values: list[T]) -> Bundle[T]:
                    current = wrap(values)
                    for _ in [0]:
                        result = transform(current)
                        if GUARD:
                            raise AssertionError("expected a bundle")
                        current = wrap(result.values)
                    return current
                "#,
            )
            .replace("GUARD", guard);
            let invalid = source.replace("return Bundle(values)", "return Bundle([42])");
            for reachability_first in [false, true] {
                let mut db = TestDbBuilder::new()
                    .with_python_version(PythonVersion::PY313)
                    .with_file(TEST_PATH, "")
                    .build()?;
                for (source, invalid_return) in [
                    (source.as_str(), false),
                    (invalid.as_str(), true),
                    (source.as_str(), false),
                ] {
                    db.write_file(TEST_PATH, source)?;
                    let file = system_path_to_file(&db, TEST_PATH)?;
                    let program = db.program_file(file);
                    if reachability_first {
                        let _ = unreachable_ranges(&db, program);
                    }
                    let module = parsed_module(&db, program.python_file(&db)).load(&db);
                    let function = module.suite().last().context("expected run function")?;
                    let function = function
                        .as_function_def_stmt()
                        .context("expected function")?;
                    let statement = function.body.last().context("expected function body")?;
                    let returned = statement.as_return_stmt().context("expected return")?;
                    let value = returned.value.as_deref().context("expected return value")?;
                    let model = SemanticModel::new(&db, program);
                    let ty = value
                        .inferred_type(&model)
                        .context("expected inferred type")?;
                    assert_eq!(
                        ty.display(&db, &model.program_environment()).to_string(),
                        "Bundle[T@run]",
                        "{guard}, reachability_first={reachability_first}, invalid_return={invalid_return}",
                    );
                    let diagnostics = crate::check_file_unwrap(&db, program);
                    let ids: Vec<_> = diagnostics
                        .iter()
                        .map(|diagnostic| diagnostic.id().as_str())
                        .collect();
                    assert_eq!(
                        ids,
                        if invalid_return {
                            vec!["invalid-explicit-return"]
                        } else {
                            vec![]
                        },
                        "{guard}, reachability_first={reachability_first}: {diagnostics:?}",
                    );
                }
            }
        }
        Ok(())
    }

    fn returned_type_after_definition_query(
        source: &str,
        first: Option<usize>,
    ) -> anyhow::Result<String> {
        collection_write_results_after_query(source, first, false, None).map(|(ty, _)| ty)
    }

    fn collection_write_results_after_query(
        source: &str,
        first: Option<usize>,
        reachability_first: bool,
        expected_rhs: Option<&str>,
    ) -> anyhow::Result<(String, Vec<String>)> {
        let db = TestDbBuilder::new().with_file(TEST_PATH, source).build()?;
        let file = system_path_to_file(&db, TEST_PATH)?;
        let program = db.program_file(file);
        let module = parsed_module(&db, program.python_file(&db)).load(&db);
        let function = module
            .suite()
            .iter()
            .find_map(ast::Stmt::as_function_def_stmt)
            .context("expected function")?;
        if reachability_first {
            assert_eq!(unreachable_ranges(&db, program), []);
        }
        if let Some(first) = first {
            let assignment = function.body[first]
                .as_assign_stmt()
                .context("expected initializer")?;
            let target = assignment.targets[0]
                .as_name_expr()
                .context("expected local name")?;
            let definition = semantic_index(&db, program).expect_single_definition(&db, target);
            let _ = infer_definition_types(&db, definition);
        }
        let statement = function.body.last().context("expected function body")?;
        let returned = statement.as_return_stmt().context("expected return")?;
        let value = returned.value.as_deref().context("expected return value")?;
        let model = SemanticModel::new(&db, program);
        let ty = value
            .inferred_type(&model)
            .context("expected inferred type")?;
        let returned = ty.display(&db, &model.program_environment()).to_string();
        if let Some(expected) = expected_rhs {
            let assignment = function
                .body
                .iter()
                .rev()
                .find_map(ast::Stmt::as_assign_stmt)
                .context("expected fresh-value assignment")?;
            let actual = assignment
                .value
                .inferred_type(&model)
                .context("expected assigned value type")?;
            assert_eq!(
                actual
                    .display(&db, &model.program_environment())
                    .to_string(),
                expected,
                "{first:?}, reachability_first={reachability_first}:\n{source}",
            );
        }
        assert_eq!(unreachable_ranges(&db, program), []);
        let diagnostics = crate::check_file_unwrap(&db, program);
        let mut ids: Vec<_> = diagnostics
            .iter()
            .map(|diagnostic| diagnostic.id().as_str().to_owned())
            .collect();
        ids.sort();
        Ok((returned, ids))
    }

    #[test]
    fn checked_collection_writes_preserve_fresh_container_context() -> anyhow::Result<()> {
        let source = dedent(
            r#"
            def example(seed: list[int]):
                grouped = {}
                grouped['seed'] = seed
                grouped['fresh'] = []
                return grouped
            "#,
        );
        for first in [None, Some(0)] {
            for reachability_first in [false, true] {
                let (returned, ids) =
                    collection_write_results_after_query(&source, first, reachability_first, None)?;
                assert_eq!(
                    returned, "dict[str, list[int]]",
                    "{first:?}, reachability_first={reachability_first}"
                );
                assert!(
                    ids.is_empty(),
                    "{first:?}, reachability_first={reachability_first}: {ids:?}"
                );
            }
        }
        Ok(())
    }

    #[test]
    fn checked_collection_writes_preserve_declared_nested_context() -> anyhow::Result<()> {
        for (value_type, fresh) in [
            ("list[list[int]]", "[[]]"),
            ("dict[str, list[int]]", "{}"),
            ("dict[str, list[int]]", "{'values': []}"),
        ] {
            let source = format!(
                "def example(grouped: dict[str, {value_type}]):\n    local = grouped\n    local['fresh'] = {fresh}\n    return local\n",
            );
            for first in [None, Some(0)] {
                for reachability_first in [false, true] {
                    let (returned, ids) = collection_write_results_after_query(
                        &source,
                        first,
                        reachability_first,
                        Some(value_type),
                    )?;
                    assert_eq!(
                        returned,
                        format!("dict[str, {value_type}]"),
                        "{first:?}, reachability_first={reachability_first}:\n{source}"
                    );
                    assert!(
                        ids.is_empty(),
                        "{first:?}, reachability_first={reachability_first}: {ids:?}\n{source}"
                    );
                }
            }
        }
        Ok(())
    }

    #[test]
    fn checked_collection_writes_preserve_callable_context() -> anyhow::Result<()> {
        for (body, expected_ids) in [
            ("value + 1", vec![]),
            ("value + 'bad'", vec!["unsupported-operator"]),
        ] {
            let source = format!(
                "from collections.abc import Callable\n\ndef example(grouped: dict[str, Callable[[int], int]]) -> int:\n    local = grouped\n    local['increment'] = lambda value: {body}\n    return local['increment'](1)\n",
            );
            for first in [None, Some(0)] {
                for reachability_first in [false, true] {
                    let (returned, ids) = collection_write_results_after_query(
                        &source,
                        first,
                        reachability_first,
                        None,
                    )?;
                    if expected_ids.is_empty() {
                        assert_eq!(
                            returned, "int",
                            "{first:?}, reachability_first={reachability_first}:\n{source}"
                        );
                    }
                    assert_eq!(
                        ids, expected_ids,
                        "{first:?}, reachability_first={reachability_first}:\n{source}"
                    );
                }
            }
        }
        Ok(())
    }

    #[test]
    fn checked_collection_writes_keep_invalid_key_and_value_diagnostics() -> anyhow::Result<()> {
        let source = dedent(
            r#"
            def example(grouped: dict[str, list[int]], bad_key: int, bad_value: str):
                local = grouped
                local[bad_key] = []
                local['values'] = bad_value
                return local
            "#,
        );
        for first in [None, Some(0)] {
            for reachability_first in [false, true] {
                let (returned, ids) =
                    collection_write_results_after_query(&source, first, reachability_first, None)?;
                assert_eq!(
                    returned, "dict[str, list[int]]",
                    "{first:?}, reachability_first={reachability_first}"
                );
                assert_eq!(
                    ids,
                    ["invalid-assignment", "invalid-assignment"],
                    "{first:?}, reachability_first={reachability_first}"
                );
            }
        }
        Ok(())
    }

    #[test]
    fn collection_cycles_preserve_evidence_free_fallback() -> anyhow::Result<()> {
        for (statements, expected, definition) in [
            (
                "    grouped['key'] = grouped['key']",
                "dict[str, Unknown]",
                0,
            ),
            (
                "    value = grouped['key']\n    grouped['key'] = value",
                "dict[str, Unknown]",
                1,
            ),
            (
                "    value = grouped.get('key')\n    grouped['key'] = value",
                "dict[str, None | Unknown]",
                1,
            ),
        ] {
            let source =
                format!("def example():\n    grouped = {{}}\n{statements}\n    return grouped\n");
            for first in [None, Some(definition)] {
                let actual = returned_type_after_definition_query(&source, first)?;
                assert_eq!(actual, expected, "{first:?}:\n{source}");
            }
        }
        Ok(())
    }

    #[test]
    fn collection_write_errors_survive_reachability_query() -> anyhow::Result<()> {
        let source = dedent(
            r#"
            def example(artifact):
                grouped = {}
                coord = artifact['coord']
                values = grouped.get(coord, [])
                values.append(artifact)
                values.no_such_member()
                grouped[coord] = values
                return grouped
            "#,
        );
        let db = TestDbBuilder::new().with_file(TEST_PATH, &source).build()?;
        let file = system_path_to_file(&db, TEST_PATH)?;
        let program = db.program_file(file);
        assert_eq!(unreachable_ranges(&db, program), []);
        let diagnostics = crate::check_file_unwrap(&db, program);
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(diagnostics[0].id(), DiagnosticId::lint("missing-attribute"));
        Ok(())
    }

    #[test]
    fn collection_cycles_between_containers_have_no_independent_evidence() -> anyhow::Result<()> {
        for (writes, expected) in [
            (
                "    a['k'] = b['k']\n    b['k'] = a['k']",
                "tuple[dict[str, Unknown], dict[str, Unknown]]",
            ),
            (
                "    a['k'] = b['k']",
                "tuple[dict[str, Unknown], dict[Unknown, Unknown]]",
            ),
        ] {
            let source =
                format!("def example():\n    a = {{}}\n    b = {{}}\n{writes}\n    return a, b\n");
            for first in [None, Some(0), Some(1)] {
                let actual = returned_type_after_definition_query(&source, first)?;
                assert_eq!(actual, expected, "{first:?}:\n{source}");
            }
        }
        Ok(())
    }

    struct UnreachableTest {
        python_version: Option<PythonVersion>,
        python_platform: Option<PythonPlatform>,
    }

    impl UnreachableTest {
        fn new() -> Self {
            Self {
                python_version: None,
                python_platform: None,
            }
        }

        fn with_python_version(&mut self, version: PythonVersion) -> &mut Self {
            self.python_version = Some(version);
            self
        }

        fn with_python_platform(&mut self, platform: PythonPlatform) -> &mut Self {
            self.python_platform = Some(platform);
            self
        }

        fn render(&self, source: &str) -> anyhow::Result<String> {
            let mut db = TestDbBuilder::new();

            if let Some(version) = self.python_version {
                db = db.with_python_version(version);
            }

            if let Some(platform) = self.python_platform.clone() {
                db = db.with_python_platform(platform);
            }

            let source = dedent(source);
            let db = db.with_file(TEST_PATH, &source).build()?;
            Ok(render_unreachable_diagnostics(&db, TEST_PATH))
        }
    }

    fn render_unreachable_diagnostics(db: &TestDb, path: &str) -> String {
        let file = system_path_to_file(db, path).unwrap();
        let diagnostics = unreachable_ranges(
            db,
            ProgramFile::new(db, file, db.program_environment().program(db)),
        )
        .iter()
        .map(|range| {
            let mut diagnostic = Diagnostic::new(
                DiagnosticId::lint("unreachable-code"),
                Severity::Info,
                match range.kind {
                    UnreachableKind::Unconditional => "Code is always unreachable",
                    UnreachableKind::CurrentAnalysis => "Code is unreachable",
                },
            );
            diagnostic.annotate(Annotation::primary(
                FileRange::new(file, range.range).into(),
            ));
            diagnostic
        })
        .collect::<Vec<_>>();

        FullRenderer::new(db, &DisplayDiagnosticConfig::new("ty").context(0))
            .display(&diagnostics)
            .to_string()
            .replace('\\', "/")
    }

    #[test]
    fn reports_statement_after_return() -> anyhow::Result<()> {
        let source = r#"
            def f():
                return 1
                print("dead")
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:4:5
          |
        4 |     print("dead")
          |     ^^^^^^^^^^^^^
        "#);
        Ok(())
    }

    #[test]
    fn keeps_reachable_code_before_return_out_of_results() -> anyhow::Result<()> {
        let source = r#"
            def f():
                x = 1
                return x
                print("dead")
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:5:5
          |
        5 |     print("dead")
          |     ^^^^^^^^^^^^^
        "#);
        Ok(())
    }

    #[test]
    fn keeps_reachable_code_after_unreachable_statement_out_of_results() -> anyhow::Result<()> {
        let source = r#"
            def f(value: int):
                x = 1

                if value == x:
                    return x
                    print("dead")

                print("not dead")
                return value
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:7:9
          |
        7 |         print("dead")
          |         ^^^^^^^^^^^^^
        "#);
        Ok(())
    }

    #[test]
    fn merges_consecutive_unreachable_statements() -> anyhow::Result<()> {
        let source = r#"
            def f():
                return 1
                print("dead")
                print("still dead")
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:4:5
          |
        4 | /     print("dead")
        5 | |     print("still dead")
          | |_______________________^
        "#);
        Ok(())
    }

    #[test]
    fn reports_statement_after_raise() -> anyhow::Result<()> {
        let source = r#"
            def f():
                raise RuntimeError()
                print("dead")
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:4:5
          |
        4 |     print("dead")
          |     ^^^^^^^^^^^^^
        "#);
        Ok(())
    }

    #[test]
    fn reports_statement_after_raise_inside_try() -> anyhow::Result<()> {
        let source = r#"
            def f():
                try:
                    raise ValueError()
                    print("dead")
                except ValueError:
                    pass
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:5:9
          |
        5 |         print("dead")
          |         ^^^^^^^^^^^^^
        "#);
        Ok(())
    }

    #[test]
    fn reports_statement_after_assert_false() -> anyhow::Result<()> {
        let source = r#"
            def f():
                assert False
                print("dead")
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:4:5
          |
        4 |     print("dead")
          |     ^^^^^^^^^^^^^
        "#);
        Ok(())
    }

    #[test]
    fn reports_statement_after_break() -> anyhow::Result<()> {
        let source = r#"
            def f():
                while True:
                    break
                    print("dead")
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:5:9
          |
        5 |         print("dead")
          |         ^^^^^^^^^^^^^
        "#);
        Ok(())
    }

    #[test]
    fn reports_statement_after_continue() -> anyhow::Result<()> {
        let source = r#"
            def f():
                for _ in range(1):
                    continue
                    print("dead")
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:5:9
          |
        5 |         print("dead")
          |         ^^^^^^^^^^^^^
        "#);
        Ok(())
    }

    #[test]
    fn reports_statement_after_infinite_loop() -> anyhow::Result<()> {
        let source = r#"
            def f():
                while True:
                    pass
                print("dead")
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:5:5
          |
        5 |     print("dead")
          |     ^^^^^^^^^^^^^
        "#);
        Ok(())
    }

    #[test]
    fn reports_false_branch_statement() -> anyhow::Result<()> {
        let source = r#"
            if False:
                print("dead")
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:3:5
          |
        3 |     print("dead")
          |     ^^^^^^^^^^^^^
        "#);
        Ok(())
    }

    #[test]
    fn reports_impossible_typed_dict_key_membership() -> anyhow::Result<()> {
        let source = r#"
            from typing_extensions import TypedDict

            class Items(TypedDict, closed=True):
                present: int

            def f(items: Items) -> None:
                if "missing" in items:
                    print("missing")
                if "present" not in items:
                    print("present")
            "#;

        let diagnostics = UnreachableTest::new().render(source)?;
        assert_eq!(diagnostics.matches("Code is unreachable").count(), 2);
        assert!(diagnostics.contains("print(\"missing\")"));
        assert!(diagnostics.contains("print(\"present\")"));
        Ok(())
    }

    #[test]
    fn reports_statically_empty_loop_bodies() -> anyhow::Result<()> {
        let source = r#"
            while False:
                print("dead")

            for _ in ():
                print("also dead")
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:3:5
          |
        3 |     print("dead")
          |     ^^^^^^^^^^^^^

        info[unreachable-code]: Code is always unreachable
         --> src/main.py:6:5
          |
        6 |     print("also dead")
          |     ^^^^^^^^^^^^^^^^^^
        "#);
        Ok(())
    }

    #[test]
    fn reports_false_branch_from_statically_known_arithmetic() -> anyhow::Result<()> {
        let source = r#"
            if 2 + 3 > 10:
                print("dead")
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is unreachable
         --> src/main.py:3:5
          |
        3 |     print("dead")
          |     ^^^^^^^^^^^^^
        "#);
        Ok(())
    }

    #[test]
    fn reports_else_branch_after_true_condition() -> anyhow::Result<()> {
        let source = r#"
            if True:
                pass
            else:
                print("dead")
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:5:5
          |
        5 |     print("dead")
          |     ^^^^^^^^^^^^^
        "#);
        Ok(())
    }

    #[test]
    fn reports_statement_in_unreachable_elif_branch() -> anyhow::Result<()> {
        let source = r#"
            if True:
                pass
            elif False:
                print("dead")
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:4:6
          |
        4 |   elif False:
          |  ______^
        5 | |     print("dead")
          | |_________________^
        "#);
        Ok(())
    }

    #[test]
    fn reports_statement_after_chained_always_taken_terminating_branch() -> anyhow::Result<()> {
        let source = r#"
            def f():
                if False:
                    return
                elif True:
                    return
                else:
                    pass
                print("dead")
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:4:9
          |
        4 |         return
          |         ^^^^^^

        info[unreachable-code]: Code is always unreachable
         --> src/main.py:8:9
          |
        8 | /         pass
        9 | |     print("dead")
          | |_________________^
        "#);
        Ok(())
    }

    #[test]
    fn reports_statement_after_always_taken_terminating_branch() -> anyhow::Result<()> {
        let source = r#"
            def f():
                if True:
                    return
                print("dead")
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:5:5
          |
        5 |     print("dead")
          |     ^^^^^^^^^^^^^
        "#);
        Ok(())
    }

    #[test]
    fn reports_unreachable_ternary_branch() -> anyhow::Result<()> {
        let source = r#"
            x = "yes" if True else "no"
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:2:24
          |
        2 | x = "yes" if True else "no"
          |                        ^^^^
        "#);
        Ok(())
    }

    #[test]
    fn keeps_separate_unreachable_regions_separate() -> anyhow::Result<()> {
        let source = r#"
            if False:
                x = 1

            if False:
                y = 2
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:3:5
          |
        3 |     x = 1
          |     ^^^^^

        info[unreachable-code]: Code is always unreachable
         --> src/main.py:6:5
          |
        6 |     y = 2
          |     ^^^^^
        ");
        Ok(())
    }

    #[test]
    fn merges_unreachable_scope_range_into_enclosing_block() -> anyhow::Result<()> {
        let source = r#"
            if False:
                x = lambda: 1
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:3:5
          |
        3 |     x = lambda: 1
          |     ^^^^^^^^^^^^^
        ");
        Ok(())
    }

    #[test]
    fn reports_unreachable_function_definition() -> anyhow::Result<()> {
        let source = r#"
            if False:
                def f():
                    pass
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:3:5
          |
        3 | /     def f():
        4 | |         pass
          | |____________^
        ");
        Ok(())
    }

    #[test]
    fn reports_unreachable_class_definition() -> anyhow::Result<()> {
        let source = r#"
            if False:
                class Foo:
                    pass
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:3:5
          |
        3 | /     class Foo:
        4 | |         pass
          | |____________^
        ");
        Ok(())
    }

    #[test]
    fn merges_unreachable_comprehension_scope_into_enclosing_block() -> anyhow::Result<()> {
        let source = r#"
            if False:
                x = [i for i in range(10)]
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:3:5
          |
        3 |     x = [i for i in range(10)]
          |     ^^^^^^^^^^^^^^^^^^^^^^^^^^
        ");
        Ok(())
    }

    #[test]
    fn merges_unreachable_other_comprehension_scopes_into_enclosing_blocks() -> anyhow::Result<()> {
        let source = r#"
            if False:
                x = {k: v for k, v in {}.items()}

            if False:
                y = {i for i in range(10)}

            if False:
                z = (i for i in range(10))
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:3:5
          |
        3 |     x = {k: v for k, v in {}.items()}
          |     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

        info[unreachable-code]: Code is always unreachable
         --> src/main.py:6:5
          |
        6 |     y = {i for i in range(10)}
          |     ^^^^^^^^^^^^^^^^^^^^^^^^^^

        info[unreachable-code]: Code is always unreachable
         --> src/main.py:9:5
          |
        9 |     z = (i for i in range(10))
          |     ^^^^^^^^^^^^^^^^^^^^^^^^^^
        ");
        Ok(())
    }

    #[test]
    fn reports_unreachable_type_alias() -> anyhow::Result<()> {
        let source = r#"
            if False:
                type Alias[T] = list[T]
            "#;

        let mut test = UnreachableTest::new();
        test.with_python_version(PythonVersion::PY312);

        assert_snapshot!(test.render(source)?, @r"
        info[unreachable-code]: Code is always unreachable
         --> src/main.py:3:5
          |
        3 |     type Alias[T] = list[T]
          |     ^^^^^^^^^^^^^^^^^^^^^^^
        ");
        Ok(())
    }

    #[test]
    fn reports_version_guarded_branch_as_current_analysis_unreachable() -> anyhow::Result<()> {
        let source = r#"
            import sys

            if sys.version_info >= (3, 11):
                from typing import Self
            "#;

        let mut test = UnreachableTest::new();
        test.with_python_version(PythonVersion::PY310);

        assert_snapshot!(test.render(source)?, @r"
        info[unreachable-code]: Code is unreachable
         --> src/main.py:5:5
          |
        5 |     from typing import Self
          |     ^^^^^^^^^^^^^^^^^^^^^^^
        ");
        Ok(())
    }

    #[test]
    fn reports_platform_guarded_branch_as_current_analysis_unreachable() -> anyhow::Result<()> {
        let source = r#"
            import sys

            if sys.platform == "win32":
                import winreg
            "#;

        let mut test = UnreachableTest::new();
        test.with_python_platform(PythonPlatform::Identifier("linux".to_string()));

        assert_snapshot!(test.render(source)?, @r"
        info[unreachable-code]: Code is unreachable
         --> src/main.py:5:5
          |
        5 |     import winreg
          |     ^^^^^^^^^^^^^
        ");
        Ok(())
    }

    #[test]
    fn reports_noreturn_tail_as_current_analysis_unreachable() -> anyhow::Result<()> {
        let source = r#"
            from typing_extensions import NoReturn

            def fail() -> NoReturn:
                raise RuntimeError()

            def f():
                fail()
                print("dead")
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @r#"
        info[unreachable-code]: Code is unreachable
         --> src/main.py:9:5
          |
        9 |     print("dead")
          |     ^^^^^^^^^^^^^
        "#);
        Ok(())
    }

    #[test]
    fn does_not_report_conditional_noreturn_tail_as_unreachable() -> anyhow::Result<()> {
        let source = r#"
            from typing_extensions import NoReturn

            def fail() -> NoReturn:
                raise RuntimeError()

            def f(x: bool):
                if x:
                    fail()
                print("reachable")
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @"");
        Ok(())
    }

    // The merged span includes `if False:` (CurrentAnalysis) which dominates `x = lambda: 1`
    // (Unconditional), so the whole range is conservatively classified as CurrentAnalysis.
    // TODO: if we ever report sub-ranges separately, the inner range could be Unconditional.
    #[test]
    fn merges_overlapping_ranges_of_different_kinds() -> anyhow::Result<()> {
        let source = r#"
            import sys

            if sys.version_info >= (3, 11):
                if False:
                    x = lambda: 1
            "#;

        let mut test = UnreachableTest::new();
        test.with_python_version(PythonVersion::PY310);

        assert_snapshot!(test.render(source)?, @r"
        info[unreachable-code]: Code is unreachable
         --> src/main.py:5:5
          |
        5 | /     if False:
        6 | |         x = lambda: 1
          | |_____________________^
        ");
        Ok(())
    }

    #[test]
    fn does_not_report_type_checking_block_as_unreachable() -> anyhow::Result<()> {
        let source = r#"
            from typing import TYPE_CHECKING

            if TYPE_CHECKING:
                import expensive_module
            "#;

        assert_snapshot!(UnreachableTest::new().render(source)?, @"");
        Ok(())
    }
}
