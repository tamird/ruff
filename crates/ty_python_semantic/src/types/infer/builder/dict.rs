use itertools::Itertools;
use ruff_python_ast::{self as ast, HasNodeIndex};
use rustc_hash::FxHashMap;

use super::{ArgExpr, TypeInferenceBuilder};
use crate::types::dictionary::has_dict_type;
use crate::types::typed_dict::{
    extract_unpacked_typed_dict_keys_from_value_type, infer_unpacked_keyword_types,
};
use crate::types::{KnownClass, Type, TypeContext, UnionType};

impl<'db> TypeInferenceBuilder<'db, '_> {
    pub(super) fn infer_dict_call(
        &mut self,
        func: &ast::Expr,
        arguments: &ast::Arguments,
        collection_expr: Option<ast::ExprRef<'_>>,
        call_expression_tcx: TypeContext<'db>,
    ) -> Option<Type<'db>> {
        let db = self.db();
        let env = self.program_environment();
        let typed_dict_context = call_expression_tcx.expected_type().map(|annotation| {
            annotation
                .expand_top_level_aliases(db, env)
                .filter_union(db, env, Type::is_typed_dict)
        });
        // Fast-path dict(...) in TypedDict context: infer keyword values against fields,
        // then validate and return the TypedDict type. A TypedDict-shaped positional source
        // supplies fields that can be overwritten by keyword arguments.
        if let Some(typed_dict) = typed_dict_context.and_then(Type::as_typed_dict) {
            // Only speculate applicability checks. A positional source must expose a TypedDict
            // shape or observed copy contents without context; the target must not manufacture
            // its input fields.
            // For `**kwargs`, assignability handles inputs already valid for the target, including
            // gradual and bottom types. The additional
            // TypedDict-shape check keeps invalid-but-analyzable unpacks on this path so validation
            // can emit key-level diagnostics instead of falling back to a broad `dict[...]`
            // assignment error. Unsupported unpacks still fall back to ordinary `dict(...)`
            // inference.
            //
            // Named keyword values are inferred on the real builder so their diagnostics are either
            // committed with the fast path or left for ordinary `dict(...)` inference when we fall
            // back.
            let (supports_typed_dict_context, copy_positional) = {
                let mut copy_positional = false;
                let mut speculative_builder = self.speculate_without_diagnostics();
                let env = speculative_builder.program_environment();
                let supports_positional = match arguments.args.as_ref() {
                    [] => true,
                    [argument] => {
                        if argument.is_starred_expr() {
                            false
                        } else {
                            let source_ty = speculative_builder
                                .infer_expression(argument, TypeContext::default());
                            copy_positional = arguments.keywords.is_empty()
                                && (has_dict_type(db, env, source_ty)
                                    || crate::types::dictionary::contents::has_explicit_typed_dict_items(db, source_ty))
                                && source_ty.unpack_keys_and_items(db, env).is_some()
                                && speculative_builder
                                    .dictionary_items(argument, source_ty)
                                    .is_some();
                            copy_positional
                                || extract_unpacked_typed_dict_keys_from_value_type(
                                    db, env, source_ty,
                                )
                                .is_some()
                        }
                    }
                    _ => false,
                };
                let supported = supports_positional
                    && infer_unpacked_keyword_types(arguments, |expr, tcx| {
                        speculative_builder.infer_expression(expr, tcx)
                    })
                    .into_iter()
                    .flatten()
                    .all(|keyword_ty| {
                        keyword_ty.is_assignable_to(db, env, Type::TypedDict(typed_dict))
                            || extract_unpacked_typed_dict_keys_from_value_type(db, env, keyword_ty)
                                .is_some()
                    });
                (supported, copy_positional)
            };

            if supports_typed_dict_context {
                if copy_positional && let [source] = arguments.args.as_ref() {
                    let source_ty = self.get_or_infer_expression(source, TypeContext::default());
                    if let Some(result) = self.infer_typed_dict_copy(typed_dict, source, source_ty)
                    {
                        return Some(result);
                    }
                }

                self.prepare_typed_dict_constructor(
                    typed_dict,
                    arguments,
                    func.into(),
                    call_expression_tcx,
                );

                return Some(Type::TypedDict(typed_dict));
            }
        } else if let Some(Type::Union(union)) = typed_dict_context
            && arguments.args.is_empty()
            && let Some(ty) = self.infer_dict_call_in_typed_dict_union(
                func,
                arguments,
                union,
                call_expression_tcx,
            )
        {
            return Some(ty);
        }

        if !arguments.args.is_empty()
            || arguments
                .keywords
                .iter()
                .any(|keyword| keyword.arg.is_none())
        {
            return None;
        }

        // Lower `dict(a=..., b=...)` to synthetic `(Literal["a"], value)` pairs so we can
        // reuse dict-literal inference. We key the synthetic name off the value node because
        // `infer_collection_literal` operates on expressions rather than keywords.
        let items = arguments
            .keywords
            .iter()
            .map(|keyword| [Some(&keyword.value), Some(&keyword.value)])
            .collect_vec();
        let keyword_names = arguments
            .keywords
            .iter()
            .filter_map(|keyword| {
                Some((
                    keyword.value.node_index().load(),
                    keyword.arg.as_ref()?.id.clone(),
                ))
            })
            .collect::<FxHashMap<_, _>>();
        let mut infer_elt_ty = |builder: &mut Self, (i, elt, tcx): ArgExpr<'db, '_>| {
            if i == 0 {
                let key = keyword_names
                    .get(&elt.node_index().load())
                    .expect("keyword-only dict() fast-path requires named keywords");
                Type::string_literal(builder.db(), key)
            } else {
                builder.infer_expression(elt, tcx)
            }
        };

        self.infer_collection_literal(
            KnownClass::Dict,
            collection_expr,
            &items,
            &mut infer_elt_ty,
            call_expression_tcx,
        )
        .or_else(|| {
            // Empty calls still need constructor validation and have no inferred values to preserve.
            if arguments.is_empty() {
                return None;
            }

            // Without generic definitions, collection inference still checks all values. Return
            // `Unknown` in that case to avoid inferring them again. Specialization failures need
            // ordinary call checking to report argument errors.
            KnownClass::Dict
                .try_to_class_literal(db, self.program_environment())
                .and_then(|class| class.generic_context(db))
                .is_none()
                .then(Type::unknown)
        })
    }

    fn infer_dict_call_in_typed_dict_union(
        &mut self,
        func: &ast::Expr,
        arguments: &ast::Arguments,
        union: UnionType<'db>,
        tcx: TypeContext<'db>,
    ) -> Option<Type<'db>> {
        let db = self.db();
        let env = self.program_environment();
        let teardown_expression_cache = self.setup_expression_cache();
        let mut first_match = None;
        let mut additional_matches = Vec::new();

        for typed_dict in union
            .elements(db)
            .iter()
            .filter_map(|ty| ty.as_typed_dict())
        {
            let mut candidate = self.speculate();
            if candidate.complete_typed_dict_constructor(typed_dict, arguments, func.into(), tcx) {
                if first_match.is_none() {
                    first_match = Some((Type::TypedDict(typed_dict), candidate));
                } else {
                    additional_matches.push(Type::TypedDict(typed_dict));
                }
            }
        }

        let result = first_match.map(|(first_type, candidate)| {
            if additional_matches.is_empty() {
                self.extend(candidate);
                first_type
            } else {
                // Multiple schemas accept the call. Infer the arguments once without selecting
                // one schema's field contexts for all of them.
                for keyword in &arguments.keywords {
                    self.infer_expression(&keyword.value, TypeContext::default());
                }
                UnionType::from_elements(
                    db,
                    env,
                    std::iter::once(first_type).chain(additional_matches),
                )
            }
        });
        if teardown_expression_cache {
            self.teardown_expression_cache();
        }
        result
    }
}
