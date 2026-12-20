# 9. Expressions: fixture index

One row per normative rule `R-09-*` of the specification, in document order. The chapter is [`docs/spec/09_expressions.md`](../../../../docs/spec/09_expressions.md); rules of this chapter that live in a library reference page link to that page.

- **Category** is the rule's kind as tagged in the specification: `normal` (a program must be accepted and behave as stated), `robust` (a program must be rejected with the named diagnostic), `runtime` (a program must panic as stated), and `boundary` or `structural` where the rule says so.
- **Diagnostic** is the code or panic group the rule names, if any. Codes are listed in [`diagnostic_codes.md`](../../../diagnostic_codes.md).
- **Fixtures** are the files in the rule's directory. By convention `pos.brava` must be accepted and `neg.brava` must be rejected; each file's `#@` header states exactly what is expected of it. A trailing `/` marks a directory of packages or data the fixtures use.
- **Rule** is the first sentence of the rule's text; the specification is authoritative.

61 rules; 56 have a fixture directory here.

| Rule | Category | Diagnostic | Fixtures | Rule text |
|---|---|---|---|---|
| [R-09-PREC-1](R-09-PREC-1/README.md) | normal | — | `pos.brava`, `pos_unary_minus_power.brava` | Operator precedence has ten tiers, tightest first. |
| [R-09-PREC-2](R-09-PREC-2/README.md) | normal | — | `pos.brava` | Parentheses override precedence as usual. |
| [R-09-PREC-3](R-09-PREC-3/README.md) | normal | — | `pos.brava` | Integer division and modulo are **functions**, not operators — `Math.quotient(a, b)` and `Math.remainder(a, b)` (§17.4). |
| [R-09-PREC-4](R-09-PREC-4/README.md) | robust | `E_TYPE` | `pos.brava`, `pos_run.brava` | `if` and `case` are **statements only**. They have no expression form. |
| [R-09-SHORT-1](R-09-SHORT-1/README.md) | normal | — | `pos.brava` | `and` and `or` use short-circuit evaluation, left to right. |
| [R-09-SHORT-2](R-09-SHORT-2/README.md) | normal | — | `pos.brava` | `xor` does NOT short-circuit — both operands always evaluate. |
| [R-09-SHORT-3](R-09-SHORT-3/README.md) | normal | — | `pos.brava` | The compiler implements `and` and `or` as conditional branches, never as bitwise operations. |
| [R-09-MIX-1](R-09-MIX-1/README.md) | robust | `E_TYPE` | `pos.brava`, `pos_run.brava` | `and`, `or`, and `xor` share a single precedence tier. |
| [R-09-MIX-2](R-09-MIX-2/README.md) | robust | `E_TYPE` | `pos.brava`, `pos_run.brava` | `not` is one tier tighter (unary prefix). |
| [R-09-IMPLIES-1](R-09-IMPLIES-1/README.md) | normal | — | `pos_run.brava` | `a implies b` is the Boolean operator *a implies b*. |
| [R-09-IMPLIES-2](R-09-IMPLIES-2/README.md) | robust | `E_TYPE` | `neg_chain.brava`, `neg_mix_or.brava`, `pos_parenthesised.brava` | `implies` mixes with `and`, `or` and `xor` only through parentheses (R-09-MIX-1), a leading `not` over a bare name needs parentheses as with the other operators (R-09-MIX-2), and `implies` does not chain. |
| [R-09-IMPLIES-3](R-09-IMPLIES-3/README.md) | robust | `E_TYPE` | `neg_nonboolean.brava`, `neg_type_param.brava` | Both operands of `implies` are Boolean. The same holds for the operands of `not`, `and`, `or` and `xor` (R-01-OP_BOOL-4). |
| [R-09-IMPLIES-4](R-09-IMPLIES-4/README.md) | normal | — | `neg_contract_wrong.brava`, `pos_contract.brava` | `implies` is an ordinary Boolean expression wherever a Boolean expression is allowed, contracts (`require`, `ensure`, `invariant`) included. |
| [R-09-QUANT-1](R-09-QUANT-1/README.md) | normal | — | `neg_body_not_boolean.brava`, `neg_body_type_param.brava`, `neg_chain_binder_not_boolean.brava`, `pos_run.brava` | `all x in xs: p` and `some x in xs: p` are Boolean expressions over a finite collection `xs` (a `List`, `Set`, `String`, range or any other `Iterable`). |
| [R-09-QUANT-2](R-09-QUANT-2/README.md) | robust | `E_TYPE` | `neg_operand.brava`, `pos_parenthesised.brava` | The body of a quantifier extends as far right as the expression goes (a `)` or `,` or the end of the expression ends it). |
| [R-09-QUANT-3](R-09-QUANT-3/README.md) | normal | — | `pos_contextual_names.brava` | `all` and `some` are contextual keywords (R-01-CONTEXTUAL-1). |
| [R-09-QUANT-4](R-09-QUANT-4/README.md) | normal | — | `neg_body_can_raise.brava`, `neg_different_quantifier.brava`, `neg_require_undischarged.brava`, `pos_atom.brava` | A quantifier is allowed wherever a Boolean expression is, contracts included. |
| [R-09-QUANT-5](R-09-QUANT-5/README.md) | robust | `E_QUANTIFIER_NESTED` | `neg_nested.brava` | The body of a quantifier holds no other quantifier. |
| [R-09-RANGE-1](R-09-RANGE-1/README.md) | normal | — | `neg_arithmetic.brava`, `neg_bind_unproven.brava`, `neg_chain_integral_range.brava`, `neg_elem_mismatch.brava`, `neg_list_named_range.brava`, `neg_list_static_bound.brava`, `neg_ordering.brava`, `neg_range_as_element.brava`, `neg_set_element.brava`, `neg_static_bound.brava`, `neg_variant_payload_integer.brava`, `pos.brava`, `run_bind_list_expression_range.brava`, `run_bind_list_expression_range_overflow.brava`, `run_bind_proven.brava`, `run_collect_var_overflow.brava`, `run_group_equality_optional_range.brava`, `run_list_bound_overflow.brava`, `run_list_of_range_results.brava`, `run_literal_range_binding.brava`, `run_mixed_signed_range_equality.brava`, `run_range_type.brava`, `run_value_positions.brava` | A range is a value with a type. Ranges can be stored, passed, returned, and tested for membership. |
| [R-09-RANGE-9](R-09-RANGE-9/README.md) | robust | `E_UNPROVEN` | `neg_empty_endpoint.brava`, `neg_parameter_endpoint.brava`, `pos_proven_nonempty.brava` | **Endpoints need a non-empty range.** `'first` and `'last` of a `Range(T)` value require the range to be proven non-empty (`E_UNPROVEN` otherwise). |
| [R-09-RANGE-2](R-09-RANGE-2/README.md) | normal | — | `neg_range_subscript.brava`, `pos.brava`, `run_bound_types.brava`, `run_collect_extremes.brava`, `run_collect_positions.brava`, `run_collect_too_long.brava`, `run_count_overflow.brava`, `run_count_with_query.brava`, `run_full_signed_domain.brava`, `run_glyph_range_collect.brava`, `run_glyph_range_collect_set.brava`, `run_glyph_range_iteration.brava`, `run_glyph_range_member_count.brava`, `run_value_consumers.brava`, `run_value_extremes.brava`, `run_value_forms.brava`, `run_word_range_snapshot.brava`, `run_word_range_steps.brava` | `Range` is a built-in parameterised type with compiler-supported literal syntax. |
| [R-09-RANGE-3](R-09-RANGE-3/README.md) | normal | — | `pos.brava` | `a..b` is inclusive at both ends. |
| [R-09-RANGE-4](R-09-RANGE-4/README.md) | robust | `E_TYPE` | `pos.brava`, `pos_run.brava` | The element type must be discrete (integer ranges and enumerations, glyph enumerations and `CodePoint` included). |
| [R-09-RANGE-5](R-09-RANGE-5/README.md) | normal | — | `pos.brava` | Ranges are always ascending, and are not offered on points of a modular scale or on a cyclic enumeration (R-02-MOD-5, R-02-CYCLIC-1). |
| [R-09-RANGE-6](R-09-RANGE-6/README.md) | normal | — | `pos.brava` | `'range` on a type returns a Range value. |
| [R-09-RANGE-8](R-09-RANGE-8/README.md) | normal | — | `run_list_expression_range.brava` | `'range` on a `List` binding (a `String` included) returns the Range value of its positions. |
| [R-09-RANGE-7](R-09-RANGE-7/README.md) | normal | — | `pos.brava` | Range values are intrinsically ordered `lo ≤ hi`. |
| [R-09-IDX-1](R-09-IDX-1/README.md) | robust | `E_INDEX` | `neg_list.brava`, `neg_map_list_of_keys.brava`, `neg_range.brava`, `neg_string_range.brava`, `pos.brava` | **`[]` means exactly one element, eagerly, everywhere.** `[]` takes one index (a `List` position, strings included) or one key (a `Map` key) and returns one element. |
| [R-09-IDX-12](R-09-IDX-12/README.md) | normal | — | `neg_list_two_positions.brava`, `neg_map_range.brava`, `pos_class_key_and_empty.brava`, `pos_empty_list_range.brava`, `pos_group_set_key.brava`, `pos_map.brava`, `pos_set.brava` | **`slice` is eager.** A contiguous run is taken by the named function `slice`, which returns a value of the same kind as its source. |
| [R-09-IDX-13](R-09-IDX-13/README.md) | normal | — | `pos_at_query_method_chain.brava`, `pos_map_at_string_values.brava`, `run_at_iterable_index.brava`, `run_at_iterable_string_list.brava`, `run_cursor_index_failure.brava`, `run_cursor_positions.brava`, `run_direct_cursor_argument_failure.brava`, `run_direct_cursor_argument_snapshot.brava`, `run_direct_cursor_index_failure.brava`, `run_direct_cursor_named_arguments.brava` | **`at` is a query.** An arbitrary selection — positions of a `List`, keys of a `Map` — is the lazy query operation `at` (§9.6), whose argument is any `Iterable` of positions or keys. |
| [R-09-IDX-7](R-09-IDX-7/README.md) | normal | — | `pos.brava` | The result of `at` is ordered by the index iterable, not by the collection's own order. |
| [R-09-IDX-9](R-09-IDX-9/README.md) | robust | `E_UNPROVEN` | `pos.brava`, `run_map_at_content_keys.brava`, `run_where_prefilter.brava` | **Out-of-range.** Each element access of an `at` pipeline requires the position or key produced by the index iterable to be in the collection, as single-element `[]` does. |
| [R-09-QUERY-1](R-09-QUERY-1/README.md) | normal | — | `iterable_and_yield_receivers.brava`, `neg_chain_without_query.brava`, `pos.brava`, `range_source.brava`, `scalar_where_bare_element.brava` | Query operations are functions on any Iterable type, chained using dot notation. |
| [R-09-QUERY-2](R-09-QUERY-2/README.md) | normal | — | `field_before_function.brava`, `group_element_predicate.brava`, `neg_implicit_predicate_require.brava`, `neg_unknown_bare_name.brava`, `order_by_real.brava`, `pos.brava`, `receiver_member_rejected.brava`, `string_where_predicate.brava` | In a query chain, field names are resolved from the element type first, then from the enclosing scope. |
| [R-09-QUERY-10](R-09-QUERY-10/README.md) | robust | `E_QUERY_FUNC_PROJECTION` | `neg.brava` | A projection or predicate is an element-bound expression — a field of the element, or an alias bound by `.from` — never a function value. |
| [R-09-QUERY-3](R-09-QUERY-3/README.md) | robust | `E_QUERY_FROM_BINDER` | `from_not_first.brava`, `map_two_binder.brava`, `neg_map_single_binder.brava`, `neg_nested_binder_shadow.brava`, `pos.brava`, `pos_run_nested.brava`, `run_query_prefix.brava` | A query chain may name its element with the `.from(name)` combinator, which binds the element name for the remainder of the chain. |
| [R-09-QUERY-4](R-09-QUERY-4/README.md) | normal | — | `neg_it_unknown_field_list.brava`, `neg_it_unknown_field_map.brava`, `pos.brava`, `run_it_fields.brava` | Inside the chain, `name.field` (via `.from(name)`) and bare `field` are equivalent. |
| [R-09-QUERY-9](R-09-QUERY-9/README.md) | normal | — | `pos.brava` | The `.from` binder is optional: the bare-field form (§9.6.2) resolves the same element without it. |
| [R-09-QUERY-5](R-09-QUERY-5/README.md) | normal | — | `pos.brava` | Query chains are lazily evaluated, left to right, one element at a time. |
| [R-09-QUERY-7](R-09-QUERY-7/README.md) | normal | — | `pos.brava`, `run_map_pipeline.brava` | To amortise repeated traversal of a pipeline, materialise it by annotating the binding with a concrete `List` — the target type directs the collect (§9.6). |
| [R-09-IDX-8](R-09-IDX-8/README.md) | robust | `E_TYPE` | `pos.brava`, `pos_run.brava`, `run_collect_sources.brava` | **Type safety.** An `Iterable(T)` expression is assignment-compatible with a concrete-collection target (`List(T)`, `Set(T)`, …). |
| [R-09-IDX-11](R-09-IDX-11/README.md) | robust | `E_REDUNDANT_MATERIALISER` | `redundant_materialiser.brava` | **Materialisation is target-directed.** Because the target type directs the collect, an explicit terminal materialiser — `.to_list()`, `.to_set()`, `.to_sequence()`, `.to_collection()` — whose result is bound into a … |
| [R-09-QUERY-8](R-09-QUERY-8/README.md) | normal | — | `pos.brava` | **Parallel execution is invisible.** The runtime may execute a query chain in parallel only where the result is indistinguishable from the sequential meaning (R-09-QUERY-5), apart from resource exhaustion … |
| R-09-QUERY-14 | normal | — | — | **Purity gate.** A chain may run in parallel only if every operation in it — each element expression and every function it calls, including functions passed as arguments — is pure, as determined by the analysis that … |
| R-09-QUERY-15 | normal | — | — | **Speculation is discarded.** Work beyond a short-circuit point (`take`, `first`, `any`, `all`) has its results and its panics thrown away. |
| R-09-QUERY-16 | normal | — | — | **The first panic in order wins.** If several elements panic, the panic delivered is the one of the earliest element in sequential order. |
| R-09-QUERY-17 | normal | — | — | **Resources are not semantics.** `AllocationFailure` and `StackExhausted` may occur in a parallel run where a sequential one would not. |
| R-09-QUERY-11 | normal | — | — | **First-class pipelines.** A pipeline (a query chain or an `at` selection) that captures only immutable values and top-level functions is an ordinary value. |
| [R-09-QUERY-12](R-09-QUERY-12/README.md) | robust | `E_PIPELINE_ESCAPE` | `neg_bind.brava`, `neg_nested.brava`, `neg_return.brava`, `pos.brava` | **Second-class pipelines.** A pipeline that captures a `mutable` binding, or calls a nested function (§11.6), may appear only as the source of a `for`, as a call argument, or in an immediate materialisation (`ready. |
| [R-09-QUERY-13](R-09-QUERY-13/README.md) | robust | `E_PIPELINE_SOURCE_MODIFIED` | `neg_assign.brava`, `neg_lend.brava`, `pos.brava` | **No modification while running.** For the duration of the `for` loop or call that consumes a second-class pipeline, a `mutable` binding it captures may not be modified or lent. |
| [R-09-DIV-1](R-09-DIV-1/README.md) | normal | — | `pos.brava` | Integer quotient and remainder are functions in package `Math` (§17.4), not operators. |
| [R-09-DIV-2](R-09-DIV-2/README.md) | robust | `E_UNPROVEN` | `pos.brava`, `prop_divzero.brava` | Both `Math.quotient` and `Math.remainder` require a non-zero divisor (`require b <> 0`). |
| [R-09-DIV-3](R-09-DIV-3/README.md) | normal | — | `pos.brava`, `prop_euclidean.brava` | Both define the **Euclidean** semantics: `Math.remainder(a, b)` is always in `0..\|b\|-1`, and `Math.quotient(a, b)` is the unique integer satisfying `a = Math.quotient(a, b) * b + Math.remainder(a, b)` with that … |
| [R-09-DIV-4](R-09-DIV-4/README.md) | normal | — | `pos.brava` | The two functions are pure; the programmer may call both, with arbitrary unrelated code between, and both results are correct so long as the operands are SSA-equivalent at both call sites. |
| [R-09-DIV-5](R-09-DIV-5/README.md) | robust | `E_TYPE` | `neg_byte_division.brava`, `pos.brava`, `pos_run.brava` | Real division (`/`) is defined on approximate and exact-decimal types only. |
| [R-09-DIV-6](R-09-DIV-6/README.md) | normal | — | `pos.brava`, `prop_divzero.brava` | On two exact-decimal operands, `/` is committed to a destination precision with a named mode, `round(a / b, to = T, mode = m)` (R-02-DELTA-3). |
| [R-09-DIV-7](R-09-DIV-7/README.md) | robust | `E_UNPROVEN` | `pos.brava`, `pos_nan.brava`, `pos_overflow.brava` | On approximate operands, `/` performs the underlying IEEE 754 binary-float division subject to Brava's strict-FP rules (§2.4.2), and every failure IEEE would signal is a compile-time obligation. |
| [R-09-BITS-1](R-09-BITS-1/README.md) | normal | — | `neg_real_operand.brava`, `pos.brava` | Bit-level operations are functions in package `Bits` (§17.4), not operators. |
| [R-09-BITS-2](R-09-BITS-2/README.md) | normal | — | `pos.brava`, `signed_bitnot.brava`, `signed_shift_right.brava` | Applicable to `Byte` and bounded integer range types. |
| [R-09-BITS-3](R-09-BITS-3/README.md) | robust | `E_UNPROVEN` | `pos.brava`, `run_signed_shift_width.brava` | Shift amount must be a non-negative `Integral` strictly less than the bit width of the left operand, and a result bound to a range subtype must fit it. |
| [R-09-BITS-4](R-09-BITS-4/README.md) | normal | — | `pos.brava` | There are no compound bitwise-assign forms. |

## Further fixture directories

These directories are named for a rule id that is not, or is no longer, a rule comment in the specification (the rule was renumbered, merged or retired, or the directory groups extra cases). The rule each one tests is the `#@spec` line of its fixtures.

| Directory | Tests (`#@spec`) | Fixtures |
|---|---|---|
| [R-09-COV-RES-FROM-BINDER](R-09-COV-RES-FROM-BINDER/README.md) | R-09-QUERY-3 | `neg_call_recv_three_binders.brava`, `neg_list_two_binders.brava`, `neg_literal_binder.brava`, `neg_no_binder.brava`, `neg_shadow_binder.brava` |
| [R-09-FIX-ATTRCONST](R-09-FIX-ATTRCONST/README.md) | R-09-RANGE-2 | `pos.brava` |
| [R-09-IDX-10](R-09-IDX-10/README.md) | R-09-IDX-10 (the directory's own id is retired) | `pos.brava`, `pos_run.brava` |
| [R-09-IDX-5](R-09-IDX-5/README.md) | R-09-IDX-5 (the directory's own id is retired) | `pos.brava` |

## Generated type-matrix fixtures

These directories are generated (their fixtures say so in their header): one program skeleton is expanded across a set of scalar types (integer ranges, `Byte`, `delta`, `digits`, subranges and others) and positions (a constant, a field, a collection element, a constructor argument and others), so that a rule is checked for every type it covers and not only the one a hand-written fixture happens to use. Each generated program computes its own expected output. Their header says not to edit them by hand.

| Family | Tests (`#@spec`) | Directories |
|---|---|---|
| `R-09-ANDSHORT-MX-*` | R-09-SHORT-1 | 1 |
| `R-09-BITSREALNEG-MX-*` | R-09-BITS-1 | 1 |
| `R-09-BITXOR-MX-*` | R-09-BITS-1 | 6 |
| `R-09-DEMORGAN-MX-*` | R-09-BITS-1 | 4 |
| `R-09-DIVZERO-MX-*` | R-09-DIV-2 | 3 |
| `R-09-INTDIVNEG-MX-*` | R-09-DIV-5 | 3 |
| `R-09-RDIVZERO-MX-*` | R-09-DIV-7 | 1 |
| `R-09-SHIFT-MX-*` | R-09-BITS-2 | 6 |
| `R-09-SHIFTSGN-MX-*` | R-09-BITS-2 | 2 |
| `R-09-XORSTRICT-MX-*` | R-09-SHORT-2 | 1 |
