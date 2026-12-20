# 8. References: fixture index

One row per normative rule `R-08-*` of the specification, in document order. The chapter is [`docs/spec/08_references.md`](../../../../docs/spec/08_references.md); rules of this chapter that live in a library reference page link to that page.

- **Category** is the rule's kind as tagged in the specification: `normal` (a program must be accepted and behave as stated), `robust` (a program must be rejected with the named diagnostic), `runtime` (a program must panic as stated), and `boundary` or `structural` where the rule says so.
- **Diagnostic** is the code or panic group the rule names, if any. Codes are listed in [`diagnostic_codes.md`](../../../diagnostic_codes.md).
- **Fixtures** are the files in the rule's directory. By convention `pos.brava` must be accepted and `neg.brava` must be rejected; each file's `#@` header states exactly what is expected of it. A trailing `/` marks a directory of packages or data the fixtures use.
- **Rule** is the first sentence of the rule's text; the specification is authoritative.

25 rules; 24 have a fixture directory here.

| Rule | Category | Diagnostic | Fixtures | Rule text |
|---|---|---|---|---|
| [R-08-DEF-1](R-08-DEF-1/README.md) | robust | `E_USE_MEMORY_MISSING` | `neg_exists_without_use.brava`, `neg_ref_type_without_use.brava`, `pos.brava`, `run_collection_ops_on_narrowed_ref.brava` | References provide indirection and optionality. |
| [R-08-AT-1](R-08-AT-1/README.md) | normal | — | `pos.brava`, `run_optional_scalar_boolean.brava`, `run_optional_scalar_byte.brava`, `run_optional_scalar_code_point.brava`, `run_optional_scalar_delta.brava`, `run_optional_scalar_digits.brava`, `run_optional_scalar_enumeration.brava`, `run_optional_scalar_signed_range.brava`, `run_optional_scalar_unsigned_range.brava`, `run_optional_scalar_word_range.brava` | `@T` denotes an optional reference to a value of type `T`. |
| [R-08-NONE-1](R-08-NONE-1/README.md) | normal | — | `digits_optional_run.brava`, `pos.brava`, `pos_return_none_case_arm_run.brava`, `pos_return_none_else_branch_run.brava` | `NONE` is the empty reference literal. It represents the absence of a value for any `@T` type. |
| [R-08-NONE-2](R-08-NONE-2/README.md) | robust | `E_NONE_CONTEXT` | `neg_list.brava`, `neg_return_none_plain_result.brava`, `pos.brava`, `pos_run.brava` | `NONE` may appear only where the expected type is `@T`. |
| [R-08-NONE-3](R-08-NONE-3/README.md) | normal | — | `pos.brava`, `run_list_optional_scalar_equality.brava`, `run_list_optional_scalar_operations.brava`, `run_list_optional_scalar_streams.brava` | A `List(@Quantity)` may contain NONE elements, since each element is `@Quantity`. |
| [R-08-NONE-4](R-08-NONE-4/README.md) | normal | — | `neg_none_without_use.brava`, `pos.brava` | `NONE` is not a type. It is a literal value that inhabits any `@T` type. |
| [R-08-PROMOTE-1](R-08-PROMOTE-1/README.md) | normal | — | `pos.brava`, `pos_field_promotion_proof.brava`, `run_core_promotion.brava` | A plain `T` value may appear wherever `@T` is expected. |
| [R-08-PROMOTE-2](R-08-PROMOTE-2/README.md) | normal | — | `neg_ref_element_mismatch.brava`, `pos.brava`, `pos_ref_element_binds_run.brava` | Both directions — absent value (`NONE`) and present value (`T`) — are implicit. |
| [R-08-CHECK-1](R-08-CHECK-1/README.md) | normal | — | `narrowed_bool_rhs.brava`, `pos.brava` | The `?` operator tests whether a reference has a value. |
| [R-08-CHECK-2](R-08-CHECK-2/README.md) | robust | `E_REF_UNCHECKED` | `neg_assign.brava`, `neg_bind_plain.brava`, `neg_call_arg.brava`, `neg_compare.brava`, `neg_concat.brava`, `neg_ctor_field.brava`, `neg_field_read_outside_guard.brava`, `neg_field_read_unguarded.brava`, `neg_nested_field_unguarded.brava`, `neg_read_after_guard_scope.brava`, `neg_return.brava`, `pos.brava`, `pos_run.brava`, `pos_run_guarded_bind.brava`, `pos_run_narrowed_read_aggregates.brava`, `pos_run_narrowed_read_scalars.brava` | The compiler rejects any access to an `@` value not guarded by a `?` check. |
| [R-08-CHECK-3](R-08-CHECK-3/README.md) | normal | — | `pos.brava`, `pos_generic_group_field_run.brava`, `run_narrowed_field_bind.brava` | After a successful `?` guard, the reference is **narrowed** from `@T` to `T` within the guarded scope. |
| [R-08-CHECK-4](R-08-CHECK-4/README.md) | normal | — | `pos.brava` | The narrowing applies in `if` branches guarded by `?`, and in code following an early exit guarded by `not ... |
| [R-08-CHECK-7](R-08-CHECK-7/README.md) | robust | `E_REF_UNCHECKED` | `neg_assign_none_in_guard.brava`, `pos_run_assign_present_keeps.brava` | **Narrowing ends at a rebinding.** A presence fact lasts only while the value it was established for is the binding's value. |
| [R-08-CHECK-6](R-08-CHECK-6/README.md) | normal | — | `pos_path_guards_run.brava` | **Narrowing across `and`.** In a condition `a and b`, a reference guarded by `x?` in `a` is narrowed in `b` as well as in the guarded scope, so a chain through optional references is a guard joined with `and`. |
| [R-08-CHECK-5](R-08-CHECK-5/README.md) | robust | `E_REF_UNCHECKED` | `pos.brava`, `pos_run.brava` | `?` is the only way to test for NONE — comparison operators (`==`, `<>`) are not permitted on references for this purpose. |
| [R-08-ONE-1](R-08-ONE-1/README.md) | normal | — | `neg_safe_navigation.brava`, `neg_value_or.brava`, `neg_value_or_plain.brava`, `neg_value_or_qualified.brava`, `pos_guard_default.brava` | The `?` guard with its narrowing (R-08-CHECK-3/-4/-6) is the only mechanism for absent values. |
| [R-08-IMMUT-1](R-08-IMMUT-1/README.md) | normal | — | `pos.brava` | References are immutable. They refer to values. |
| R-08-IMMUT-2 | structural | — | — | Whether the compiler shares or copies is an optimisation decision. |
| [R-08-CYCLE-1](R-08-CYCLE-1/README.md) | normal | — | `pos.brava` | Because references are immutable, a cyclic structure (A points to B, B points to A) cannot be constructed with `@` references. |
| [R-08-CYCLE-2](R-08-CYCLE-2/README.md) | normal | — | `pos.brava` | For graphs, doubly-linked lists, and any structure with bidirectional or cyclic relationships, use integer IDs and a `Map` as a lookup table instead of `@` references. |
| [R-08-RESULT-1](R-08-RESULT-1/README.md) | normal | — | `pos.brava` | `@T` and `Result(T, E)` both express "a value that might not exist," but they serve different purposes. |
| [R-08-RESULT-2](R-08-RESULT-2/README.md) | normal | — | `pos.brava` | Prefer `Result(T, E)` for generic functions that search or compute. |
| [R-08-MAP_OPT-1](R-08-MAP_OPT-1/README.md) | normal | — | `pos.brava`, `run_flat_scalar.brava`, `run_optional_delta_literals.brava` | When the value type of a Map is itself optional — `Map(String, @Node)` — the return type of `get` would logically be `@@Node`. |
| [R-08-MAP_OPT-2](R-08-MAP_OPT-2/README.md) | normal | — | `pos.brava` | Use `contains` to distinguish the two cases. |
| [R-08-MAP_OPT-3](R-08-MAP_OPT-3/README.md) | robust | — | `neg_optional_alias.brava`, `neg_written_nested.brava` | The same holds for every `@T` whose `T` is itself optional. |

## Further fixture directories

These directories are named for a rule id that is not, or is no longer, a rule comment in the specification (the rule was renumbered, merged or retired, or the directory groups extra cases). The rule each one tests is the `#@spec` line of its fixtures.

| Directory | Tests (`#@spec`) | Fixtures |
|---|---|---|
| [R-08-FIX-RECREF](R-08-FIX-RECREF/README.md) | R-08-CHECK-2 | `pos.brava` |
| [R-08-FIX-TOSTROPT](R-08-FIX-TOSTROPT/README.md) | R-08-CHECK-3, R-03-FSTR-2 | `pos.brava` |

## Generated type-matrix fixtures

These directories are generated (their fixtures say so in their header): one program skeleton is expanded across a set of scalar types (integer ranges, `Byte`, `delta`, `digits`, subranges and others) and positions (a constant, a field, a collection element, a constructor argument and others), so that a rule is checked for every type it covers and not only the one a hand-written fixture happens to use. Each generated program computes its own expected output. Their header says not to edit them by hand.

| Family | Tests (`#@spec`) | Directories |
|---|---|---|
| `R-08-REFOPS-MX-*` | R-08-CHECK-1 | 14 |
