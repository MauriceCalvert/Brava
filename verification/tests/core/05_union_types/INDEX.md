# 5. Union types: fixture index

One row per normative rule `R-05-*` of the specification, in document order. The chapter is [`docs/spec/05_union_types.md`](../../../../docs/spec/05_union_types.md); rules of this chapter that live in a library reference page link to that page.

- **Category** is the rule's kind as tagged in the specification: `normal` (a program must be accepted and behave as stated), `robust` (a program must be rejected with the named diagnostic), `runtime` (a program must panic as stated), and `boundary` or `structural` where the rule says so.
- **Diagnostic** is the code or panic group the rule names, if any. Codes are listed in [`diagnostic_codes.md`](../../../diagnostic_codes.md).
- **Fixtures** are the files in the rule's directory. By convention `pos.brava` must be accepted and `neg.brava` must be rejected; each file's `#@` header states exactly what is expected of it. A trailing `/` marks a directory of packages or data the fixtures use.
- **Rule** is the first sentence of the rule's text; the specification is authoritative.

29 rules; 29 have a fixture directory here.

| Rule | Category | Diagnostic | Fixtures | Rule text |
|---|---|---|---|---|
| [R-05-DEF-1](R-05-DEF-1/README.md) | normal | — | `pos.brava` | A union type defines a type whose values are one of a set of alternatives. |
| [R-05-DEF-2](R-05-DEF-2/README.md) | structural | — | `pos.brava`, `run_recursive_variant_union.brava` | A value of a union type is exactly one of the listed types at any point. |
| [R-05-SYNTAX-1](R-05-SYNTAX-1/README.md) | robust | `E_UNRESOLVED_IDENTIFIER` | `neg_member_not_a_type.brava`, `neg_unresolved_member.brava`, `pos.brava`, `pos_existing_types_run.brava` | **Union of existing types.** `type X is A \| B \| ...` combines types already declared. |
| [R-05-SYNTAX-2](R-05-SYNTAX-2/README.md) | robust | `E_TYPE_ALIAS` | `neg_alias_builtin.brava`, `neg_alias_in_gateway.brava`, `neg_alias_range.brava`, `pos.brava` | **One name declares nothing.** `type X is A`, naming one existing type (bare or qualified), is rejected with `E_TYPE_ALIAS`. |
| [R-05-DISJOINT-1](R-05-DISJOINT-1/README.md) | robust | `E_UNION_OVERLAP` | `neg_integral.brava`, `neg_subtype_chain.brava`, `pos_siblings_run.brava` | **Members are disjoint.** No member of a union may be an ancestor or descendant of another member in a subtype chain (§2.3.1). |
| [R-05-INJECT-1](R-05-INJECT-1/README.md) | robust | `E_UNION_INJECTION` | `neg_argument.brava`, `neg_literal_two_members.brava`, `neg_no_member.brava`, `pos_optional_return.brava`, `pos_run.brava` | **Unique injection.** A value enters a union through the single member its type is assignable to. |
| [R-05-INLINE-1](R-05-INLINE-1/README.md) | normal | — | `neg_block_form.brava`, `pos.brava`, `pos_multiline_run.brava` | **Variant list.** `type X is (V1, V2(field. |
| [R-05-INLINE-2](R-05-INLINE-2/README.md) | normal | — | `pos.brava` | Variant names are scoped to the union type. |
| [R-05-INLINE-3](R-05-INLINE-3/README.md) | normal | — | `pos.brava` | Variants with no data need no parentheses. |
| [R-05-INLINE-5](R-05-INLINE-5/README.md) | normal | — | `run_copy_variant.brava` | **Copy with changes.** A data-carrying variant is constructed like a group — named members only (R-04-NAMED-1) — and copied with the group form (R-04-TEMPLATE-1). |
| [R-05-INLINE-6](R-05-INLINE-6/README.md) | robust | `E_TYPE` | `neg_existing_type_in_list.brava`, `neg_variant_in_pipe_union.brava`, `pos_run.brava` | **No mixing.** A declaration is one form or the other. |
| [R-05-INLINE-7](R-05-INLINE-7/README.md) | normal | — | `run_variant_names.brava` | **Shared by all unions.** Every union, discrete or not, has scoped variants following the bare-name rule (R-05-BARE-1), an exhaustive `case` with no `when others` (R-05-DISPATCH-*), one tag per value (R-05-DEF-2) and … |
| [R-05-BARE-1](R-05-BARE-1/README.md) | normal | — | `pos.brava` | **Names by lookup.** A bare variant name is legal only where it names exactly one type. |
| [R-05-BARE-2](R-05-BARE-2/README.md) | robust | `E_NAME_AMBIGUOUS` | `neg_codepoint_enum_literal.brava`, `neg_codepoint_member.brava`, `neg_core_ok.brava`, `pos.brava`, `pos_codepoint_member_run.brava`, `pos_core_ok_case_run.brava`, `pos_run.brava` | The qualified form (`Command.Move`) is always legal. |
| [R-05-USAGE-1](R-05-USAGE-1/README.md) | normal | — | `pos.brava` | The compiler verifies that every operation used directly on a union value is supported by the union. |
| [R-05-NARROW-1](R-05-NARROW-1/README.md) | robust | `E_UNION_OP_INCOMPLETE` | `eq_enum_run.brava`, `eq_nested_union_run.brava`, `eq_payload_kinds_run.brava`, `eq_run.brava`, `eq_variant_list_run.brava`, `neg_arithmetic.brava`, `neg_group_not_equatable.brava`, `neg_ordering.brava`, `pos.brava`, `pos_run.brava`, `variant_field_list_eq.brava` | The only operator valid directly on a union value is equality (`==` / `<>`). |
| [R-05-NARROW-2](R-05-NARROW-2/README.md) | normal | — | `neg_result_field_after_case.brava`, `pos.brava`, `pos_group_payload.brava`, `pos_variant_field.brava`, `run_variant_subject_passthrough.brava` | Inside a `when` branch, the value is narrowed to the specific type, and all of that type's operations become available. |
| [R-05-NARROW-3](R-05-NARROW-3/README.md) | robust | `E_UNION_OP_INCOMPLETE` | `neg_field_after_replacement.brava`, `neg_field_unnarrowed.brava`, `pos_run_same_variant_assign.brava` | **Narrowing belongs to the tested value.** A `when` branch narrows the value the tag test saw, and only while that value is the binding's value. |
| [R-05-DISPATCH-1](R-05-DISPATCH-1/README.md) | normal | — | `enum_member.brava`, `pos.brava` | The `case` statement dispatches on type. |
| [R-05-DISPATCH-2](R-05-DISPATCH-2/README.md) | robust | `E_CASE_NONEXHAUSTIVE` | `pos.brava`, `pos_run.brava` | Exhaustive coverage is enforced — adding a type to the union without updating every case statement that dispatches on it is a compile error. |
| [R-05-DISPATCH-3](R-05-DISPATCH-3/README.md) | normal | — | `pos.brava` | Variant names in `when` clauses are bare — the scrutinee's type fixes the union, so a bare name resolves there even when another visible type shares it (R-05-BARE-1). |
| [R-05-DISPATCH-4](R-05-DISPATCH-4/README.md) | robust | `E_CASE_OTHERS_FORBIDDEN` | `pos.brava`, `pos_run.brava` | `when others` is not permitted in `case`/`when` dispatch on union types. |
| [R-05-PIPE_OR-1](R-05-PIPE_OR-1/README.md) | normal | — | `pos.brava` | `\|` appears in type definitions and `when` clauses — it operates on types or discrete values. |
| [R-05-COMPOSE-1](R-05-COMPOSE-1/README.md) | normal | — | `pos.brava` | A union type may include another union type as a member. |
| [R-05-COMPOSE-2](R-05-COMPOSE-2/README.md) | normal | — | `pos.brava` | `Drawable` has three members: `Shape`, `Text`, `Image` — not four. |
| [R-05-COMPOSE-3](R-05-COMPOSE-3/README.md) | robust | `E_UNION_INJECTION` | `neg_two_paths.brava`, `pos_nested_argument.brava`, `pos_nested_run.brava`, `pos_variant_values_run.brava` | **Nested injection.** A value may enter an outer union through an inner union when that path is unique. |
| [R-05-CONTRACT-3](R-05-CONTRACT-3/README.md) | normal | — | `run_union_nested_collection_payloads.brava` | **Derived equality.** A union whose members are all `Equatable` is itself `Equatable`, generated as for groups (R-04-CONTRACT-5). |
| [R-05-CONTRACT-1](R-05-CONTRACT-1/README.md) | normal | — | `pos.brava` | Apart from `Equatable` (R-05-CONTRACT-3), a union type does not automatically satisfy a contract, even if every variant satisfies it. |
| [R-05-CONTRACT-2](R-05-CONTRACT-2/README.md) | robust | `E_CONTRACT_MISSING` | `neg_map_union_member_not_equatable.brava`, `neg_set_union_equatable_without_less.brava`, `pos.brava`, `pos_run.brava`, `run_set_map_union_explicit_less.brava` | If a union type is required to satisfy `Comparable` or another contract, the required functions must be defined explicitly, listing every variant pair (`when others` is forbidden in union dispatch, R-05-DISPATCH-4). |

## Further fixture directories

These directories are named for a rule id that is not, or is no longer, a rule comment in the specification (the rule was renumbered, merged or retired, or the directory groups extra cases). The rule each one tests is the `#@spec` line of its fixtures.

| Directory | Tests (`#@spec`) | Fixtures |
|---|---|---|
| [R-05-COV-RES-NESTED-NARROW](R-05-COV-RES-NESTED-NARROW/README.md) | R-05-DISPATCH-2 | `neg.brava` |
| [R-05-COV-UNION-ALT](R-05-COV-UNION-ALT/README.md) | R-05-DISPATCH-1 | `pos.brava` |

## Generated type-matrix fixtures

These directories are generated (their fixtures say so in their header): one program skeleton is expanded across a set of scalar types (integer ranges, `Byte`, `delta`, `digits`, subranges and others) and positions (a constant, a field, a collection element, a constructor argument and others), so that a rule is checked for every type it covers and not only the one a hand-written fixture happens to use. Each generated program computes its own expected output. Their header says not to edit them by hand.

| Family | Tests (`#@spec`) | Directories |
|---|---|---|
| `R-05-UNIONCASE-MX-*` | R-05-NARROW-2 | 1 |
