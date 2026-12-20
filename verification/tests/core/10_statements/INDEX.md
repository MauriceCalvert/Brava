# 10. Statements: fixture index

One row per normative rule `R-10-*` of the specification, in document order. The chapter is [`docs/spec/10_statements.md`](../../../../docs/spec/10_statements.md); rules of this chapter that live in a library reference page link to that page.

- **Category** is the rule's kind as tagged in the specification: `normal` (a program must be accepted and behave as stated), `robust` (a program must be rejected with the named diagnostic), `runtime` (a program must panic as stated), and `boundary` or `structural` where the rule says so.
- **Diagnostic** is the code or panic group the rule names, if any. Codes are listed in [`diagnostic_codes.md`](../../../diagnostic_codes.md).
- **Fixtures** are the files in the rule's directory. By convention `pos.brava` must be accepted and `neg.brava` must be rejected; each file's `#@` header states exactly what is expected of it. A trailing `/` marks a directory of packages or data the fixtures use.
- **Rule** is the first sentence of the rule's text; the specification is authoritative.

32 rules; 32 have a fixture directory here.

| Rule | Category | Diagnostic | Fixtures | Rule text |
|---|---|---|---|---|
| [R-10-IF-1](R-10-IF-1/README.md) | normal | — | `pos.brava` | The `if` statement has the form `if cond ... |
| [R-10-IF-2](R-10-IF-2/README.md) | robust | `E_TYPE` | `neg.brava`, `pos.brava` | `if` is a statement only. It does not have an expression form. |
| [R-10-IF-3](R-10-IF-3/README.md) | normal | — | `run_plain_guard.brava` | **A plain `if` is a guard.** An `if` with no `elsif` arm needs no `else`. |
| [R-10-IF-4](R-10-IF-4/README.md) | robust | `E_IF_NOT_TOTAL` | `neg_call.brava`, `neg_mixed.brava`, `neg_uncovered.brava`, `pos.brava` | **Chains are total.** An `if` with one or more `elsif` arms is a multi-way choice. |
| [R-10-IF-5](R-10-IF-5/README.md) | normal | — | `pos.brava`, `run_real_membership.brava` | **Decidable coverage.** When every condition of a chain compares one and the same variable (a local, parameter or field path) with compile-time constants — by `<`, `<=`, `>`, `>=`, by `==` / `<>` on a non-float type, … |
| [R-10-IF-6](R-10-IF-6/README.md) | normal | — | `run_explicit_else.brava` | **Unreachable is stated.** An `else` arm the programmer believes unreachable says so with an explicit `panic` of the program's own payload (§15.1), or with `assert` when the claim is to be proven (a logic panic, … |
| [R-10-CASE-1](R-10-CASE-1/README.md) | robust | `E_CASE_NONEXHAUSTIVE` | `neg.brava`, `neg_count_subject.brava`, `neg_enum_range_gap.brava`, `neg_for_var_gap.brava`, `neg_int_gap.brava`, `neg_optional_subject.brava`, `neg_unbounded_subject.brava`, `pos.brava`, `pos_count_and_for_var.brava`, `pos_discrete_coverage.brava`, `range_arm_containment.brava`, `run_field_path_payload.brava`, `run_optional_guarded_subject.brava`, `string_subject.brava` | Exhaustive coverage is enforced. `case` operates on discrete values and union types. |
| [R-10-CASE-4](R-10-CASE-4/README.md) | normal | — | `run_glyph_case_ranges.brava` | **Glyph choices.** In a `case` over a glyph enumeration or `CodePoint`, a `when` choice may be a one-glyph literal or a run of them, typed by the scrutinee (R-02-GLYPH-4). |
| [R-10-CASE-5](R-10-CASE-5/README.md) | robust | `E_CASE_CHOICE_NOT_MEMBER` | `neg_empty_range.brava`, `neg_enum_other_literal.brava`, `neg_for_var_outside.brava`, `neg_int_range_outside.brava`, `neg_int_value_outside.brava`, `neg_subset_glyph.brava`, `neg_try_payload_not_raised.brava`, `neg_union_non_member.brava`, `pos_nested_composition.brava` | **Every choice is a member.** A `when` choice that names a member of the subject's type must name one. |
| [R-10-CASE-6](R-10-CASE-6/README.md) | robust | `E_CASE_CHOICE_OVERLAP` | `neg_enum_duplicate.brava`, `neg_others_empty.brava`, `neg_range_overlap.brava`, `neg_union_duplicate.brava`, `pos_disjoint.brava` | **Choices are disjoint.** Each value of the subject is covered by one choice. |
| [R-10-CASE-7](R-10-CASE-7/README.md) | robust | `E_CASE_CHOICE_NOT_STATIC` | `neg_runtime_choice.brava` | **Choices are static.** A value choice and each bound of a range choice is a compile-time value. |
| [R-10-CASE-2](R-10-CASE-2/README.md) | robust | `E_TYPE` | `neg.brava`, `pos.brava` | `case` is a statement only. It does not have an expression form. |
| [R-10-CASE-3](R-10-CASE-3/README.md) | robust | `E_USE_CASE` | `neg_enum.brava`, `neg_threshold.brava`, `pos.brava` | **Use `case` where it fits.** An `if` with one or more `elsif` arms whose conditions all test the same expression of a discrete type (integer range, enumeration, `Byte`) or of a union type against compile-time … |
| [R-10-LOOP-1](R-10-LOOP-1/README.md) | normal | — | `pos.brava`, `run_for_boxed_elements.brava`, `run_for_over_collection_call.brava`, `run_for_over_narrowed_ref.brava`, `run_for_over_set_algebra_call.brava` | Brava provides `while` and `for` loop forms. |
| [R-10-LOOP-2](R-10-LOOP-2/README.md) | robust | `E_FOR_NOT_ITERABLE` | `neg.brava`, `pos.brava`, `run_yield_call.brava` | The `for` loop requires the right-hand side to be an Iterable type. |
| [R-10-LOOP-4](R-10-LOOP-4/README.md) | normal | — | `run_iterator_class.brava`, `run_iterator_releasable.brava`, `run_rebind_map_over_itself.brava`, `run_rebind_over_itself_exit_next.brava`, `run_rebind_over_itself_nested.brava`, `run_rebind_over_itself_once.brava`, `run_rebind_over_itself_twice.brava` | A `for` loop desugars to a hidden `mutable` iterator binding advanced by loan (§6.4.1) plus `while`. |
| [R-10-LOOP-3](R-10-LOOP-3/README.md) | robust | `E_TYPE` | `neg.brava`, `pos.brava`, `pos_group_field.brava` | The loop variable is declared implicitly — its type is the element type of the iterable. |
| [R-10-LOOP-5](R-10-LOOP-5/README.md) | normal | — | `pos_append_in_loop_branch.brava`, `pos_reverse_range.brava` | Over `xs'range` for a `List` (or `String`) binding `xs`, the loop variable is a `Position(xs)` (R-09-RANGE-8, §2.13). |
| [R-10-STEP-1](R-10-STEP-1/README.md) | normal | — | `pos.brava` | The `step` keyword sets the stride for iteration over a discrete range. |
| [R-10-STEP-2](R-10-STEP-2/README.md) | normal | — | `pos.brava` | `step` appears after the range expression and before the body. |
| [R-10-STEP-3](R-10-STEP-3/README.md) | robust | `E_RANGE` | `neg.brava`, `pos.brava` | A step of zero is a compile error if the value is a constant. |
| [R-10-STEP-4](R-10-STEP-4/README.md) | normal | — | `pos.brava`, `run_computed_enum_step.brava`, `run_signed_enum_step.brava` | `step` works with any discrete range, including enumerations. |
| [R-10-STEP-5](R-10-STEP-5/README.md) | robust | `E_STEP_ON_COLLECTION` | `neg.brava`, `pos.brava` | `step` is not valid with collection iteration — it applies only to discrete ranges. |
| [R-10-EXIT-1](R-10-EXIT-1/README.md) | normal | — | `neg.brava`, `pos.brava` | `exit when` breaks out of the enclosing loop. |
| [R-10-NEXT-1](R-10-NEXT-1/README.md) | normal | — | `neg.brava`, `pos.brava` | `next when` skips the rest of the current iteration and proceeds to the next. |
| [R-10-NEXT-2](R-10-NEXT-2/README.md) | normal | — | `pos.brava` | `exit when` and `next when` are valid in all loop forms. |
| [R-10-EXIT-2](R-10-EXIT-2/README.md) | robust | `E_EXIT_OUTSIDE_LOOP` | `neg_audit.brava`, `neg_nested_function.brava` | `exit` and `exit when` appear only inside the body of a loop of the same function. |
| [R-10-NEXT-3](R-10-NEXT-3/README.md) | robust | `E_NEXT_OUTSIDE_LOOP` | `neg_audit.brava` | `next` and `next when` likewise appear only inside a loop body of the same function, or are rejected with `E_NEXT_OUTSIDE_LOOP`. |
| [R-10-INVARIANT-1](R-10-INVARIANT-1/README.md) | normal | — | `neg_for_accumulator_exceeds_count.brava`, `neg_for_range_accumulator_exceeds_count.brava`, `neg_stepped_loop_index.brava`, `neg_stepped_trip_count_minimum.brava`, `pos_for_accumulator_bounded_by_count.brava`, `pos_for_computed_bound.brava`, `pos_for_count_bound.brava`, `pos_for_range_accumulator_bounded_by_count.brava`, `pos_stepped_trip_count.brava` | **Recurrences bounded by trip count.** In a `for` loop, an additive update `acc = acc + e` (or `acc = acc - e`, an increment of `-e`) whose increment lies in `lo..hi` gives `acc` a range after the loop computed from … |
| [R-10-INVARIANT-2](R-10-INVARIANT-2/README.md) | normal | — | `neg_exit_does_not_assume_negated_guard.brava`, `neg_loop_variable.brava`, `neg_not_boolean.brava`, `pos.brava`, `pos_negated_guard_after_loop.brava`, `run_for_invariant.brava` | **Loop invariants on the header.** A `while` loop, a conditional reset, a multiplicative update, or any accumulation the trip-count rule does not cover is bounded by one or more `invariant <expr>` clauses on the loop … |
| [R-10-INVARIANT-3](R-10-INVARIANT-3/README.md) | robust | `E_UNPROVEN` | `neg_unproved_invariants.brava`, `run_preserved_invariant.brava` | An `invariant` clause that cannot be proven on entry or preserved by an iteration is rejected with `E_UNPROVEN`, as is a loop binding neither the trip-count rule nor an invariant bounds. |
| [R-10-GOTO-1](R-10-GOTO-1/README.md) | robust | `E_GOTO_FORBIDDEN` | `neg.brava`, `pos.brava` | Brava has no goto statement. Any attempt to introduce one is rejected. |

## Further fixture directories

These directories are named for a rule id that is not, or is no longer, a rule comment in the specification (the rule was renumbered, merged or retired, or the directory groups extra cases). The rule each one tests is the `#@spec` line of its fixtures.

| Directory | Tests (`#@spec`) | Fixtures |
|---|---|---|
| [R-10-FIX-STRCASE](R-10-FIX-STRCASE/README.md) | R-10-CASE-1 | `pos.brava` |

## Generated type-matrix fixtures

These directories are generated (their fixtures say so in their header): one program skeleton is expanded across a set of scalar types (integer ranges, `Byte`, `delta`, `digits`, subranges and others) and positions (a constant, a field, a collection element, a constructor argument and others), so that a rule is checked for every type it covers and not only the one a hand-written fixture happens to use. Each generated program computes its own expected output. Their header says not to edit them by hand.

| Family | Tests (`#@spec`) | Directories |
|---|---|---|
| `R-10-CASERANGE-MX-*` | R-10-CASE-1 | 3 |
| `R-10-CASESUBJ-MX-*` | R-10-CASE-1 | 3 |
| `R-10-FORBOUND-MX-*` | R-10-LOOP-1 | 3 |
| `R-10-STEPZERO-MX-*` | R-10-STEP-2 | 3 |
