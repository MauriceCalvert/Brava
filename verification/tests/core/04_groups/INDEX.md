# 4. Groups: fixture index

One row per normative rule `R-04-*` of the specification, in document order. The chapter is [`docs/spec/04_groups.md`](../../../../docs/spec/04_groups.md); rules of this chapter that live in a library reference page link to that page.

- **Category** is the rule's kind as tagged in the specification: `normal` (a program must be accepted and behave as stated), `robust` (a program must be rejected with the named diagnostic), `runtime` (a program must panic as stated), and `boundary` or `structural` where the rule says so.
- **Diagnostic** is the code or panic group the rule names, if any. Codes are listed in [`diagnostic_codes.md`](../../../diagnostic_codes.md).
- **Fixtures** are the files in the rule's directory. By convention `pos.brava` must be accepted and `neg.brava` must be rejected; each file's `#@` header states exactly what is expected of it. A trailing `/` marks a directory of packages or data the fixtures use.
- **Rule** is the first sentence of the rule's text; the specification is authoritative.

37 rules; 36 have a fixture directory here.

| Rule | Category | Diagnostic | Fixtures | Rule text |
|---|---|---|---|---|
| [R-04-DEF-1](R-04-DEF-1/README.md) | normal | — | `pos.brava`, `pos_field_of_call_result.brava` | A group defines a composite type by content. |
| [R-04-DEF-2](R-04-DEF-2/README.md) | normal | — | `pos.brava`, `pos_nested_group_default.brava` | Members may optionally have defaults. Members without defaults must be supplied at every construction. |
| [R-04-DEF-3](R-04-DEF-3/README.md) | robust | `E_GROUP_MISSING_FIELD` | `neg_generic_result_arg.brava`, `pos.brava`, `pos_run.brava`, `run_generic_result_arg.brava` | A constructor that omits a member with no default is rejected. |
| [R-04-NAMED-1](R-04-NAMED-1/README.md) | robust | `E_FUNCTION_FORM` | `neg.brava`, `neg_template.brava`, `pos.brava` | **Named only.** Group construction names every member it supplies. |
| [R-04-OPT_NONE-1](R-04-OPT_NONE-1/README.md) | robust | `E_GROUP_MISSING_FIELD` | `neg.brava`, `pos.brava`, `pos_supplied.brava` | A member of type `@T` (optional reference) has no automatic default. |
| [R-04-OPT_NONE-2](R-04-OPT_NONE-2/README.md) | normal | — | `pos.brava` | Omission is a decision taken once, in the type. |
| [R-04-TEMPLATE-1](R-04-TEMPLATE-1/README.md) | normal | — | `adjacent_verbose_form.brava`, `fixture/`, `pos.brava`, `pos_other_package.brava` | `from` is the one spelling for "copy with changes". |
| [R-04-TEMPLATE-2](R-04-TEMPLATE-2/README.md) | robust | `E_TYPE` | `generic_instance.brava`, `pos.brava`, `pos_run.brava` | The template must be of the same group type (`E_TYPE`). |
| [R-04-TEMPLATE-3](R-04-TEMPLATE-3/README.md) | robust | `E_FUNCTION_FORM` | `neg.brava`, `neg_not_first.brava`, `pos.brava` | **At least one change.** A `from` construction naming no member is rejected. |
| [R-04-NEST-1](R-04-NEST-1/README.md) | normal | — | `pos.brava` | Groups may contain other groups and classes as members. |
| [R-04-NEST-2](R-04-NEST-2/README.md) | normal | — | `pos.brava` | Members are accessed by name: `path.start.dx`. |
| [R-04-NEST-3](R-04-NEST-3/README.md) | robust | `E_SELF_CONTAINMENT` | `neg_direct.brava`, `neg_indirect.brava`, `pos.brava`, `run_format_self_holding.brava` | A group or class may contain itself — directly, or through other groups, classes or union variants — only through an `@` field or a collection element type (`List`, `Set`, `Map`, which may be empty). |
| [R-04-PROP-1](R-04-PROP-1/README.md) | normal | — | `neg_collection_field_read.brava`, `neg_unknown_field_read.brava`, `pos.brava` | Groups are not iterable. Their members are known at compile time and accessed by name, never by computed index. |
| [R-04-PARAM-1](R-04-PARAM-1/README.md) | normal | — | `neg_ctor_member_wider.brava`, `neg_generic_group_list_field_mismatch.brava`, `neg_group_instance_mismatch.brava`, `pos.brava`, `run_ctor_member_overflow.brava`, `run_generic_group_ctor_bare_list.brava`, `run_generic_group_list_instances.brava`, `run_generic_recursive_group.brava`, `run_nested_group_generic_class.brava` | A group may take type parameters. The compiler generates a specialised version for each combination of type arguments used, the same as for parameterised classes. |
| [R-04-PARAM-4](R-04-PARAM-4/README.md) | robust | `E_INSTANTIATION_UNBOUNDED` | `neg_class.brava`, `neg_class_function.brava`, `neg_function.brava`, `neg_function_mutual.brava`, `neg_group.brava`, `neg_group_mutual.brava`, `pos_larger_without_cycle.brava`, `pos_mutual_same_arguments.brava`, `pos_plain_recursion.brava`, `pos_self_reference.brava` | **Instantiation is finite.** |
| [R-04-PARAM-2](R-04-PARAM-2/README.md) | normal | — | `pos.brava` | Type parameters may be constrained by a contract. |
| [R-04-PARAM-3](R-04-PARAM-3/README.md) | normal | — | `pos.brava` | Parameterised groups follow the same rules as non-parameterised groups. |
| [R-04-CONTRACT-1](R-04-CONTRACT-1/README.md) | normal | — | `pos.brava` | Groups can request compiler-generated implementations of standard contracts by listing them after `is`, before the first field declaration. |
| [R-04-CONTRACT-2](R-04-CONTRACT-2/README.md) | normal | — | `pos.brava` | Because a group has no body operations, contract implementations are always compiler-generated from the group's structure. |
| [R-04-CONTRACT-3](R-04-CONTRACT-3/README.md) | robust | `E_TYPE` | `pos.brava`, `pos_nested.brava`, `pos_nested_run.brava`, `pos_run.brava` | Every member must itself satisfy the listed contract. |
| [R-04-CONTRACT-4](R-04-CONTRACT-4/README.md) | robust | `E_FLOAT_EQUALITY` | `pos.brava`, `pos_run.brava` | A group with an approximate member cannot derive `Equatable`. |
| [R-04-CONTRACT-5](R-04-CONTRACT-5/README.md) | normal | — | `pos.brava`, `pos_run_empty.brava` | `Equatable` compares each member for equality. |
| [R-04-CONTRACT-10](R-04-CONTRACT-10/README.md) | robust | `E_CONTRACT_MISSING` | `neg.brava`, `pos.brava`, `run_equatable_collection_fields.brava`, `run_equatable_nested_collection_fields.brava` | `==` and `<>` on a group are the operations of its derived `Equatable`. |
| [R-04-CONTRACT-6](R-04-CONTRACT-6/README.md) | normal | — | `adjacent_only_by_surname.brava`, `pos.brava`, `pos_run_signed.brava` | `Comparable(fields)` compares members lexicographically in the listed order. |
| [R-04-CONTRACT-7](R-04-CONTRACT-7/README.md) | robust | `E_TYPE` | `pos.brava`, `pos_nested.brava`, `pos_nested_run.brava`, `pos_run.brava`, `pos_run_real.brava` | Every member listed in a `Comparable(...)` clause must itself satisfy `Comparable`. |
| [R-04-CONTRACT-8](R-04-CONTRACT-8/README.md) | normal | — | `pos.brava`, `run_nested_fields.brava` | `Formattable` generates a string representation. |
| [R-04-CONTRACT-9](R-04-CONTRACT-9/README.md) | normal | — | `pos.brava` | The contract list is comma-separated type-category (MixedCase) names. |
| [R-04-INIT-1](R-04-INIT-1/README.md) | robust | `E_TYPE` | `pos.brava`, `pos_run.brava` | Every variable and every constant must be initialised at declaration. |
| [R-04-ANNOT-1](R-04-ANNOT-1/README.md) | robust | `E_UNRESOLVED_IDENTIFIER` | `neg_misspelt.brava`, `pos.brava` | Every declaration carries an explicit type annotation, without exception. |
| [R-04-ANNOT-2](R-04-ANNOT-2/README.md) | normal | — | `pos.brava` | The `for` loop variable is a separate exception. |
| [R-04-INV-1](R-04-INV-1/README.md) | normal | — | `neg_implies_clause_broken.brava`, `neg_quantifier_list_replacement.brava`, `pos_field_named_invariant.brava`, `pos_implies_clause.brava`, `pos_quantifier_clause.brava`, `pos_quantifier_whole_return.brava` | A group states a condition that every value of it satisfies with one or more `invariant <expr>` clauses after its fields. |
| [R-04-INV-2](R-04-INV-2/README.md) | normal | — | `run_generated_predicates.brava` | **An invariant is a predicate.** The clauses of a group `G` define the Boolean function `invariant_of_g(f1. |
| [R-04-INV-3](R-04-INV-3/README.md) | normal | — | `neg_invariant_not_restored.brava`, `neg_invariant_unproven_argument.brava`, `neg_mutable_param_copy_breaks.brava`, `pos_invariant_clause.brava`, `pos_mutable_param_copy.brava` | **An invariant holds at every function boundary.** A function that takes a parameter `p. |
| [R-04-INV-5](R-04-INV-5/README.md) | normal | — | `neg_bodyless_argument.brava`, `neg_bodyless_result_not_assumed.brava`, `neg_generator_argument.brava`, `neg_multi_result.brava`, `neg_other_file/`, `neg_other_package/`, `neg_other_package_result/`, `pos_bodyless_argument.brava`, `pos_generator_argument.brava`, `pos_multi_result.brava`, `pos_multi_result_bound.brava`, `pos_multi_result_construct.brava`, `pos_other_file/`, `pos_other_package/` | **Scope of the clauses.** The clauses of a group `G` reach every function whose parameter or result type names `G`, wherever the function is declared. |
| [R-04-INV-4](R-04-INV-4/README.md) | robust | `E_GROUP_INVARIANT` | `neg_generic_group_invariant.brava` | A group with type parameters that declares an `invariant` clause is rejected with `E_GROUP_INVARIANT`. |
| R-04-INV-6 | normal | — | — | **What the prover knows.** Because the invariant is a `require` of the function, the body is analysed from the alternatives of its `or` (R-11-REQUIRE-8), and a parameter of a group type holding other groups gives the … |
| [R-04-INV-7](R-04-INV-7/README.md) | normal | — | `neg_call_result_reassigned.brava`, `neg_multi_result_other_component.brava`, `pos_call_argument_invariant.brava`, `pos_call_result_invariant.brava` | **A call result carries its invariant.** The clause `ensure group_invariant_of_g(f'result)` of a function that returns `G` is known of the variable that receives the result (`mid. |

## Further fixture directories

These directories are named for a rule id that is not, or is no longer, a rule comment in the specification (the rule was renumbered, merged or retired, or the directory groups extra cases). The rule each one tests is the `#@spec` line of its fixtures.

| Directory | Tests (`#@spec`) | Fixtures |
|---|---|---|
| [R-04-COV-CNV-GRP-GENPOS](R-04-COV-CNV-GRP-GENPOS/README.md) | R-04-PARAM-1 | `pos.brava` |
| [R-04-COV-CNV-GRP-POS](R-04-COV-CNV-GRP-POS/README.md) | R-04-DEF-2 | `pos.brava` |
| [R-04-COV-CTORARGS](R-04-COV-CTORARGS/README.md) | R-04-DEF-2 | `neg_group_unknown_field.brava`, `neg_variant_unknown_field.brava`, `pos_walker_shapes.brava` |
| [R-04-COV-DRV-COLL](R-04-COV-DRV-COLL/README.md) | R-04-CONTRACT-5 | `pos.brava` |
| [R-04-COV-DRV-DUPC](R-04-COV-DRV-DUPC/README.md) | R-04-CONTRACT-9 | `pos.brava` |
| [R-04-COV-DRV-NEST](R-04-COV-DRV-NEST/README.md) | R-04-NEST-1 | `pos.brava` |
| [R-04-COV-DRV-OPS](R-04-COV-DRV-OPS/README.md) | R-04-CONTRACT-6 | `pos.brava` |
| [R-04-FIX-DRVCMP](R-04-FIX-DRVCMP/README.md) | R-04-CONTRACT-6 | `pos.brava` |
| [R-04-FIX-GENINFER](R-04-FIX-GENINFER/README.md) | R-04-ANNOT-1 | `pos.brava` |
| [R-04-FIX-ZEROEQ](R-04-FIX-ZEROEQ/README.md) | R-04-CONTRACT-3 | `neg_nested_underived.brava`, `pos.brava` |

## Generated type-matrix fixtures

These directories are generated (their fixtures say so in their header): one program skeleton is expanded across a set of scalar types (integer ranges, `Byte`, `delta`, `digits`, subranges and others) and positions (a constant, a field, a collection element, a constructor argument and others), so that a rule is checked for every type it covers and not only the one a hand-written fixture happens to use. Each generated program computes its own expected output. Their header says not to edit them by hand.

| Family | Tests (`#@spec`) | Directories |
|---|---|---|
| `R-04-CMP-MX-*` | R-04-CONTRACT-6 | 8 |
| `R-04-GRPTPL-MX-*` | R-04-TEMPLATE-1 | 1 |
| `R-04-NESTACC-MX-*` | R-04-NEST-1 | 1 |
