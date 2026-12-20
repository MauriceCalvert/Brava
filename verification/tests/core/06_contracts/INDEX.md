# 6. Contracts: fixture index

One row per normative rule `R-06-*` of the specification, in document order. The chapter is [`docs/spec/06_contracts.md`](../../../../docs/spec/06_contracts.md); rules of this chapter that live in a library reference page link to that page.

- **Category** is the rule's kind as tagged in the specification: `normal` (a program must be accepted and behave as stated), `robust` (a program must be rejected with the named diagnostic), `runtime` (a program must panic as stated), and `boundary` or `structural` where the rule says so.
- **Diagnostic** is the code or panic group the rule names, if any. Codes are listed in [`diagnostic_codes.md`](../../../diagnostic_codes.md).
- **Fixtures** are the files in the rule's directory. By convention `pos.brava` must be accepted and `neg.brava` must be rejected; each file's `#@` header states exactly what is expected of it. A trailing `/` marks a directory of packages or data the fixtures use.
- **Rule** is the first sentence of the rule's text; the specification is authoritative.

31 rules; 31 have a fixture directory here.

| Rule | Category | Diagnostic | Fixtures | Rule text |
|---|---|---|---|---|
| [R-06-DEF-1](R-06-DEF-1/README.md) | normal | — | `neg_task_slot.brava`, `pos.brava` | A contract defines a set of function signatures that a type must provide. |
| [R-06-SYNTAX-1](R-06-SYNTAX-1/README.md) | normal | — | `pos.brava` | A contract is declared with `contract Name is` ... |
| [R-06-DEFAULT-1](R-06-DEFAULT-1/README.md) | normal | — | `pos.brava` | A contract may provide default function implementations. |
| [R-06-DEFAULT-2](R-06-DEFAULT-2/README.md) | robust | `E_TYPE` | `pos.brava`, `pos_run.brava` | Default implementations may only call other functions in the same contract. |
| [R-06-COMPOSE-1](R-06-COMPOSE-1/README.md) | normal | — | `pos.brava`, `pos_composed_class_run/`, `pos_imported_class_run/`, `pos_imported_composed_run/` | A contract may be defined as the combination of other contracts. |
| [R-06-COMPOSE-2](R-06-COMPOSE-2/README.md) | robust | `E_NAME_AMBIGUOUS` | `pos.brava`, `pos_run.brava` | Function name collisions between constituent contracts are a compile error unless the combined contract provides its own implementation of the colliding function. |
| [R-06-COMPOSE-3](R-06-COMPOSE-3/README.md) | normal | — | `pos.brava` | The programmer chooses which constituent's function to delegate to, or provides a new implementation. |
| [R-06-COMPOSE-4](R-06-COMPOSE-4/README.md) | normal | — | `pos.brava` | A combined contract may also declare additional functions of its own. |
| [R-06-DIAMOND-1](R-06-DIAMOND-1/README.md) | robust | `E_NAME_AMBIGUOUS` | `pos.brava`, `pos_run.brava` | The same rule applies when a class independently satisfies two contracts that both provide a default for the same function signature. |
| [R-06-ITER-1](R-06-ITER-1/README.md) | normal | — | `neg_iterable_boolean.brava`, `neg_iterable_channel.brava`, `neg_iterable_enum_value.brava`, `neg_iterable_group.brava`, `neg_iterable_list_wrong_element.brava`, `neg_iterable_scalar.brava`, `neg_iterable_string_not_code_points.brava`, `neg_iterable_type_range_wrong_element.brava`, `neg_next_immutable_list_iterator.brava`, `pos.brava`, `pos_named_iterator_run.brava`, `run_collect_stored_iterable.brava`, `run_for_over_iterable_class.brava`, `run_iterable_map_entries.brava`, `run_iterable_param_sources.brava`, `run_iterable_range_element_overflow.brava`, `run_iterator_outlives_source.brava`, `run_materialized_list_iterable.brava` | Two contracts govern sequential traversal. |
| [R-06-ITER-5](R-06-ITER-5/README.md) | normal | — | `pos.brava` | Copying an iterator copies its position: two copies advance independently. |
| [R-06-ITER-2](R-06-ITER-2/README.md) | normal | — | `iterable_group_field.brava`, `pos.brava` | `Iterable(T).iterator()` returns a freshly-allocated `Iterator(T)` positioned at the start of the sequence on every call. |
| [R-06-ITER-3](R-06-ITER-3/README.md) | normal | — | `run_restart_yield.brava` | For lazy sources (yield-function results, query pipelines, Iterable-index slices) each `.iterator()` call re-runs the underlying computation from the start. |
| [R-06-ITER-4](R-06-ITER-4/README.md) | normal | — | `pos.brava` | Once an `Iterator(T)` returns `NONE` from `next`, all subsequent `next` calls on that same iterator idempotently return `NONE`. |
| [R-06-ITER-EFFECT-1](R-06-ITER-EFFECT-1/README.md) | robust | `E_TYPE` | `neg_class_source_impure.brava`, `neg_direct_iterable_effect.brava`, `neg_effect_consumer_pure.brava`, `neg_effect_to_pure_slot.brava`, `neg_foreign_effect_consumer/`, `neg_impure_pipeline.brava`, `neg_panicking_pipeline_arg.brava`, `neg_panics_not_listed.brava`, `pos_class_source_effect.brava`, `pos_effect_slot.brava`, `pos_panics_union_terminal.brava`, `pos_pure_pipeline.brava` | **Effects travel with the iterable.** A value of type `Iterable(T)` (and an `Iterator(T)`) carries the purity and panic set of the computation its advancing operation runs, as a function type does (R-11-FNTYPE-1/2). |
| [R-06-HASH-1](R-06-HASH-1/README.md) | normal | — | `pos.brava` | `==`, `<>` and `<` on a programmer type are always **derived** by the compiler, never written by hand. |
| [R-06-HASH-8](R-06-HASH-8/README.md) | robust | `E_KEY_IMPURE` | `neg_effectful_order_key.brava` | **A key projection is pure and a function of its receiver.** An `equality_key` or `order_key` is a pure function with `panics none`, and it reaches no gateway and no task-current state (§13.2.5). |
| [R-06-HASH-2](R-06-HASH-2/README.md) | normal | — | `pos.brava` | **Groups.** Groups list `Equatable` (and `Comparable(field list)`) after `is` (§4.5) to get compiler-generated `==` (every field) and `<` (lexicographic over the listed fields). |
| [R-06-HASH-3](R-06-HASH-3/README.md) | normal | — | `neg.brava`, `pos.brava` | **Class equality key.** When equality is not field-by-field comparison, the type is a class. |
| [R-06-HASH-4](R-06-HASH-4/README.md) | normal | — | `neg.brava`, `pos.brava`, `pos_prove_order_key.brava` | **Class order key.** A class satisfying `Comparable` provides an *order key*. |
| [R-06-HASH-5](R-06-HASH-5/README.md) | robust | `E_HANDWRITTEN_OPERATOR` | `neg_class_free.brava`, `neg_group_free.brava`, `neg_hash_fields.brava`, `neg_lt.brava`, `pos.brava`, `pos_group_derived.brava`, `pos_run.brava` | **Comparison on groups and classes is derived.** A group gets `==` from `Equatable` and `<` from `Comparable(field list)` (R-06-HASH-2). |
| [R-06-HASH-6](R-06-HASH-6/README.md) | robust | `E_KEY_INCONSISTENT` | `neg.brava`, `neg_class_drops_state.brava`, `neg_class_two_keys.brava`, `neg_nested_group_key.brava`, `pos.brava`, `pos_class_exposes_state.brava`, `pos_complete.brava` | **Consistency for keys.** A type used as a `Set` element or `Map` key must have an ordering that is total and consistent with its equality. |
| [R-06-HASH-7](R-06-HASH-7/README.md) | normal | — | `pos.brava`, `pos_run.brava` | **Similarity is not equality.** A non-transitive relation such as perceptual closeness is an ordinary function (`similar(a, b)`), never `==`. |
| [R-06-STD-1](R-06-STD-1/README.md) | normal | — | `pos.brava` | The standard contracts and their roles. |
| [R-06-STD-3](R-06-STD-3/README.md) | robust | `E_TYPE` | `neg_approximate.brava`, `neg_comparable.brava`, `neg_param.brava`, `pos.brava` | **Numeric contracts.** Three built-in contracts are satisfied by definition and never declared. |
| [R-06-STD-2](R-06-STD-2/README.md) | normal | — | `pos.brava` | `Comparable` does NOT extend `Equatable`. |
| [R-06-BUILTIN-1](R-06-BUILTIN-1/README.md) | normal | — | `pos.brava` | The following table is normative. No declaration is required — these contracts are satisfied automatically by definition. |
| [R-06-BUILTIN-2](R-06-BUILTIN-2/README.md) | normal | — | `pos.brava` | Approximate reals satisfy `Comparable` (you can order them) but not `Equatable` (floating-point equality is unreliable and deliberately excluded). |
| [R-06-BUILTIN-3](R-06-BUILTIN-3/README.md) | normal | — | `pos.brava` | Group types satisfy whichever contracts they list after `is` (the compiler generates matching implementations from the structure). |
| [R-06-BUILTIN-4](R-06-BUILTIN-4/README.md) | robust | `E_KEY_NOT_ORDERED` | `neg_group_comparable_optional.brava`, `neg_set_optional_element.brava` | An optional `@T` is neither `Comparable` nor `Iterable`, whatever `T`, and is not compared by `==` itself. |
| [R-06-RETRO-1](R-06-RETRO-1/README.md) | robust | `E_CONTRACT_MISSING` | `pos.brava`, `pos_run.brava` | Contract satisfaction is declared at the type definition site, in the type's contract list after `is`. |

## Generated type-matrix fixtures

These directories are generated (their fixtures say so in their header): one program skeleton is expanded across a set of scalar types (integer ranges, `Byte`, `delta`, `digits`, subranges and others) and positions (a constant, a field, a collection element, a constructor argument and others), so that a rule is checked for every type it covers and not only the one a hand-written fixture happens to use. Each generated program computes its own expected output. Their header says not to edit them by hand.

| Family | Tests (`#@spec`) | Directories |
|---|---|---|
| `R-06-EQREFL-MX-*` | R-06-STD-2 | 30 |
