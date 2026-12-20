# 7. Classes: fixture index

One row per normative rule `R-07-*` of the specification, in document order. The chapter is [`docs/spec/07_classes.md`](../../../../docs/spec/07_classes.md); rules of this chapter that live in a library reference page link to that page.

- **Category** is the rule's kind as tagged in the specification: `normal` (a program must be accepted and behave as stated), `robust` (a program must be rejected with the named diagnostic), `runtime` (a program must panic as stated), and `boundary` or `structural` where the rule says so.
- **Diagnostic** is the code or panic group the rule names, if any. Codes are listed in [`diagnostic_codes.md`](../../../diagnostic_codes.md).
- **Fixtures** are the files in the rule's directory. By convention `pos.brava` must be accepted and `neg.brava` must be rejected; each file's `#@` header states exactly what is expected of it. A trailing `/` marks a directory of packages or data the fixtures use.
- **Rule** is the first sentence of the rule's text; the specification is authoritative.

75 rules; 73 have a fixture directory here.

| Rule | Category | Diagnostic | Fixtures | Rule text |
|---|---|---|---|---|
| [R-07-DEF-1](R-07-DEF-1/README.md) | normal | — | `pos.brava` | A class is a type that bundles hidden data with public operations. |
| [R-07-DEF-2](R-07-DEF-2/README.md) | robust | `E_INHERITANCE` | `pos.brava`, `pos_run.brava` | There is no class inheritance. A class declaration that names another class as a base is rejected. |
| [R-07-STRUCT-1](R-07-STRUCT-1/README.md) | normal | — | `pos.brava`, `pos_no_is.brava` | A class declaration takes the form `class Name [(params)] [is contracts]` followed by zero or more zones, terminated by `end Name`. |
| [R-07-STRUCT-2](R-07-STRUCT-2/README.md) | normal | — | `pos.brava` | Contracts, if any, appear after `is` as a comma-separated list of type-category (MixedCase) names, before the body begins (`public`, `private`, or the first field/function declaration). |
| [R-07-STRUCT-3](R-07-STRUCT-3/README.md) | robust | `E_CONTRACT_MISSING` | `neg_formattable_without_to_string.brava`, `pos.brava`, `pos_run.brava` | The compiler verifies all required contract functions are present with correct signatures. |
| [R-07-STRUCT-4](R-07-STRUCT-4/README.md) | normal | — | `pos.brava` | A class body consists of zero or more **zones**. |
| [R-07-STRUCT-8](R-07-STRUCT-8/README.md) | robust | `E_NAME_AMBIGUOUS` | `fixture/`, `neg_qualified.brava`, `pos.brava`, `pos_run.brava`, `pos_user_class_builtin_names.brava` | **Public functions belong to the package.** A function in a class's `public` zone is declared in the scope of the package that encloses the class, with the visibility of the package zone the class sits in. |
| [R-07-STRUCT-9](R-07-STRUCT-9/README.md) | robust | `E_SHADOW` | `pos.brava`, `pos_run.brava` | **Private functions belong to the class.** A function in a class's `private` zone is visible only inside that class body and never collides with names outside it. |
| [R-07-STRUCT-5](R-07-STRUCT-5/README.md) | normal | — | `pos.brava` | When both zones appear, they appear in the fixed order `public` then `private`. |
| [R-07-STRUCT-6](R-07-STRUCT-6/README.md) | robust | `E_FUNCTION_FORM` | `pos.brava`, `pos_run.brava` | Out-of-order zones, repeated zones, or any other interleaving is a compile error. |
| [R-07-STRUCT-10](R-07-STRUCT-10/README.md) | robust | `E_FUNCTION_FORM` | `neg_field_before_zone.brava`, `neg_public_field.brava`, `pos.brava` | **Data is private.** A class's fields are declared in its `private` zone (§7.3, data hiding). |
| [R-07-STRUCT-7](R-07-STRUCT-7/README.md) | robust | `E_FUNCTION_FORM` | `pos.brava`, `pos_run.brava` | Classes have no `internal` zone. Helpers that several types in the same package need to share are free functions in the surrounding package's `internal` zone (§12.2). |
| [R-07-CONTRACT-1](R-07-CONTRACT-1/README.md) | normal | — | `pos.brava`, `run_formattable_to_string.brava` | Contracts listed after `is` are the class's promise to provide matching implementations in its body. |
| [R-07-CONTRACT-3](R-07-CONTRACT-3/README.md) | normal | — | `neg.brava`, `pos.brava` | `Equatable` and `Comparable` are the exception. |
| [R-07-CONTRACT-2](R-07-CONTRACT-2/README.md) | robust | `E_TYPE` | `neg_witness_strengthens_require.brava`, `neg_witness_weakens_ensure.brava`, `pos.brava`, `pos_ensure_none_unrestated.brava`, `pos_run.brava` | The compiler cross-checks the two: every contract function must be implemented, and every implementation must have the signature the contract prescribes. |
| [R-07-HIDE-1](R-07-HIDE-1/README.md) | robust | `E_CLASS_PRIVATE` | `neg_imported_class_field.brava`, `pos.brava`, `pos_run.brava`, `pos_run_imported_class_accessor.brava`, `run_imported_group_field.brava` | The private section is invisible to users. |
| [R-07-CTOR-1](R-07-CTOR-1/README.md) | robust | `E_FUNCTION_FORM` | `neg_name.brava`, `pos.brava`, `pos_run.brava` | **Declaration.** A class is built only by a constructor, declared `constructor Name(parameters)` and ended by `end Name`, where `Name` must be the enclosing class's name. |
| [R-07-CTOR-4](R-07-CTOR-4/README.md) | robust | `E_FUNCTION_FORM` | `pos.brava`, `pos_run.brava` | **Placement.** Constructors come first in their zone. |
| [R-07-CTOR-5](R-07-CTOR-5/README.md) | robust | `E_FUNCTION_FORM` | `pos.brava`, `pos_run.brava` | **At least one.** A class with fields and no constructor is rejected. |
| [R-07-CTOR-6](R-07-CTOR-6/README.md) | normal | — | `run_overload.brava` | **Overloading.** A class may declare several constructors, distinguished by parameter types under §11.9. |
| [R-07-CTOR-7](R-07-CTOR-7/README.md) | robust | `E_FUNCTION_FORM` | `pos.brava`, `pos_run.brava` | **Contracts.** A constructor takes `require` clauses and no `ensure` clause. |
| [R-07-CTOR-2](R-07-CTOR-2/README.md) | robust | `E_CLASS_PRIVATE` | `neg_outside.brava`, `pos.brava`, `pos_run.brava` | **Body.** The `is` body assigns every field exactly once, as `field = expression`, as a statement at the top level of the body. |
| [R-07-CTOR-3](R-07-CTOR-3/README.md) | robust | `E_GROUP_MISSING_FIELD` | `neg_twice.brava`, `pos.brava`, `pos_run.brava` | A constructor body that leaves a field unassigned is rejected with `E_GROUP_MISSING_FIELD`. |
| [R-07-CTOR-8](R-07-CTOR-8/README.md) | robust | `E_UNRESOLVED_IDENTIFIER` | `neg_shadow.brava`, `pos.brava`, `pos_run.brava` | **Reading fields.** In the body a field may be read only after the statement that assigns it. |
| [R-07-CTOR-9](R-07-CTOR-9/README.md) | robust | `E_FUNCTION_FORM` | `pos.brava`, `pos_run.brava` | **No exits.** A constructor has no `return`. |
| [R-07-CTOR-10](R-07-CTOR-10/README.md) | normal | — | `run_named.brava` | **Calls.** A call `Name(...)` on a class selects a constructor by overload resolution (R-02-CONV-9). |
| [R-07-CTOR-11](R-07-CTOR-11/README.md) | normal | — | `run_delegation.brava` | **Delegation.** A constructor may build an instance with another constructor into a local and assign fields from it. |
| [R-07-CTOR-12](R-07-CTOR-12/README.md) | robust | `E_CTE_PANIC` | `pos.brava`, `pos_run.brava` | **Compile time.** A package-level constant of a class type is built by a constructor evaluated at compile time. |
| [R-07-IMMUT-1](R-07-IMMUT-1/README.md) | robust | `E_FIELD_WRITE` | `pos.brava`, `pos_run.brava` | A class field is immutable after construction. |
| [R-07-IMMUT-2](R-07-IMMUT-2/README.md) | normal | — | `pos.brava` | A method that conceptually updates a class calls a constructor — usually a template constructor (§7.4.2) — and returns the new instance. |
| [R-07-IMMUT-3](R-07-IMMUT-3/README.md) | normal | — | `pos.brava` | A class that needs to wrap genuinely mutable state — a file handle, a socket, a hardware register — does so through a `Releasable` field whose mutation is hidden inside the gateway boundary (§16, §13.2.2). |
| [R-07-TEMPLATE-1](R-07-TEMPLATE-1/README.md) | normal | — | `neg_none.brava`, `pos.brava`, `run_template_ctor_noleak.brava` | **Copy with changes.** A constructor whose first parameter is written `from old. |
| [R-07-TEMPLATE-2](R-07-TEMPLATE-2/README.md) | robust | `E_TYPE` | `neg_no_template.brava`, `pos.brava`, `pos_run.brava` | The `from` argument must be of the class's own type (`E_TYPE`). |
| [R-07-TEMPLATE-3](R-07-TEMPLATE-3/README.md) | robust | `E_RELEASABLE_MOVED` | `pos.brava`, `pos_run.brava` | **No templates with resources.** A class with any `Releasable` field may not declare a template constructor. |
| [R-07-NOINHERIT-1](R-07-NOINHERIT-1/README.md) | normal | — | `pos.brava` | Code reuse is achieved through composition — a class contains an instance of another class and delegates to it. |
| [R-07-COMPARE-1](R-07-COMPARE-1/README.md) | normal | — | `pos.brava` | \| Property       \| Group                  \| Class                  \| \|----------------\|------------------------\|------------------------\| \| Data           \| Public                 \| Hidden                 \| \| … |
| [R-07-PARAM-1](R-07-PARAM-1/README.md) | normal | — | `neg_class_argument_instance_mismatch.brava`, `neg_class_type_argument_mismatch.brava`, `pos.brava`, `pos_instance_representation_run.brava`, `run_consumed_generic_boxed.brava` | A class may take one or more type parameters. |
| [R-07-PARAM-2](R-07-PARAM-2/README.md) | normal | — | `pos.brava` | Type parameters may be constrained by a contract. |
| [R-07-PARAM-3](R-07-PARAM-3/README.md) | robust | `E_CONTRACT_MISSING` | `neg_element_contract_generator.brava`, `neg_element_contract_method.brava`, `neg_function_call.brava`, `pos.brava`, `pos_run.brava` | The compiler rejects instantiation if the concrete type does not satisfy the contract. |
| [R-07-PARAM-4](R-07-PARAM-4/README.md) | normal | — | `pos.brava` | Unconstrained parameters remain valid when no operations on the parameter are needed. |
| [R-07-PARAM-5](R-07-PARAM-5/README.md) | robust | `E_TYPE` | `neg_two_types.brava`, `pos_generic_calls.brava` | **Placeholders for a whole parameter type.** The inline form also types a whole parameter. |
| [R-07-COLL-1](R-07-COLL-1/README.md) | normal | — | `pos.brava` | Collections are parameterised library classes provided by the `Collections` package (§17.1). |
| [R-07-COLL-2](R-07-COLL-2/README.md) | normal | — | `pos.brava` | All implement `Iterable`. |
| [R-07-COLL-3](R-07-COLL-3/README.md) | robust | `E_UNPROVEN` | `adjacent_within_range.brava`, `boundary_at_last.brava`, `pos.brava` | Indexing with a key that has no value would be an `IndexOutOfRange`, a logic panic. |
| [R-07-COLL-4](R-07-COLL-4/README.md) | normal | — | `ascending_iteration.brava`, `large_literal.brava`, `ordered_group_keys.brava`, `ordered_runs_stress.brava`, `pos.brava`, `tree_group_keys.brava`, `tree_mode_stress.brava`, `tree_string_keys.brava` | Every `Set` and `Map` iterates in ascending storage order of its elements or keys (R-07-COLL-KEY-1. |
| [R-07-COLL-KEY-1](R-07-COLL-KEY-1/README.md) | robust | `E_KEY_NOT_ORDERED` | `neg_bounded_map_optional_key.brava`, `neg_map_boolean.brava`, `neg_map_group_equatable_only.brava`, `neg_map_optional_key.brava`, `neg_nested_set_class_equatable_only.brava`, `neg_set_boolean.brava`, `neg_set_class_comparable_only.brava`, `pos.brava`, `pos_class_group_keys.brava`, `run_class_full_field_order.brava`, `run_class_permuted_fields.brava`, `run_widened_key_fields.brava` | **Keys are Equatable and have a storage order.** A `Set` element type and a `Map` key type must be `Equatable` and have a **storage order**. |
| R-07-COLL-ORDER-1 | normal | — | — | **Collections of collections.** A `Set` or `Map` is `Equatable` when its contents are (`Map` values included), and `Comparable` when its contents are, ordered lexicographically over its ascending elements (for a … |
| [R-07-COLL-MAP-KEY-EQUATABLE](R-07-COLL-MAP-KEY-EQUATABLE/README.md) | robust | `E_MAP_KEY_NOT_EQUATABLE` | `neg.brava`, `pos.brava` | `Map(K, V)` requires `K` to satisfy `Equatable`. |
| [R-07-COLL-5](R-07-COLL-5/README.md) | normal | — | `pos.brava` | **No Bag type.** Brava does not provide a multiset (Bag) type. |
| [R-07-COLL-6](R-07-COLL-6/README.md) | normal | — | `pos_append_count_bound.brava` | **One length bound: `MAX_LENGTH`.** The length of every collection (`List`, `Set`, `Map`, `PriorityQueue`) and of every `String` is at most the Core named number `MAX_LENGTH = 2 ** 32`, the same on every target. |
| [R-07-LIT-1](R-07-LIT-1/README.md) | normal | — | `pos.brava` | A collection is constructed by calling the type name with its elements in parentheses. |
| [R-07-LIT-2](R-07-LIT-2/README.md) | normal | — | `pos.brava`, `run_concat_context.brava` | **`List` and `Set`** take a comma-separated sequence of values. |
| [R-07-LIT-3](R-07-LIT-3/README.md) | normal | — | `pos.brava` | **`Map`** takes a comma-separated sequence of `key = value` pairs. |
| [R-07-LIT-11](R-07-LIT-11/README.md) | robust | `E_DUPLICATE_KEY` | `neg_map_duplicate.brava`, `neg_named_constant_duplicate.brava`, `neg_set_duplicate.brava` | **Constant duplicates are compile errors.** Two elements of a `Set` literal, or two keys of a `Map` literal, that are equal compile-time constants are rejected with `E_DUPLICATE_KEY`. |
| [R-07-LIT-12](R-07-LIT-12/README.md) | normal | — | `run_set_collapse.brava`, `run_set_every_position.brava` | **Computed `Set` duplicates collapse.** `Set(x, y)` with `x == y` at run time has one element — deduplication is what a set means. |
| [R-07-LIT-13](R-07-LIT-13/README.md) | runtime | `DuplicateKey` | `run_discard_computed_map.brava`, `run_map_duplicate_field.brava`, `run_map_duplicate_panics.brava`, `run_map_duplicate_wide_key.brava`, `run_name_key_duplicate_panics.brava` | **Computed `Map` duplicates panic.** A `Map` literal whose computed keys contain two equal keys panics `DuplicateKey` (§15.6). |
| [R-07-LIT-10](R-07-LIT-10/README.md) | robust | `E_TYPE` | `neg_audit.brava`, `neg_concat_context.brava`, `neg_element_slot_type.brava` | **No anonymous tuples.** The elements of a literal must all have the element type. |
| [R-07-LIT-7](R-07-LIT-7/README.md) | normal | — | `neg_name_key_type.brava`, `neg_name_key_unresolved.brava`, `neg_quoted_key_type.brava`, `neg_value_type.brava`, `pos.brava`, `run_name_key_is_value.brava` | **Types and values by lookup.** Whether an argument of a type-name call is a type or a value is decided by name lookup, not by spelling. |
| R-07-LIT-14 | normal | — | — | **Collections are built in.** Collection literals are a built-in form (R-02-CONV-9). |
| [R-07-LIT-4](R-07-LIT-4/README.md) | normal | — | `pos.brava` | **Implicit narrowing of keys.** When the key type is a subtype (`range`, named enumeration, etc.), a literal key is narrowed to the declared key type using the same rule that applies to a named argument bound to a … |
| [R-07-LIT-5](R-07-LIT-5/README.md) | robust | `E_RANGE` | `pos.brava`, `pos_run.brava` | The literal must satisfy the key type's constraint — out-of-range literals are a compile-time error. |
| [R-07-LIT-8](R-07-LIT-8/README.md) | normal | — | `pos.brava` | For computed (non-literal) keys whose static type is wider than the declared key type, write the constructor explicitly. |
| [R-07-LIT-9](R-07-LIT-9/README.md) | normal | — | `pos.brava` | The same explicit form is always permitted on the literal side, for callers who prefer the redundancy. |
| [R-07-LIT-6](R-07-LIT-6/README.md) | normal | — | `pos.brava` | The key type may be any type satisfying `Equatable` and `Comparable` (R-07-COLL-KEY-1). |
| [R-07-BACKING-1](R-07-BACKING-1/README.md) | normal | — | `pos.brava` | The backing store depends on the key type, resolved at compile time during monomorphisation. |
| [R-07-BACKING-3](R-07-BACKING-3/README.md) | normal | — | `pos.brava` | **Ordered backing store:** The compiler selects the backing store by key type. |
| [R-07-BACKING-4](R-07-BACKING-4/README.md) | normal | — | `neg_slice_enumeration_key.brava`, `pos.brava`, `run_slice_comparable_enumeration.brava` | Where the key type is `Comparable`, ordered operations are available on a `Set` or `Map`. |
| [R-07-BACKING-6](R-07-BACKING-6/README.md) | normal | — | `pos.brava` | `keys()` returns a `List(K)` in ascending order. |
| [R-07-FILL-1](R-07-FILL-1/README.md) | normal | — | `pos.brava` | `List.fill(count, value)` creates a sequence of `count` elements all equal to `value`. |
| [R-07-FILL-2](R-07-FILL-2/README.md) | normal | — | `pos.brava` | `Map.fill(value)` requires the key type to be discrete with a statically known range (an enumeration, `Byte`, or an integer range type). |
| [R-07-FILL-3](R-07-FILL-3/README.md) | robust | `E_TYPE` | `pos.brava`, `pos_run.brava` | Calling `fill` on a `Map` collection with a `String` or general `Comparable` key is a compile error. |
| [R-07-SLICE-1](R-07-SLICE-1/README.md) | normal | — | `run_eager_slices.brava` | `[]` on a collection takes exactly one position or key (R-09-IDX-1). |
| [R-07-MERGE-1](R-07-MERGE-1/README.md) | normal | — | `pos.brava` | The collection classes define merge and set operations (see §17.1 for full signatures). |
| [R-07-MERGE-2](R-07-MERGE-2/README.md) | normal | — | `pos.brava` | For `Map`, a key present in both arguments takes `resolve(key, value_in_a, value_in_b)`. |
| [R-07-MERGE-3](R-07-MERGE-3/README.md) | normal | — | `pos.brava` | For `List`, `merge(a, b)` is concatenation. |

## Further fixture directories

These directories are named for a rule id that is not, or is no longer, a rule comment in the specification (the rule was renumbered, merged or retired, or the directory groups extra cases). The rule each one tests is the `#@spec` line of its fixtures.

| Directory | Tests (`#@spec`) | Fixtures |
|---|---|---|
| [R-07-BACKING-2](R-07-BACKING-2/README.md) | R-07-BACKING-2 (the directory's own id is retired) | `pos.brava` |
| [R-07-COV-CNV-MAPKEY-BASES](R-07-COV-CNV-MAPKEY-BASES/README.md) | R-07-LIT-4 | `pos.brava` |
| [R-07-COV-CNV-MAPKEY-DELTA](R-07-COV-CNV-MAPKEY-DELTA/README.md) | R-07-LIT-4 | `pos.brava` |
| [R-07-COV-CNV-MAPKEY-EXPRSTR](R-07-COV-CNV-MAPKEY-EXPRSTR/README.md) | R-07-LIT-9 | `pos.brava` |
| [R-07-COV-COLL-FILLENUM](R-07-COV-COLL-FILLENUM/README.md) | R-07-FILL-2 | `pos.brava` |
