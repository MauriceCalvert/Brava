# Brava diagnostic codes

Every diagnostic code the compiler reports, or has reported, with one
`### E_CODE` heading each. An entry gives the rule or rules in
`docs/spec/` that the code enforces, where it is defined or emitted, what
it means, and the shape of the message. Codes that the current compiler no
longer emits are marked as such and kept so that older fixtures and
reports stay readable. `brava-verify` reads the headings of this file to
check that every code a fixture expects is catalogued.

## Index

- [`E_ALLOCATION_IN_STEADY_STATE`](#e_allocation_in_steady_state)
- [`E_ANONYMOUS_RANGE`](#e_anonymous_range)
- [`E_ARGS_INDEX`](#e_args_index)
- [`E_ATTR`](#e_attr)
- [`E_CALLBACK_VALUES_UNDECLARED`](#e_callback_values_undeclared)
- [`E_MEMORY_REGION_UNDECLARED`](#e_memory_region_undeclared)
- [`E_CASE_CHOICE_NOT_MEMBER`](#e_case_choice_not_member)
- [`E_CASE_CHOICE_NOT_STATIC`](#e_case_choice_not_static)
- [`E_CASE_CHOICE_OVERLAP`](#e_case_choice_overlap)
- [`E_CASE_NONEXHAUSTIVE`](#e_case_nonexhaustive)
- [`E_CASE_OTHERS_FORBIDDEN`](#e_case_others_forbidden)
- [`E_CHANNEL_SCOPE`](#e_channel_scope)
- [`E_CHANNEL_SELF_RECEIVER`](#e_channel_self_receiver)
- [`E_CLASS_PRIVATE`](#e_class_private)
- [`E_COMPARE_CHAIN`](#e_compare_chain)
- [`E_COMPOUND_TARGET`](#e_compound_target)
- [`E_CONCAT_TYPE`](#e_concat_type)
- [`E_CONTRACT_MISSING`](#e_contract_missing)
- [`E_CONVERSION`](#e_conversion)
- [`E_CONVERSION_INEXACT`](#e_conversion_inexact)
- [`E_COUNT_ARITHMETIC`](#e_count_arithmetic)
- [`E_COUNT_STORAGE`](#e_count_storage)
- [`E_CTE_ALLOCATION_LIMIT`](#e_cte_allocation_limit)
- [`E_CTE_PANIC`](#e_cte_panic)
- [`E_CTE_STEP_LIMIT`](#e_cte_step_limit)
- [`E_CTE_UNSUPPORTED`](#e_cte_unsupported)
- [`E_DECIMAL_FRACTIONAL_EXPONENT`](#e_decimal_fractional_exponent)
- [`E_DELTA_BINARY_RESULT_PRECISION`](#e_delta_binary_result_precision)
- [`E_DELTA_NOT_POWER_OF_10`](#e_delta_not_power_of_10)
- [`E_DIMENSION_MISMATCH`](#e_dimension_mismatch)
- [`E_DISCARDED_RESULT`](#e_discarded_result)
- [`E_DIV_ZERO`](#e_div_zero)
- [`E_DUPLICATE_KEY`](#e_duplicate_key)
- [`E_EMPTY`](#e_empty)
- [`E_EXCEPT`](#e_except)
- [`E_EXIT_OUTSIDE_LOOP`](#e_exit_outside_loop)
- [`E_EXTERNAL_NOT_TOTAL`](#e_external_not_total)
- [`E_EXTERNAL_UNPROVIDED`](#e_external_unprovided)
- [`E_FIELD_WRITE`](#e_field_write)
- [`E_FLOAT_AS_KEY`](#e_float_as_key)
- [`E_FLOAT_CEILING`](#e_float_ceiling)
- [`E_FLOAT_EQUALITY`](#e_float_equality)
- [`E_FLOAT_NO_RANGE`](#e_float_no_range)
- [`E_FOR_NOT_ITERABLE`](#e_for_not_iterable)
- [`E_FSTR_GRAMMAR`](#e_fstr_grammar)
- [`E_FUNCTION_EFFECTS`](#e_function_effects)
- [`E_FUNCTION_FORM`](#e_function_form)
- [`E_FUNCTION_NO_CONTRACT`](#e_function_no_contract)
- [`E_GLYPH`](#e_glyph)
- [`E_GLYPH_NOT_MEMBER`](#e_glyph_not_member)
- [`E_GOTO_FORBIDDEN`](#e_goto_forbidden)
- [`E_GROUP_MISSING_FIELD`](#e_group_missing_field)
- [`E_HANDWRITTEN_OPERATOR`](#e_handwritten_operator)
- [`E_HARDWARE_IN_SIGNATURE`](#e_hardware_in_signature)
- [`E_IF_EXPR_MISSING_ELSE`](#e_if_expr_missing_else)
- [`E_IF_NOT_TOTAL`](#e_if_not_total)
- [`E_IMMUTABLE`](#e_immutable)
- [`E_IMPORT_CYCLE`](#e_import_cycle)
- [`E_INDEX`](#e_index)
- [`E_INHERITANCE`](#e_inheritance)
- [`E_INTEGER_CEILING`](#e_integer_ceiling)
- [`E_INTEGRAL_STORAGE`](#e_integral_storage)
- [`E_INTRINSIC_IMPURE_IN_PACKAGE`](#e_intrinsic_impure_in_package)
- [`E_INTRINSIC_RUNTIME_ONLY`](#e_intrinsic_runtime_only)
- [`E_INT_LITERAL_IN_REAL_CONTEXT`](#e_int_literal_in_real_context)
- [`E_KERNEL_CALL`](#e_kernel_call)
- [`E_KERNEL_LOOP`](#e_kernel_loop)
- [`E_KERNEL_NOT_STATIC`](#e_kernel_not_static)
- [`E_JSON_MAPPING`](#e_json_mapping)
- [`E_KERNEL_RECURSION`](#e_kernel_recursion)
- [`E_KERNEL_SIGNATURE`](#e_kernel_signature)
- [`E_KERNEL_TYPE`](#e_kernel_type)
- [`E_KERNEL_WIDTH`](#e_kernel_width)
- [`E_KERNEL_WORK`](#e_kernel_work)
- [`E_KEY_INCONSISTENT`](#e_key_inconsistent)
- [`E_KEY_NOT_ORDERED`](#e_key_not_ordered)
- [`E_LAYOUT`](#e_layout)
- [`E_LEX_CASE`](#e_lex_case)
- [`E_LEX_CHAR_LITERAL`](#e_lex_char_literal)
- [`E_LEX_ENCODING`](#e_lex_encoding)
- [`E_LEX_NUM_UNDERSCORE`](#e_lex_num_underscore)
- [`E_LEX_REMOVED_KEYWORD`](#e_lex_removed_keyword)
- [`E_LEX_RESERVED`](#e_lex_reserved)
- [`E_LITERAL_CHARACTER`](#e_literal_character)
- [`E_LITERAL_NFC`](#e_literal_nfc)
- [`E_LOWER`](#e_lower)
- [`E_MAIN`](#e_main)
- [`E_MANIFEST_IN_SOURCE`](#e_manifest_in_source)
- [`E_MANIFEST_NOT_FOUND`](#e_manifest_not_found)
- [`E_MAP_KEY_NOT_EQUATABLE`](#e_map_key_not_equatable)
- [`E_MULTILINE_INDENT`](#e_multiline_indent)
- [`E_MUTABLE_ESCAPE`](#e_mutable_escape)
- [`E_MUTABLE_LOAN_MISMATCH`](#e_mutable_loan_mismatch)
- [`E_MUTABLE_READ_AFTER_PANIC`](#e_mutable_read_after_panic)
- [`E_NAMED_NUMBER_INEXACT`](#e_named_number_inexact)
- [`E_NAMED_NUMBER_NON_NUMERIC`](#e_named_number_non_numeric)
- [`E_NAME_AMBIGUOUS`](#e_name_ambiguous)
- [`E_NAME_SINGLE_CHARACTER`](#e_name_single_character)
- [`E_NAME_SKELETON`](#e_name_skeleton)
- [`E_NEQ_OPERATOR`](#e_neq_operator)
- [`E_NEXT_OUTSIDE_LOOP`](#e_next_outside_loop)
- [`E_NONE_CONTEXT`](#e_none_context)
- [`E_OOM`](#e_oom)
- [`E_PACKAGE_AMBIGUOUS`](#e_package_ambiguous)
- [`E_PACKAGE_DIRECTORY_MISMATCH`](#e_package_directory_mismatch)
- [`E_PACKAGE_END_MISMATCH`](#e_package_end_mismatch)
- [`E_PACKAGE_FREE_DECL`](#e_package_free_decl)
- [`E_PACKAGE_NAME_MISMATCH`](#e_package_name_mismatch)
- [`E_PACKAGE_NO_ZONE`](#e_package_no_zone)
- [`E_PACKAGE_VARIABLE`](#e_package_variable)
- [`E_PANICS_CLAUSE`](#e_panics_clause)
- [`E_PANIC_SINK_ALLOCATES`](#e_panic_sink_allocates)
- [`E_PANIC_SINK_PANICS`](#e_panic_sink_panics)
- [`E_PANIC_SINK_UNRESOLVED`](#e_panic_sink_unresolved)
- [`E_PARAM_TYPE`](#e_param_type)
- [`E_PARSER_CYCLIC_RULE`](#e_parser_cyclic_rule)
- [`E_PARSER_RULE_IN_EXCEPT`](#e_parser_rule_in_except)
- [`E_PARSER_TOO_LARGE`](#e_parser_too_large)
- [`E_PARSER_UNPRODUCTIVE_RULE`](#e_parser_unproductive_rule)
- [`E_PIPELINE_ESCAPE`](#e_pipeline_escape)
- [`E_PIPELINE_SOURCE_MODIFIED`](#e_pipeline_source_modified)
- [`E_POINT_ARITHMETIC`](#e_point_arithmetic)
- [`E_POINT_MISMATCH`](#e_point_mismatch)
- [`E_POSITION_ESCAPE`](#e_position_escape)
- [`E_POSITION_STALE`](#e_position_stale)
- [`E_PRIVILEGED_INTRINSIC`](#e_privileged_intrinsic)
- [`E_PUBLIC_VARIABLE`](#e_public_variable)
- [`E_QUANTIFIER_NESTED`](#e_quantifier_nested)
- [`E_QUERY_FROM_BINDER`](#e_query_from_binder)
- [`E_QUERY_FUNC_PROJECTION`](#e_query_func_projection)
- [`E_RANGE`](#e_range)
- [`E_REAL_BOUND_NOT_REAL`](#e_real_bound_not_real)
- [`E_RECURSION`](#e_recursion)
- [`E_REDUNDANT_MATERIALISER`](#e_redundant_materialiser)
- [`E_REF_UNCHECKED`](#e_ref_unchecked)
- [`E_REGISTER_OUT_OF_REACH`](#e_register_out_of_reach)
- [`E_RELEASABLE_BRANCH`](#e_releasable_branch)
- [`E_RELEASABLE_SET`](#e_releasable_set)
- [`E_RELEASABLE_LEAK`](#e_releasable_leak)
- [`E_RELEASABLE_MOVED`](#e_releasable_moved)
- [`E_REQUIRE`](#e_require)
- [`E_ROOT_NOT_FOUND`](#e_root_not_found)
- [`E_GROUP_INVARIANT`](#e_group_invariant)
- [`E_IMAGE_IMPORT`](#e_image_import)
- [`E_SCALE_MISMATCH`](#e_scale_mismatch)
- [`E_MODULO_RANGE`](#e_modulo_range)
- [`E_MODULO_GRID`](#e_modulo_grid)
- [`E_MODULAR_DIRECTION`](#e_modular_direction)
- [`E_MODULAR_DIFFERENCE`](#e_modular_difference)
- [`E_MODULAR_ORDER`](#e_modular_order)
- [`E_CONTRACT_CONFLICT`](#e_contract_conflict)
- [`E_INSTANTIATION_UNBOUNDED`](#e_instantiation_unbounded)
- [`E_SELF_CONTAINMENT`](#e_self_containment)
- [`E_SEPARATE_GENERIC`](#e_separate_generic)
- [`E_SEPARATE_IMPORT`](#e_separate_import)
- [`E_SEPARATE_MISMATCH`](#e_separate_mismatch)
- [`E_SEPARATE_UNBOUND`](#e_separate_unbound)
- [`E_SHADOW`](#e_shadow)
- [`E_SOURCE_FILE_NAME`](#e_source_file_name)
- [`E_STACK_BOUND_EXCEEDED`](#e_stack_bound_exceeded)
- [`E_STEP_ON_COLLECTION`](#e_step_on_collection)
- [`E_STMT_LEADING_OP`](#e_stmt_leading_op)
- [`E_TYPE`](#e_type)
- [`E_TYPE_ALIAS`](#e_type_alias)
- [`E_UNION_INJECTION`](#e_union_injection)
- [`E_UNION_OP_INCOMPLETE`](#e_union_op_incomplete)
- [`E_UNION_OVERLAP`](#e_union_overlap)
- [`E_UNIT_CONVERSION`](#e_unit_conversion)
- [`E_UNIT_CONVERSION_IRRATIONAL`](#e_unit_conversion_irrational)
- [`E_UNIT_DECL`](#e_unit_decl)
- [`E_UNIT_EXPONENT`](#e_unit_exponent)
- [`E_UNIT_MISMATCH`](#e_unit_mismatch)
- [`E_UNIT_MISSING`](#e_unit_missing)
- [`E_UNIVERSAL_INTEGER_NAME`](#e_universal_integer_name)
- [`E_UNPROVEN`](#e_unproven)
- [`E_UNRESOLVED_IDENTIFIER`](#e_unresolved_identifier)
- [`E_UNRESOLVED_QUALIFIED_NAME`](#e_unresolved_qualified_name)
- [`E_USE_CASE`](#e_use_case)
- [`E_USE_FAILED`](#e_use_failed)
- [`E_USE_HARDWARE_OUTSIDE_GATEWAY`](#e_use_hardware_outside_gateway)
- [`E_USE_MEMORY_MISSING`](#e_use_memory_missing)
- [`E_USE_NOT_FOUND`](#e_use_not_found)
- [`E_USE_REDUNDANT`](#e_use_redundant)
- [`E_V21_CLASS`](#e_v21_class)
- [`E_V21_CONTRACT`](#e_v21_contract)
- [`E_V21_GATEWAY`](#e_v21_gateway)
- [`E_V21_GRAPH`](#e_v21_graph)
- [`E_V21_INLINE_ASM`](#e_v21_inline_asm)
- [`E_V21_MAP`](#e_v21_map)
- [`E_V21_MULTI_PACKAGE`](#e_v21_multi_package)
- [`E_V21_PARSE`](#e_v21_parse)
- [`E_V21_RANDOM`](#e_v21_random)
- [`E_V21_RECURSION`](#e_v21_recursion)
- [`E_V21_RELEASABLE`](#e_v21_releasable)
- [`E_V21_SET`](#e_v21_set)
- [`E_V21_TASK`](#e_v21_task)
- [`E_V21_TIME`](#e_v21_time)
- [`E_V21_TRY`](#e_v21_try)
- [`E_V21_YIELD`](#e_v21_yield)
- [`E_VISIBILITY_INTERNAL`](#e_visibility_internal)
- [`E_VISIBILITY_PRIVATE`](#e_visibility_private)
- [`E_VISIBILITY_PRIVATE_CROSS_FILE`](#e_visibility_private_cross_file)

## Codes

### E_ANONYMOUS_RANGE

- **Originating requirement.** R-02-NO_ANON-1 / §2.3.2
- **Originating file.** `llvm_compiler/check/rule_count.go` (ruleAnonymousRange) and `llvm_compiler/check/rules.go` (per-decl dispatch).
- **Meaning.** A storage slot (variable, parameter, field, function return) is declared with an anonymous range type expression (`0..N`). Storage positions require named bounded subtypes; structural equality on anonymous ranges would conflate distinct domains (Minute / Second, both 0..59). Declare `type Foo is A..B` and reference Foo.
- **Expected emission shape.** `E_ANONYMOUS_RANGE at <line>:<col>`

### E_ARGS_INDEX (superseded)

- **Status.** Superseded by the `IndexOutOfRange` panic group (§15.6). `Args.arg(i)` with an out-of-range `i` panics with `IndexOutOfRange`, like every other indexed collection.
- **Replacement.** See `IndexOutOfRange` (§15.6 panic catalogue).

### E_ATTR

- **Originating requirement.** R-02-ATTR-5, R-02-ATTR-6, R-02-ATTR-8, R-02-ATTR-10, R-02-COUNT-9, R-11-ENSURE-2, R-11-ENSURE-3
- **Originating file.** `docs/spec/02_types.md` §2.9, `docs/spec/11_functions.md` §11.1.4
- **Meaning.** An attribute query that is not defined for its target: `'first`, `'last`, `'range` or `'count` on `Integral`; `'count` on a real type or a String; `'name` or `'ordinal` on anything but a literal variant; `'code` on anything but a `code` enumeration. Also `f'result` outside the `ensure` of `f` itself, and `p'old` outside an `ensure` or on a parameter that is not `mutable`.
- **Expected emission shape.** `E_ATTR at <line>:<col>`

### E_CASE_CHOICE_NOT_MEMBER

- **Originating requirement.** R-10-CASE-5, R-15-TRY-4
- **Originating file.** `docs/spec/10_statements.md` §10.2
- **Meaning.** A `when` choice names something that is not a member of the case subject's type: a
  type outside the union (or the narrowed union), a literal of another enumeration, or, in a `try` /
  `with … when panic` handler, a group outside the inferred union of `e` — always so for a
  logic-class or fatal-class group (`RangeOverflow`, `KillTimeout`, `ForeignFault`). The arm could
  never match. On a discrete subject (integer range, enumeration, `CodePoint`, a subset)
  also a value choice outside the subject's values, a range choice with a bound outside
  them, or an empty range.
- **Expected emission shape.** `E_CASE_CHOICE_NOT_MEMBER at <line>:<col>` (the choice)

### E_CASE_CHOICE_NOT_STATIC

- **Originating requirement.** R-10-CASE-7
- **Originating file.** `docs/spec/10_statements.md` §10.2
- **Meaning.** A value choice, or a bound of a range choice, of a `case` over a discrete subject is
  not a compile-time value (a variable, a parameter, a call), so coverage and overlap could not be
  decided at compile time.
- **Expected emission shape.** `E_CASE_CHOICE_NOT_STATIC at <line>:<col>` (the choice)

### E_CASE_CHOICE_OVERLAP

- **Originating requirement.** R-10-CASE-6
- **Originating file.** `docs/spec/10_statements.md` §10.2
- **Meaning.** A choice covers a value (or union member) that an earlier choice of the same `case`
  already covers, or a `when others` covers no value because the choices cover every value of the
  subject (outside `try` / `with … when panic` handlers).
- **Expected emission shape.** `E_CASE_CHOICE_OVERLAP at <line>:<col>` (the choice, or the `when
  others` arm)

### E_CASE_NONEXHAUSTIVE

- **Originating requirement.** R-02-ENUM-4, R-05-DISPATCH-2, R-10-CASE-1, R-15-TRY-3
- **Originating file.** `docs/spec/10_statements.md` §10.2
- **Meaning.** A `case` does not cover every value of its subject: an enumeration variant or union member is missing, or a discrete range is not covered and there is no `when others` where one is permitted.
- **Expected emission shape.** `E_CASE_NONEXHAUSTIVE at <line>:<col>`

### E_CASE_OTHERS_FORBIDDEN

- **Originating requirement.** R-02-ENUM-3, R-05-DISPATCH-4
- **Originating file.** `docs/spec/02_types.md` §2.5, `docs/spec/05_union_types.md` §5.4
- **Meaning.** `when others` in a `case` over an enumeration or a union type, where every variant must be listed explicitly (a `code` enumeration is the exception).
- **Expected emission shape.** `E_CASE_OTHERS_FORBIDDEN at <line>:<col>`

### E_CHANNEL_SCOPE

- **Originating requirement.** R-13-SCOPE-6
- **Originating file.** `docs/spec/13_concurrency.md` §13.2.1
- **Meaning.** The two ends of a Core channel are given to tasks of different scopes (by `start` /
  `detach` argument or `panic_to`, or an end sent through a channel held in another scope). Decided
  per function by name; ends passed on through a helper are not followed.
- **Expected emission shape.** `E_CHANNEL_SCOPE at <line>:<col>` (the end given to the second scope)

### E_CHANNEL_SELF_RECEIVER

- **Originating requirement.** R-13-CLIFE-6
- **Originating file.** `docs/spec/13_concurrency.md` §13.8.4
- **Meaning.** A `channel()` whose element type lies on a cycle of the relation T → U, "a value
  of T can hold a `Receiver(U)` as a component" (through fields, union variants and members, `@`,
  and List / Set / Map elements, keys and values; a channel end ends the walk, and a `Sender` adds
  no edge). Such a channel could buffer its own receive end and never be reclaimed. In a generic
  function, reported at the call that fixes the element type.
- **Expected emission shape.** `E_CHANNEL_SELF_RECEIVER at <line>:<col>` (the `channel()` call, or
  the generic call)

### E_CLASS_PRIVATE

- **Originating requirement.** R-07-HIDE-1, R-07-CTOR-2
- **Originating file.** `docs/spec/07_classes.md` §7.3
- **Meaning.** Access to a class's private member from outside the class body, or a field assignment outside a constructor body.
- **Expected emission shape.** `E_CLASS_PRIVATE at <line>:<col>`

### E_COMPARE_CHAIN

- **Originating requirement.** R-01-OP_CHAIN-1
- **Originating file.** `docs/spec/01_lexical.md` §1.5.4
- **Meaning.** A chained comparison such as `a < b < c`. Comparisons do not chain; write `a < b and b < c`.
- **Expected emission shape.** `E_COMPARE_CHAIN at <line>:<col>`

### E_CONCAT_TYPE

- **Originating requirement.** R-03-CLASS-5, R-03-CONCAT-1
- **Originating file.** `docs/spec/03_strings.md`
- **Meaning.** `&` between a `String` and an operand that is neither a `String` nor a `CodePoint`, for example `"n = " & 5`. Format the value with an f-string instead.
- **Expected emission shape.** `E_CONCAT_TYPE at <line>:<col>`

### E_CONTRACT_MISSING

- **Originating requirement.** R-02-ENUM-5, R-04-CONTRACT-10, R-05-CONTRACT-2, R-06-RETRO-1, R-07-STRUCT-3, R-07-PARAM-3
- **Originating file.** `docs/spec/06_contracts.md`, `docs/spec/07_classes.md`
- **Meaning.** A type is used where a contract is required but does not satisfy it: a class that lists a contract but lacks one of its functions or has one with the wrong signature, a type argument that does not satisfy its parameter's contract, `<` on an enumeration not declared `Comparable`, or `==` on a group that does not list `Equatable`.
- **Expected emission shape.** `E_CONTRACT_MISSING at <line>:<col>`

### E_CONVERSION

- **Originating requirement.** R-02-CONV-4, R-02-CONV-6, R-02-FLOAT-4, R-02-FLOAT-DELTA-CONV-2
- **Originating file.** `docs/spec/02_types.md` §2.10
- **Meaning.** A conversion that the language does not define: between two distinct enumeration types, directly between a `delta` and a `digits` type, or `String(42)` (a String literal of code points, never a conversion).
- **Expected emission shape.** `E_CONVERSION at <line>:<col>`

### E_COUNT_STORAGE

- **Status.** Retired. `Integral` (formerly `Count`) is not nameable as a storage type in user code; `E_UNIVERSAL_INTEGER_NAME` covers that case. Not emitted by the current compiler.
- **Originating requirement.** R-02-COUNT-4
- **Meaning.** Formerly: a storage slot (variable, parameter, field, function return type) declared with type `Count` instead of a named bounded subtype.
- **Expected emission shape.** `E_COUNT_STORAGE at <line>:<col>`

### E_COUNT_ARITHMETIC

- **Status.** Retired with R-02-COUNT-6: arithmetic on `Integral`
  (formerly `Count`) is exact (R-02-COUNT-12). The compiler no longer emits it.
- **Originating requirement.** R-02-COUNT-6
- **Originating file.** `docs/spec/02_types.md` §2.2
- **Meaning.** Arithmetic on `Count` is forbidden; convert each operand to a named bounded subtype first. Replaces the older `E_TYPE` emission at this site.
- **Expected emission shape.** `E_COUNT_ARITHMETIC at <line>:<col>`

### E_DELTA_NOT_POWER_OF_10

- **Originating requirement.** R-02-DELTA-1 / §2.4
- **Originating file.** `llvm_compiler/parse/parse_decl.go` (`parseDeltaConstant`).
- **Meaning.** The constant `D` in a `delta D a..b` type declaration must be a real literal of the form `10^-K` for a non-negative integer K — equivalently, a clean power of ten. Arbitrary-D Ada-style fixed-point (e.g. `delta 0.05`, `delta 1/3`) is not supported.
- **Expected emission shape.** `E_DELTA_NOT_POWER_OF_10 at <line>:<col>`

### E_DIV_ZERO

- **Status.** Not emitted by the current compiler; kept so that older fixtures and reports remain readable.
- **Meaning.** Formerly: integer or exact-decimal division by zero at run time. Division by zero is now the `DivisionByZero` logic panic, which the prover must show cannot occur (`E_UNPROVEN` otherwise).
- **Expected emission shape.** `E_DIV_ZERO at <line>:<col>`

### E_EXIT_OUTSIDE_LOOP

- **Originating requirement.** R-10-EXIT-2 / §10.3.2
- **Originating file.** `llvm_compiler/check/rules_stmt.go`.
- **Meaning.** An `exit` or `exit when` appears outside every loop of its
  function (a nested function's body starts outside any loop).
- **Expected emission shape.** `E_EXIT_OUTSIDE_LOOP at <line>:<col>`

### E_NEXT_OUTSIDE_LOOP

- **Originating requirement.** R-10-NEXT-3 / §10.3.3
- **Originating file.** `llvm_compiler/check/rules_stmt.go`.
- **Meaning.** A `next` or `next when` appears outside every loop of its
  function.
- **Expected emission shape.** `E_NEXT_OUTSIDE_LOOP at <line>:<col>`

### E_EMPTY

- **Status.** Retired from the specification: `Io.read_char` returns `@CodePoint`, `NONE` at end of input (R-17-IO-4), and an access to an empty collection is a proof obligation (`E_UNPROVEN`). The runtime still raises `E_EMPTY` in one place.
- **Originating requirement.** R-17-IO-4 / §17.10
- **Originating file.** `docs/spec/library/io.md` §17.10.
- **Meaning.** `read_char` was called at end of input, where no character is available.
- **Expected emission shape.** `E_EMPTY at <line>:<col>`

### E_FLOAT_AS_KEY

- **Originating requirement.** R-02-FLOAT-3
- **Originating file.** `docs/spec/02_types.md` §2.4.2; emission in `llvm_compiler/check/rule_approx_map_key.go`.
- **Meaning.** An IEEE-float real type (`digits N`) cannot be used as a `Map` key or `Set` element — float values have no canonical equality. Replaces the older `E_TYPE` emission at this site. (Renamed from `E_APPROX_AS_KEY` at the decimal/i128 M0 close.)
- **Expected emission shape.** `E_FLOAT_AS_KEY at <line>:<col>`

### E_FLOAT_EQUALITY

- **Originating requirement.** R-02-FLOAT-2, R-01-OP_FLOAT_EQ-1
- **Originating file.** `docs/spec/02_types.md` §2.4.2 and `docs/spec/01_lexical.md` §1.5.4; emission in `llvm_compiler/check/rule_approx.go`.
- **Meaning.** `==` and `<>` on an IEEE-float real type are compile errors; compare via an explicit tolerance. (Renamed from `E_APPROX_EQUALITY` at the decimal/i128 M0 close.)
- **Expected emission shape.** `E_FLOAT_EQUALITY at <line>:<col>`

### E_FLOAT_NO_RANGE

- **Originating requirement.** R-02-FLOAT-RANGE
- **Originating file.** `docs/spec/02_types.md` §2.4.2; emission in `llvm_compiler/parse/parse_decl.go` (`parseFloatBody`).
- **Meaning.** The range clause is mandatory on every IEEE-float type; a bare `digits N` without `LOW..HIGH` bounds is a compile error. Float types are real-valued — a type that admits ±∞ as a value is not a useful refinement of the IEEE bit pattern and defeats the language's guarantee that every stored value sits within a declared domain. (Renamed from `E_APPROX_NO_RANGE` at the decimal/i128 M0 close.)
- **Expected emission shape.** `E_FLOAT_NO_RANGE at <line>:<col>`

### E_FOR_NOT_ITERABLE

- **Originating requirement.** R-10-LOOP-2
- **Originating file.** `docs/spec/10_statements.md` §10.3
- **Meaning.** The right-hand side of `for` is not iterable; only ranges and `Iterable` values may drive a `for` loop. Replaces the older `E_TYPE` emission at this site.
- **Expected emission shape.** `E_FOR_NOT_ITERABLE at <line>:<col>`

### E_FSTR_GRAMMAR

- **Originating requirement.** R-03-FSTR_GRAM-2, R-03-FSTR-3
- **Originating file.** `docs/spec/03_strings.md` §3.4
- **Meaning.** A construct that is not allowed inside an f-string interpolation `{...}`: control flow, a nested f-string, an assignment or any statement form; or a format specifier such as `{x:.2}`.
- **Expected emission shape.** `E_FSTR_GRAMMAR at <line>:<col>`

### E_FUNCTION_EFFECTS

- **Originating requirement.** R-11-FNTYPE-2
- **Originating file.** `docs/spec/11_functions.md` §11.7.1 (not yet emitted).
- **Meaning.** A function value is created (a function named where a function type is
  expected, or a value of one function type passed where another is expected) whose
  purity or panic set does not fit the expected function type: an impure function
  where the type omits `impure`, or a catchable panic the type's `panics` clause
  neither lists nor covers with `panics any`.
- **Expected emission shape.** `E_FUNCTION_EFFECTS at <line>:<col>`

### E_FUNCTION_FORM

- **Originating requirement.** R-11-SYN-1, R-11-RET-6, R-11-NODEFAULT-1, R-11-RETPATH-1, R-07-CTOR-1, R-07-STRUCT-6
- **Originating file.** `docs/spec/11_functions.md` §11.1, `docs/spec/07_classes.md`
- **Meaning.** A function, constructor or class whose form is wrong: a missing `is`, `return T` or `end name`, an `end` name that does not repeat the declared name, parentheses around multiple return values, a parameter default, a path that reaches the end of a function with a return type without a `return` or `panic`, or class zones out of order.
- **Expected emission shape.** `E_FUNCTION_FORM at <line>:<col>`

### E_FUNCTION_NO_CONTRACT

- **Originating requirement.** R-11-CONTRACT-1 / §11.1
- **Originating file.** `llvm_compiler/check/rule_count.go` (ruleFunctionContract + fileInBravaEnvironment) and `llvm_compiler/check/rules.go` (FunctionDecl dispatch).
- **Meaning.** A function defined in a shipped Brava environment path lacks any `require` or `ensure` clause. Add `require none` and `ensure none` after the signature (one line each, before `is`). User-program scripts outside the shipped paths are exempt. The runtime-package carve-out (`inRuntimePackage()`) also skips this check.
- **Expected emission shape.** `E_FUNCTION_NO_CONTRACT at <line>:<col>`

### E_GOTO_FORBIDDEN

- **Originating requirement.** R-10-GOTO-1
- **Originating file.** `docs/spec/10_statements.md`
- **Meaning.** The reserved word `goto`, wherever it appears. Brava has no goto statement.
- **Expected emission shape.** `E_GOTO_FORBIDDEN at <line>:<col>`

### E_GROUP_MISSING_FIELD

- **Originating requirement.** R-04-DEF-3, R-04-OPT_NONE-1, R-07-CTOR-3, R-14-MANIFEST-15
- **Originating file.** `docs/spec/04_groups.md`
- **Meaning.** A group construction that omits a member with no declared default (an `@T` member included, unless it is declared `= NONE`), or a constructor body that leaves a field unassigned.
- **Expected emission shape.** `E_GROUP_MISSING_FIELD at <line>:<col>`

### E_IF_EXPR_MISSING_ELSE

- **Status.** Not emitted by the current compiler; kept so that older fixtures and reports remain readable.
- **Meaning.** Formerly: an `if` in expression position without an `else`. `if` is now a statement only (R-10-IF-2), so an `if` in expression position is `E_TYPE`.
- **Expected emission shape.** `E_IF_EXPR_MISSING_ELSE at <line>:<col>`

### E_INDEX

- **Originating requirement.** R-09-IDX-1
- **Originating file.** `docs/spec/09_expressions.md` §9.5.1
- **Meaning.** A `[]` index that is not a single position or key, such as a Range or another Iterable (`items[2..8]`, `name[2..4]`). `[]` returns exactly one element; use `slice` or `.at` for several.
- **Expected emission shape.** `E_INDEX at <line>:<col>`

### E_INHERITANCE

- **Originating requirement.** R-07-DEF-2
- **Originating file.** `docs/spec/07_classes.md`
- **Meaning.** A class declaration that names another class as a base. There is no class inheritance.
- **Expected emission shape.** `E_INHERITANCE at <line>:<col>`

### E_INTRINSIC_IMPURE_IN_PACKAGE

- **Originating requirement.** R-16-INTR-PURE-2, R-16-INTR-14 / §16.9.9
- **Originating file.** `docs/spec/16_gateways.md` (R-16-INTR-PURE-2, R-16-INTR-14).
- **Meaning.** An `is intrinsic` binding inside a *package* names an intrinsic that is not on Brava's normative allowlist (R-16-INTR-PURE-1: ctpop, bswap, ctlz/cttz, rotations, checked-overflow arithmetic, sqrt, fabs, fma, `brava.simd.*`), whatever LLVM's attributes say; in particular any target-specific intrinsic (`llvm.x86.*`, `llvm.aarch64.*`, ...). The impure families (control-register, interrupt, cache, barrier, atomic) remain gateway-only.
- **Expected emission shape.** `E_INTRINSIC_IMPURE_IN_PACKAGE at <line>:<col>`

### E_INTRINSIC_RUNTIME_ONLY

- **Originating requirement.** R-16-INTR-16 / §16.9.7
- **Originating file.** `docs/spec/16_gateways.md` (R-16-INTR-16).
- **Meaning.** An `is intrinsic` binding outside the language runtime (package `Runtime`) names one of the runtime-only intrinsics: the static block (`brava.static_block`) or an atomic (`brava.atomic_add`, `brava.atomic_load`, `brava.atomic_store`, `brava.cmpxchg`, `brava.fence`). Rejected in a package and in a gateway alike.
- **Expected emission shape.** `E_INTRINSIC_RUNTIME_ONLY at <line>:<col>`

### E_LEX_CASE

- **Originating requirement.** R-01-IDENT_CASE-7, R-01-IDENT_CASE-8, R-01-IDENT_CASE-13, R-01-UNDERSCORE-1
- **Originating file.** `docs/spec/01_lexical.md` §1.1
- **Meaning.** A name whose spelling fits no naming category: a lowercase initial followed by an uppercase letter (`myVector`), or a type-category spelling with an underscore (`Half_way_point`); a name with no lowercase letter in a type, package, contract or variant position; a doubled, leading or trailing underscore in a variable, function or constant name; or a word in a type-parameter list, where only a single capital letter is allowed (`class List(Element)`). The checker does not yet report the last three cases.
- **Expected emission shape.** `E_LEX_CASE at <line>:<col>`

### E_LEX_CHAR_LITERAL

- **Originating requirement.** R-01-CHAR_STR-5
- **Meaning.** a `'C'` character literal. Brava has none: the single quote is only the attribute tick; a one-glyph literal is `"C"`, typed by context.
- **Expected emission shape.** `E_LEX_CHAR_LITERAL at <line>:<col>`

### E_LEX_ENCODING

- **Status.** Not emitted by the current compiler; kept so that older fixtures and reports remain readable.
- **Meaning.** A source file whose bytes are not valid UTF-8.
- **Expected emission shape.** `E_LEX_ENCODING at <line>:<col>`

### E_LEX_NUM_UNDERSCORE

- **Originating requirement.** R-01-NUMLIT_GROUP-2, R-01-NUMLIT_DEC-2, R-01-NUMLIT_DEC-3, R-01-NUMLIT_DEC-4, R-01-NUMLIT_HEX-3, R-01-NUMLIT_HEX-4
- **Originating file.** `docs/spec/01_lexical.md` §1.3
- **Meaning.** A numeric literal whose underscore grouping does not follow the base-aware rule: a non-leftmost group of the wrong length (three digits in decimal, four in hexadecimal), consecutive underscores, or a leading or trailing underscore (`0x_FF` included).
- **Expected emission shape.** `E_LEX_NUM_UNDERSCORE at <line>:<col>`

### E_LEX_REMOVED_KEYWORD

- **Originating file.** `llvm_compiler/scan/scanner.go` (scanIdent) and `llvm_compiler/scan/token.go` (`removedKeywords` table).
- **Meaning.** An identifier matches a word that was a Brava keyword in a prior version and has been excised per F.b: `band`, `bor`, `bxor`, `bnot`, `shl`, `shr`, `mod`, `div`, `rem`, `spawn`, `subtype`, `range`, `derives`, `implements`, `begin`, `loop`, `do`, `then`. The token is still produced (so the parser does not crash on legacy code) but the diagnostic surfaces the removal so the source can be migrated to the replacement form (Bits.bit_*, Math.quotient/remainder, Task.start, named subtypes, etc.).
- **Expected emission shape.** `E_LEX_REMOVED_KEYWORD at <line>:<col>`

### E_NEQ_OPERATOR

- **Originating requirement.** R-01-NEQ-1
- **Originating file.** `docs/spec/01_lexical.md` §1.5.1.
- **Meaning.** The Ada/C-style `/=` was written, in an expression or as a statement; inequality
  is `<>`, and there is no divide-assign.
- **Expected emission shape.** `E_NEQ_OPERATOR at <line>:<col>`

### E_LEX_RESERVED

- **Originating requirement.** R-01-RESERVED-2, R-01-DISCARD-5, R-11-NOLAMBDA-1
- **Originating file.** `docs/spec/01_lexical.md` §1.6
- **Meaning.** A reserved word used as an identifier; `_` read in an expression position; or `function` written inline as if it were an anonymous function.
- **Expected emission shape.** `E_LEX_RESERVED at <line>:<col>`

### E_MAIN

- **Originating requirement.** R-14-MAIN-1
- **Originating file.** `docs/spec/14_program.md`
- **Meaning.** The program has no `main`, or `main` takes parameters or returns something other than nothing or an `ExitCode`.
- **Expected emission shape.** `E_MAIN at <line>:<col>`

### E_MAP_KEY_NOT_EQUATABLE

- **Originating requirement.** R-07-COLL-MAP-KEY-EQUATABLE
- **Originating file.** `docs/spec/07_classes.md` §7.8
- **Meaning.** A `Map(K, V)` type-parameter binding rejects `K` types that do not satisfy `Equatable`. Approximate-real types are the canonical case (no canonical equality, per §6.4). Targeted variant of the generic contract-mismatch diagnostic so the Map-key constraint is surfaced at the construction site.
- **Expected emission shape.** `E_MAP_KEY_NOT_EQUATABLE at <line>:<col>`

### E_MULTILINE_INDENT

- **Originating requirement.** R-03-MULTI-5
- **Originating file.** `docs/spec/03_strings.md` §3.5
- **Meaning.** A content line of a triple-quoted string indented less than the baseline set by the closing `"""`.
- **Expected emission shape.** `E_MULTILINE_INDENT at <line>:<col>`

### E_NAME_AMBIGUOUS

- **Originating requirement.** R-01-NUMLIT_TYPE-4, R-02-ENUM-6, R-02-GLYPH-5, R-05-BARE-2, R-06-COMPOSE-2, R-11-OVERLOAD-2, R-12-COLL-1, R-17-PARSE-18
- **Originating file.** `docs/spec/12_packages.md`, `docs/spec/11_functions.md` §11.9
- **Meaning.** A name or literal that resolves to more than one declaration: a bare name that two imported packages export, an overloaded call with more than one best match, a bare enumeration literal or variant name declared by two visible types, or a literal whose context admits more than one type. The qualified form (`P.name`, `Colour.Red`, `CodePoint("a")`) resolves it. Also a duplicate capture name in a compile-time-evaluable parser; a parser built at run time reports that as `Err(ParseBuildError)` instead.
- **Expected emission shape.** `E_NAME_AMBIGUOUS at <line>:<col>`

### E_NONE_CONTEXT

- **Originating requirement.** R-08-NONE-2
- **Originating file.** `docs/spec/08_references.md`
- **Meaning.** `NONE` where the expected type is not an optional reference `@T`.
- **Expected emission shape.** `E_NONE_CONTEXT at <line>:<col>`

### E_OOM

- **Status.** Not emitted by the current compiler; kept so that older fixtures and reports remain readable.
- **Meaning.** Formerly: an allocation failed. Running out of memory is now the `AllocationFailure` panic (§15.6).
- **Expected emission shape.** `E_OOM at <line>:<col>`

### E_PACKAGE_AMBIGUOUS

- **Originating requirement.** R-12-DISK-9, R-12-DISK-10, R-14-MANIFEST-18, R-12-DISK-6, R-12-DISK-2
- **Originating file.** `docs/spec/12_packages.md` §12.11.7
- **Meaning.** One package name has two places: the same package name
  (or, for sealing, any package under the same top-level segment)
  supplied by two roots of the build, naming both roots; or a root
  lying inside another root. (Two sibling packages differing only in
  case are now `E_NAME_SKELETON`, R-01-SKELETON-3.)
- **Expected emission shape.** `E_PACKAGE_AMBIGUOUS at <line>:<col>`

### E_PACKAGE_DIRECTORY_MISMATCH

- **Originating requirement.** R-12-HIER-4, R-12-MULTIFILE-3, R-12-DISK-8
- **Originating file.** `docs/spec/12_packages.md` §12.6, §12.11.1
- **Meaning.** A file's declared package name disagrees with its on-disk
  placement: a file under `A/B/` whose package header is not exactly
  `A.B` (case included), or a package file placed directly in a root.
- **Expected emission shape.** `E_PACKAGE_DIRECTORY_MISMATCH at <line>:<col>`

### E_PACKAGE_END_MISMATCH

- **Originating requirement.** R-12-FILE-2
- **Originating file.** `docs/spec/12_packages.md` §12.11.8
- **Meaning.** The closing `end Name` of a `package_decl` does not repeat the package name declared at the header.
- **Expected emission shape.** `E_PACKAGE_END_MISMATCH at <line>:<col>`

### E_PACKAGE_FREE_DECL

- **Originating requirement.** R-12-FILE-1
- **Originating file.** `docs/spec/12_packages.md` §12.11.8
- **Meaning.** A package source file contains a free top-level declaration outside the `package_decl` envelope. Program entry-point files (containing `function main`) are exempt.
- **Expected emission shape.** `E_PACKAGE_FREE_DECL at <line>:<col>`

### E_PACKAGE_NAME_MISMATCH

- **Originating requirement.** R-12-MULTIFILE-2
- **Originating file.** `docs/spec/12_packages.md` §12.11.1
- **Meaning.** Two sibling `.brava` files in the same package directory declare different package names.
- **Expected emission shape.** `E_PACKAGE_NAME_MISMATCH at <line>:<col>`

### E_PACKAGE_NO_ZONE

- **Originating requirement.** R-12-FILE-3
- **Originating file.** `docs/spec/12_packages.md` §12.11.8
- **Meaning.** A declaration inside a `package_decl` appears outside any of the three zones (`public`, `internal`, `private`). `use` clauses are exempt.
- **Expected emission shape.** `E_PACKAGE_NO_ZONE at <line>:<col>`

### E_PARAM_TYPE

- **Status.** Not emitted by the current compiler; kept so that older fixtures and reports remain readable.
- **Meaning.** Formerly: a parameter declared without a type annotation.
- **Expected emission shape.** `E_PARAM_TYPE at <line>:<col>`

### E_PACKAGE_VARIABLE

- **Originating requirement.** R-12-PUBCONT-2
- **Originating file.** `docs/spec/12_packages.md` §12.3
- **Meaning.** A package-level variable in any zone (`public`, `internal`
  or `private`): a package declares constants only, evaluated at compile
  time. Hold long-lived state in a task and reach it through a channel.
- **Expected emission shape.** `E_PACKAGE_VARIABLE at <line>:<col>`

### E_PUBLIC_VARIABLE

- **Status.** Superseded by `E_PACKAGE_VARIABLE`; the compiler still emits this name.
- **Meaning.** Former name of `E_PACKAGE_VARIABLE`, emitted only for the
  `public` and `internal` zones.
- **Expected emission shape.** `E_PUBLIC_VARIABLE at <line>:<col>`

### E_RANGE

- **Originating requirement.** R-07-LIT-5, R-10-STEP-3
- **Originating file.** `docs/spec/07_classes.md`, `docs/spec/10_statements.md`
- **Meaning.** A compile-time value outside the range of its target type, for example a literal key outside a map's key type, or a constant loop step of zero.
- **Expected emission shape.** `E_RANGE at <line>:<col>`

### E_RECURSION

- **Originating requirement.** R-11-RECUR-2, R-12-CONST-3, R-12-CONST-4
- **Originating file.** `docs/spec/11_functions.md`, `docs/spec/12_packages.md` §12.9
- **Meaning.** A forbidden cycle: a call-graph cycle reachable from the steady state or a task body under the certified no-allocation profile (§14.5), or a circular dependency between package constants, within one package or across packages.
- **Expected emission shape.** `E_RECURSION at <line>:<col>`

### E_REF_UNCHECKED

- **Originating requirement.** R-08-CHECK-2, R-08-CHECK-5, R-08-CHECK-7
- **Originating file.** `docs/spec/08_references.md`
- **Meaning.** An access to an `@T` value that no `?` check guards, including an access after an assignment that ended the narrowing.
- **Expected emission shape.** `E_REF_UNCHECKED at <line>:<col>`

### E_RELEASABLE_LEAK

- **Originating requirement.** R-15-WITH-3, R-15-WITH-8, R-15-WITH-11, R-15-WITH-17, R-15-PANIC-5, R-12-CONST-9
- **Originating file.** `docs/spec/15_panic.md` §15.4.1
- **Meaning.** A `Releasable` value without a legal owner: held by a plain or `mutable` local, a group member,
  a channel, a package constant or a panic payload; stored, returned or moved by a borrowing
  callee; two acquisitions in transit at once (`stereo(open_camera("A"),
  open_camera("B"))`); or a class `release` that leaves a Releasable member
  unreleased.
- **Expected emission shape.** `E_RELEASABLE_LEAK at <line>:<col>`

### E_RELEASABLE_MOVED

- **Originating requirement.** R-15-WITH-4 / -18 / -19, R-11-NEST-8
- **Originating file.** `docs/spec/15_panic.md` §15.4.1–§15.4.2 (not yet
  emitted).
- **Meaning.** Use of a `Releasable` binding after it was moved — into a
  constructor, into a collection, by `return`, into `release(x)`, or as the
  template of a constructor with template — including a second `release` of
  the same class member; a move of a `with` binding captured by a nested
  function inside that function, or a use of the nested function after the
  enclosing function moved the binding.
- **Expected emission shape.** `E_RELEASABLE_MOVED at <line>:<col>`

### E_RELEASABLE_BRANCH

- **Originating requirement.** R-15-WITH-21
- **Originating file.** `docs/spec/15_panic.md` §15.4.1 (not yet emitted).
- **Meaning.** Control paths merge with an owning `Releasable` binding moved
  on some paths and not on others; the `with` could not know statically what
  to release.
- **Expected emission shape.** `E_RELEASABLE_BRANCH at <line>:<col>`

### E_RELEASABLE_SET

- **Originating requirement.** R-15-WITH-25
- **Originating file.** `docs/spec/15_panic.md` §15.4.3.
- **Meaning.** A `Set(T)` is written or constructed whose element type `T`
  is `Releasable` (or holds a `Releasable` component). A set orders and
  identifies its elements by value (R-07-COLL-4); a handle is identified by
  itself, so handles are collected in a `List` or as `Map` values.
- **Expected emission shape.** `E_RELEASABLE_SET at <line>:<col>`

### E_REQUIRE

- **Status.** Not emitted by the current compiler; kept so that older fixtures and reports remain readable.
- **Meaning.** Formerly: a precondition that failed at run time. A precondition is now a proof obligation at each call site (`E_UNPROVEN` when it cannot be proven).
- **Expected emission shape.** `E_REQUIRE at <line>:<col>`

### E_SEPARATE_IMPORT

- **Originating requirement.** R-12-IMPL-4 / §12.14
- **Originating file.** `docs/spec/12_packages.md` (R-12-IMPL-4).
- **Meaning.** A `use` clause names a provider unit (a unit carrying `implements P`). Providers are bindable but not independently importable; application code only ever `use`s the pure consumer package.
- **Expected emission shape.** `E_SEPARATE_IMPORT at <line>:<col>`

### E_SEPARATE_MISMATCH

- **Originating requirement.** R-12-IMPL-3 / §12.14
- **Originating file.** `docs/spec/12_packages.md` (R-12-IMPL-3).
- **Meaning.** A provider's public surface does not match the consumer's `is separate` set: either a provider function whose name matches a separate slot differs in parameter type, return type, or contract clause, or the provider exports a public function corresponding to no separate slot. The provider surface must be exactly the consumer's separate set.
- **Expected emission shape.** `E_SEPARATE_MISMATCH at <line>:<col>`

### E_SEPARATE_UNBOUND

- **Originating requirement.** R-12-IMPL-2 / §12.14
- **Originating file.** `docs/spec/12_packages.md` (R-12-IMPL-2).
- **Meaning.** An `is separate` slot in the consumer package has no matching public function in the bound provider, or the consumer has separate slots and no provider is bound for the current build. Every separate slot must be filled by the build-selected provider.
- **Expected emission shape.** `E_SEPARATE_UNBOUND at <line>:<col>`

### E_SHADOW

- **Originating requirement.** R-11-SHADOW-1, R-11-SHADOW-2, R-07-STRUCT-9, R-12-MULTIFILE-12
- **Originating file.** `docs/spec/11_functions.md`, `docs/spec/12_packages.md`
- **Meaning.** A local reuses a name already visible in an enclosing scope;
  a private class function has the same name and parameter types as a visible function;
  a package's `private` declaration reuses the spelling of a
  `public` or `internal` name of the same package; or a
  `type` parameter re-introduces a type-parameter letter that the
  enclosing generic class, group or type lists. The checker does not yet
  report the last two cases.
- **Expected emission shape.** `E_SHADOW at <line>:<col>`

### E_STEP_ON_COLLECTION

- **Originating requirement.** R-10-STEP-5
- **Originating file.** `docs/spec/10_statements.md` §10.3.1
- **Meaning.** The `step` clause is valid only on discrete ranges; using it on a collection iter is a type error. Replaces the older `E_TYPE` emission at this site.
- **Expected emission shape.** `E_STEP_ON_COLLECTION at <line>:<col>`

### E_STMT_LEADING_OP

- **Originating requirement.** R-01-STMT_BOUND-4
- **Originating file.** `docs/spec/01_lexical.md` §1.8
- **Meaning.** A continuation operator must end the previous line, not start the next one. Replaces the older `E_TYPE` emission at this site.
- **Expected emission shape.** `E_STMT_LEADING_OP at <line>:<col>`

### E_TYPE

- **Originating requirement.** R-01-OP_BOOL-4, R-02-ARITH-2, R-02-CODE-4, R-04-TEMPLATE-2, R-09-IDX-8, R-09-PREC-4, R-11-TYPEPARAM-4, R-02-POS-1, R-02-POS-2, R-11-POSPARAM-1
- **Originating file.** `docs/spec/02_types.md` and the chapters that cite it
- **Meaning.** An operand, argument or initialiser of the wrong type where no more specific code applies: for example `/` on integer operands, arithmetic on an enumeration, a non-Boolean operand of `and`, an `Iterable(T)` assigned to a scalar, or a value bound to a type it does not convert to implicitly. Also a generic body that type-checks only by fixing a type parameter to a particular type, or that uses an operation its contract does not provide; a `Position(…)` whose argument is not a parameter or local of a `List` type; an integer or another list's position bound where a `Position(xs)` is expected; and a call whose argument for a `Position(p)` parameter is not a live position of the variable passed for `p`. The checker does not yet report the generic-body and `Position` cases.
- **Expected emission shape.** `E_TYPE at <line>:<col>`

### E_TYPE_ALIAS

- **Originating requirement.** R-05-SYNTAX-2, R-02-SUBTYPE-3 / §5.1, §2.3
- **Originating file.** `llvm_compiler/parse/parse_decl.go` (`parseTypeDecl`).
- **Meaning.** `type X is A`, naming one existing type, declares nothing: use `A` itself, or a range subtype `type X is A lo..hi` for a new integer type. A parameterised body (`List(Byte)`) is unaffected.
- **Expected emission shape.** `E_TYPE_ALIAS at <line>:<col>`
### E_UNION_OP_INCOMPLETE

- **Originating requirement.** R-05-NARROW-1
- **Originating file.** `docs/spec/05_union_types.md` §5.3.1
- **Meaning.** An operator on a union value requires every variant to support it; the offending variant blocks the operation. Replaces the older `E_TYPE` emission at this site.
- **Expected emission shape.** `E_UNION_OP_INCOMPLETE at <line>:<col>`

### E_V21_CLASS

- **Status.** Belongs to the subset profile of language version 2.1, which the current compiler no longer enforces. Not emitted.
- **Meaning.** Under that profile: a user-defined `class` declaration.
- **Expected emission shape.** `E_V21_CLASS at <line>:<col>`

### E_V21_CONTRACT

- **Status.** Belongs to the subset profile of language version 2.1, which the current compiler no longer enforces. Not emitted.
- **Meaning.** Under that profile: a user-declared `contract`.
- **Expected emission shape.** `E_V21_CONTRACT at <line>:<col>`

### E_V21_GATEWAY

- **Originating requirement.** R-16-EXT-1, R-16-DISC-1
- **Originating file.** `docs/spec/16_gateways.md`
- **Meaning.** `is external`, `callback` or an export outside a gateway. Gateways are the only construct where these are permitted, in the standard library as in a program. The name comes from the version 2.1 subset profile and is kept for compatibility.
- **Expected emission shape.** `E_V21_GATEWAY at <line>:<col>`

### E_V21_GRAPH

- **Status.** Belongs to the subset profile of language version 2.1, which the current compiler no longer enforces. Not emitted.
- **Meaning.** Under that profile: a declaration or use of `Graph`.
- **Expected emission shape.** `E_V21_GRAPH at <line>:<col>`

### E_V21_INLINE_ASM

- **Status.** Belongs to the subset profile of language version 2.1, which the current compiler no longer enforces. Not emitted.
- **Meaning.** Under that profile: inline assembly.
- **Expected emission shape.** `E_V21_INLINE_ASM at <line>:<col>`

### E_V21_MAP

- **Status.** Belongs to the subset profile of language version 2.1, which the current compiler no longer enforces. Not emitted.
- **Meaning.** Under that profile: a use of `Map`.
- **Expected emission shape.** `E_V21_MAP at <line>:<col>`

### E_V21_MULTI_PACKAGE

- **Status.** Belongs to the subset profile of language version 2.1, which the current compiler no longer enforces. Not emitted.
- **Meaning.** Under that profile: a program of more than one package.
- **Expected emission shape.** `E_V21_MULTI_PACKAGE at <line>:<col>`

### E_V21_PARSE

- **Status.** Belongs to the subset profile of language version 2.1, which the current compiler no longer enforces. Not emitted.
- **Meaning.** Under that profile: a use of the `Parse` package.
- **Expected emission shape.** `E_V21_PARSE at <line>:<col>`

### E_V21_RANDOM

- **Status.** Belongs to the subset profile of language version 2.1, which the current compiler no longer enforces. Not emitted.
- **Meaning.** Under that profile: a use of the `Random` package.
- **Expected emission shape.** `E_V21_RANDOM at <line>:<col>`

### E_V21_RECURSION

- **Status.** Belongs to the subset profile of language version 2.1, which the current compiler no longer enforces. Not emitted.
- **Meaning.** Under that profile: a recursive call cycle.
- **Expected emission shape.** `E_V21_RECURSION at <line>:<col>`

### E_V21_RELEASABLE

- **Status.** Belongs to the subset profile of language version 2.1, which the current compiler no longer enforces. Not emitted.
- **Meaning.** Under that profile: a `Releasable` value.
- **Expected emission shape.** `E_V21_RELEASABLE at <line>:<col>`

### E_V21_SET

- **Status.** Belongs to the subset profile of language version 2.1, which the current compiler no longer enforces. Not emitted.
- **Meaning.** Under that profile: a use of `Set(T)`.
- **Expected emission shape.** `E_V21_SET at <line>:<col>`

### E_V21_TASK

- **Status.** Belongs to the subset profile of language version 2.1, which the current compiler no longer enforces. Not emitted.
- **Meaning.** Under that profile: a task, `start` or `join`.
- **Expected emission shape.** `E_V21_TASK at <line>:<col>`

### E_V21_TIME

- **Status.** Belongs to the subset profile of language version 2.1, which the current compiler no longer enforces. Not emitted.
- **Meaning.** Under that profile: a use of the `Time`, `Duration` or `Clock` packages.
- **Expected emission shape.** `E_V21_TIME at <line>:<col>`

### E_V21_TRY

- **Status.** Belongs to the subset profile of language version 2.1, which the current compiler no longer enforces. Not emitted.
- **Meaning.** Under that profile: a `try` / `when panic` block.
- **Expected emission shape.** `E_V21_TRY at <line>:<col>`

### E_V21_YIELD

- **Status.** Belongs to the subset profile of language version 2.1, which the current compiler no longer enforces. Not emitted.
- **Meaning.** Under that profile: a yield function or `yield` statement.
- **Expected emission shape.** `E_V21_YIELD at <line>:<col>`

### E_USE_FAILED

- **Originating file.** `llvm_compiler/cmd/bravac/main.go` (driverLoader).
- **Meaning.** A `use <P>` clause located the package source (file or directory) on disk but the package failed to parse or type-check. Hard error: `use` declarations that fail to bind a package are programming errors.
- **Expected emission shape.** `E_USE_FAILED at <line>:<col>`

### E_USE_NOT_FOUND

- **Originating file.** `llvm_compiler/cmd/bravac/main.go` (driverLoader).
- **Meaning.** A `use <P>` clause names a package whose source could not be located on any stdlib search root. Hard error: `use` declarations that fail to bind a package are programming errors.
- **Expected emission shape.** `E_USE_NOT_FOUND at <line>:<col>`

### E_UNRESOLVED_IDENTIFIER

- **Originating file.** `llvm_compiler/check/resolve.go` (IdentExpr fall-through arm) and `llvm_compiler/check/intrinsic_predicate.go` (whitelist).
- **Meaning.** A bare-name reference resolves to no symbol in any enclosing scope, no universe entry, and is not recognised by the lowerer's intrinsic-handled predicate (`isIntrinsicallyResolvedIdent`). It is a hard error, so a typo or a missing `use` clause cannot pass silently.
  It also covers the target of an assignment without `:` that names no
  existing variable, such as `home = Location(...)` when `home` is not
  declared (R-04-ANNOT-1), and a type-category name in a signature or body
  that names no visible type: it is never read as a placeholder
  (R-11-TYPEPARAM-3). A type parameter is a single capital letter,
  introduced by writing it, so every name of two or more characters in a
  type position must resolve (`Range` and the opaque collection iterators
  are not yet modelled and are exempt).
- **Expected emission shape.** `E_UNRESOLVED_IDENTIFIER at <line>:<col>`

### E_GROUP_INVARIANT

- **Originating requirement.** R-04-INV-1, R-04-INV-4
- **Originating file.** `docs/spec/04_groups.md` §4.8; `llvm_compiler/parse/parse_decl.go`
  (a field declared after an `invariant` clause), `llvm_compiler/check/rule_group_structure.go`
  (a generic group with an `invariant` clause).
- **Meaning.** The `invariant` clauses of a group follow its fields, and a group with type
  parameters declares none.
- **Expected emission shape.** `E_GROUP_INVARIANT at <line>:<col>`

### E_INSTANTIATION_UNBOUNDED

- **Originating requirement.** R-04-PARAM-4 (value representation design §7, 2026-12-19).
- **Originating file.** `docs/spec/04_groups.md` §4.4; `llvm_compiler/check/rule_param_unbounded.go`
  (the type part before resolution, the call part after the bodies are typed).
- **Meaning.** A parameterised group, class or function needs an instantiation of itself
  with a type argument that strictly contains its own type parameter, directly or through
  other declarations (`Wrapper(T)` holding `@Wrapper(Wrapper(T))`; `f(x: T)` calling
  `f(List(T))`), so it has no finite set of instances and cannot be monomorphised.
- **Expected emission shape.** `E_INSTANTIATION_UNBOUNDED at <line>:<col>`

### E_SELF_CONTAINMENT

- **Originating requirement.** R-04-NEST-3
- **Originating file.** `docs/spec/04_groups.md` §4.2 (not yet emitted).
- **Meaning.** A group or class contains itself — directly, or through other
  groups, classes or union variants — without passing through an `@` field
  or a collection element type, so its values would be infinite
  (`group Node is next: Node end Node`).
- **Expected emission shape.** `E_SELF_CONTAINMENT at <line>:<col>`

### E_UNRESOLVED_QUALIFIED_NAME

- **Originating file.** `llvm_compiler/check/resolve.go` (MemberExpr member-not-found arm) and `llvm_compiler/check/intrinsic_predicate.go` (whitelist).
- **Meaning.** A qualified reference `P.x` names a package (or member-bearing type) `P` whose Members scope holds no entry for `x`, and the lowerer's intrinsic-handled predicate (`isIntrinsicallyResolved`) does not recognise the qualified pair. Hard error: prior silent fall-through masked typos and missing public-surface declarations.
- **Expected emission shape.** `E_UNRESOLVED_QUALIFIED_NAME at <line>:<col>`

### E_USE_REDUNDANT

- **Originating file.** `docs/spec/17_library.md` (prelude widening).
- **Meaning.** A `use Core` clause (R-12-USE-5). `Core` is the only implicit package, so `use Memory` and `use Panic` are required, not redundant, and `use Hardware` is governed by `E_USE_HARDWARE_OUTSIDE_GATEWAY`.
- **Expected emission shape.** `E_USE_REDUNDANT at <line>:<col>`

### E_USE_HARDWARE_OUTSIDE_GATEWAY

- **Originating requirement.** R-12-PRELUDE-5
- **Originating file.** `docs/spec/12_packages.md` §12.12
- **Meaning.** A `use Hardware` clause in a compilation unit that is not a gateway. `Hardware` fixed-width, pointer and SIMD types stay inside gateways (§16, §17.21).
- **Expected emission shape.** `E_USE_HARDWARE_OUTSIDE_GATEWAY at <line>:<col>`

### E_USE_MEMORY_MISSING

- **Originating requirement.** R-08-DEF-1 / §9.33
- **Originating file.** `docs/spec/08_references.md` §8; checker `llvm_compiler/check/rule_use_memory.go`
- **Meaning.** A file writes reference syntax — the `@T` type form or the `?` existence test — without a `use Memory` clause. Reported once per file, at the first such site. The `NONE` literal without `use Memory` is `E_UNRESOLVED_IDENTIFIER` with the add-`use Memory` suggestion instead (it is a name, R-08-NONE-4). Receiving or passing on a `@T` value produced by `Core` (`Iterator.next`, `T'try`) needs no import (R-12-PRELUDE-2).
- **Expected emission shape.** `E_USE_MEMORY_MISSING at <line>:<col>`

### E_VISIBILITY_INTERNAL

- **Originating requirement.** R-12-VIS-INTERNAL
- **Originating file.** `docs/spec/12_packages.md` §12.11.4
- **Meaning.** A reference from an importing package (`use P`) targets a name in `P`'s `internal` zone. The `internal` zone is visible to package-mates and hierarchical children only.
- **Expected emission shape.** `E_VISIBILITY_INTERNAL at <line>:<col>`

### E_VISIBILITY_PRIVATE

- **Originating requirement.** R-12-VIS-PRIVATE
- **Originating file.** `docs/spec/12_packages.md` §12.11.4
- **Meaning.** A reference from an importing package (`use P`) targets a name in `P`'s `private` zone. The `private` zone is file-local.
- **Expected emission shape.** `E_VISIBILITY_PRIVATE at <line>:<col>`

### E_VISIBILITY_PRIVATE_CROSS_FILE

- **Originating requirement.** R-12-VIS-PRIVATE-CROSS-FILE
- **Originating file.** `docs/spec/12_packages.md` §12.11.4
- **Meaning.** A sibling file in the same multi-file package references a `private` declaration of another file. `private` is scoped to the declaring source file; cross-file uses must live in `internal` or `public`.
- **Expected emission shape.** `E_VISIBILITY_PRIVATE_CROSS_FILE at <line>:<col>`

The former warnings `W_USE_FAILED` and `W_USE_NOT_FOUND` are now the hard
errors `E_USE_FAILED` and `E_USE_NOT_FOUND` above.

## Further codes

### E_CTE_STEP_LIMIT

- **Originating requirement.** R-12-CONST-7 / §12.9.1
- **Originating file.** `llvm_compiler/check/cte_wire.go`.
- **Meaning.** Compile-time evaluation of a package-level constant's
  initialiser exceeded the step budget (default 10,000,000; overridable via
  `--cte-step-limit` / the `#@cte-step-limit` verifier header). Guards against
  an infinite loop in a constant initialiser hanging the compiler.
- **Expected emission shape.** `E_CTE_STEP_LIMIT at <line>:<col>`

### E_DELTA_BINARY_RESULT_PRECISION

- **Originating requirement.** §2.4
- **Originating file.** `llvm_compiler/check/rule_delta_binary.go`.
- **Meaning.** A binary `*` / `/` between two `delta` operands requires an
  explicit destination precision; the result precision is not inferable and
  must be stated. The only accepted form is
  `round(a * b, to = T, mode = m)` (R-02-DELTA-3); `T(a * b)` (implicit
  half-to-even) is rejected here too.
- **Expected emission shape.** `E_DELTA_BINARY_RESULT_PRECISION at <line>:<col>`

### E_FIELD_WRITE

- **Originating requirement.** R-07-IMMUT-1 / §7.4.1
- **Originating file.** `llvm_compiler/check/rule_class_immut.go`.
- **Meaning.** An assignment targets a class field, which is immutable after
  construction. A method that conceptually updates a field returns a new
  instance via the constructor-with-template form.
- **Expected emission shape.** `E_FIELD_WRITE at <line>:<col>`

### E_IMMUTABLE

- **Originating requirement.** R-00-IMMUT-1, R-15-WITH-16, R-11-NEST-5 / §0.3
- **Originating file.** `llvm_compiler/check/rule_class_immut.go`
  (ruleImmutableTarget).
- **Meaning.** A reassignment targets an immutable binding — a function
  parameter (not declared `mutable`) or a package constant. Parameters and
  constants are immutable per §0.3; declare a parameter `mutable` to rebind it,
  or use a fresh local. Also a reassignment of a `with` binding, which is never
  rebound (R-15-WITH-16), or of a variable captured by a nested function,
  whose capture is read-only (R-11-NEST-5). (Group / class field writes are the related
  `E_FIELD_WRITE`.)
- **Expected emission shape.** `E_IMMUTABLE at <line>:<col>`

### E_MUTABLE_ESCAPE

- **Originating requirement.** R-00-MUTABLE-4 / -6 / -7 / -11 / -19, R-11-NEST-7 / §0.3.1
- **Originating file.** `llvm_compiler/check/rule_mutable_discipline.go`
  (ruleMutableDiscipline).
- **Meaning.** A `mutable` binding is aliased or escapes: captured by a
  nested function, stored in a group / class / collection, sent through a
  channel, or returned directly (MUTABLE-4 / -7; a `with` binding may be
  returned); used after it was moved to another variable (MUTABLE-6); passed
  as two `mutable` arguments at one call (MUTABLE-11); or, for a `mutable`
  parameter, moved out of the callee (MUTABLE-19). Passing a `mutable`
  binding to an ordinary parameter is a read and is legal (MUTABLE-21),
  provided the parameter does not retain its argument (return, store, send
  or panic with it or a collection/class part of it); passing it to a
  retaining parameter is `E_MUTABLE_ESCAPE` (MUTABLE-21/-22; not yet
  emitted for this case).
- **Expected emission shape.** `E_MUTABLE_ESCAPE at <line>:<col>`

### E_MUTABLE_READ_AFTER_PANIC

- **Originating requirement.** R-00-MUTABLE-20 / §0.3.1
- **Originating file.** `docs/spec/00_general.md` §0.3.1 (not yet emitted).
- **Meaning.** A `mutable` binding lent to a `mutable` parameter inside the
  body of a `try`, or of a `with` with a `when panic` handler, is read in the
  handler or after the construct before being reassigned; or a `mutable`
  parameter so lent is not reassigned on every path before the function
  returns. The in-place loan may have left it half-updated by the recovered
  panic.
- **Expected emission shape.** `E_MUTABLE_READ_AFTER_PANIC at <line>:<col>`

### E_MUTABLE_LOAN_MISMATCH

- **Originating requirement.** R-00-MUTABLE-15 / §0.3.1
- **Originating file.** `llvm_compiler/check/rule_mutable_discipline.go`
  (mutCheckCall).
- **Meaning.** A `mutable` in/out loan to a user function is not matched across
  its three sites. One of: a `mutable` argument was passed to a non-mutable
  parameter; a `mutable` parameter was passed a bare (non-`mutable`) argument; or
  a `mutable` argument was not a `mutable` local / `mutable` parameter (it was a
  temporary or expression). Mark all three places — the caller's `mutable` local,
  the call-site argument, and the parameter — `mutable`, or none.
- **Expected emission shape.** `E_MUTABLE_LOAN_MISMATCH at <line>:<col>`

### E_DISCARDED_RESULT

- **Originating requirement.** R-00-MUTABLE-16, R-11-DISCARD-2 / §0.3.1, §17.1
- **Originating file.** `llvm_compiler/check/rule_discarded_result.go`
  (ruleDiscardedResult).
- **Meaning.** A collection-mutation op (`append`, `prepend`, `insert`, `put`,
  `add`, `remove`, `clear`, `sort`, `sort_minrun`) on a List / Set / Map
  receiver is called in statement position, discarding its returned
  collection — a silent no-op. Mutation is value-returning: rebind with
  `s = op(s, …)`, or write `_ = op(…)` to discard deliberately. Detection
  keys on the op name plus the first argument's collection kind (TkSequence /
  TkSet / TkCollection), not the call's resolved type (Unit in discard
  position); PriorityQueue (a TkClass `is external`) is exempt.
  The rule covers every discarded result of a pure call, not only
  collection operations (R-11-DISCARD-2).
- **Expected emission shape.** `E_DISCARDED_RESULT at <line>:<col>`

### E_INT_LITERAL_IN_REAL_CONTEXT

- **Originating requirement.** §1, §2.2
- **Originating file.** `llvm_compiler/check/rule_int_literal_real_context.go`.
- **Meaning.** A bare integer literal appears where a real (digits / delta)
  value is expected. Write a real literal (e.g. `0.0`) or an explicit
  conversion. It also covers an integer
  named number (R-02-NAMEDNUM-3) (`MAX = 2_000`) used in a real context.
- **Expected emission shape.** `E_INT_LITERAL_IN_REAL_CONTEXT at <line>:<col>`

### E_PANIC_SINK_ALLOCATES

- **Originating requirement.** R-15-FLOOR-3 / §15.8.6
- **Originating file.** `llvm_compiler/check/rule_panic_sink.go`.
- **Meaning.** A floor `PanicSink` class method allocates; the floor-sink
  discipline requires allocation-free, preallocated-buffer delivery.
- **Expected emission shape.** `E_PANIC_SINK_ALLOCATES at <line>:<col>`

### E_PANIC_SINK_PANICS

- **Originating requirement.** R-15-FLOOR-3 / §15.8.6
- **Originating file.** `llvm_compiler/check/rule_panic_sink.go`.
- **Meaning.** A floor `PanicSink` class method may panic; the floor-sink
  discipline requires `panics none`.
- **Expected emission shape.** `E_PANIC_SINK_PANICS at <line>:<col>`

### E_PRIVILEGED_INTRINSIC

- **Originating requirement.** R-06-INTRINSIC-2 / §6, §13.2.5
- **Originating file.** `llvm_compiler/check/rule_privileged_intrinsic.go`.
- **Meaning.** A privileged intrinsic (`task_slot_get` / `task_slot_set` /
  `method_address`) is used outside the closed v1 privileged family (Panic /
  Locale / Random / Logging / Tracing).
- **Expected emission shape.** `E_PRIVILEGED_INTRINSIC at <line>:<col>`

### E_REAL_BOUND_NOT_REAL

- **Originating requirement.** §2.2
- **Originating file.** `llvm_compiler/check/rule_int_literal_real_context.go`.
- **Meaning.** A `digits` / `delta` range bound is a bare integer literal;
  it must be a real literal (`-10.0..10.0`, `-1e3..1e3`).
- **Expected emission shape.** `E_REAL_BOUND_NOT_REAL at <line>:<col>`

### E_REGISTER_OUT_OF_REACH

- **Originating requirement.** R-15-REG-11 / §15.9.6
- **Originating file.** `llvm_compiler/check/rule_register_reachable.go`.
- **Meaning.** `Panic.register` is called from outside `main`'s reachable
  call graph. Libraries provide sink classes; only applications register them.
- **Expected emission shape.** `E_REGISTER_OUT_OF_REACH at <line>:<col>`

### E_LOWER

- **Originating requirement.** §0
- **Originating file.** emitted by `llvm_compiler/cmd/bravac/main.go` from the
  diagnostics the lowerer accumulates via `(*lowerer).errorf`
  (`llvm_compiler/lower/lower.go`).
- **Meaning.** A lowering site has no translation for a construct (an unknown function in
  call dispatch, an unrecognised value type in `toStringCall`, a missing
  variant layout or field, a Parse, Task or Crypto construct that is not yet implemented)
  and would otherwise fold to a zero or null placeholder instead of
  emitting real IR. It is a **hard error by default**: the construct fails to compile rather
  than fold. A misspelt method (`xs.totally_fake_method(...)`) is caught here.
- **Status.** On by default. The remaining folds are the Parse, Task and Crypto
  constructs that are not yet implemented; their fixtures expect this code
  (`compile-fail` + `E_LOWER`) until those subsystems are built.
- **Opt-out (`--warn-lowering`).** The flag downgrades `E_LOWER` to a non-fatal
  `W_LOWER` warning (same message, `warning [W_LOWER]:` shape) and does not fail
  the compile; it is used to list the remaining folds.
- **Expected emission shape.** `<module-path>: error [E_LOWER]: <message>`
  (no source position: the lowerer's diagnostics carry none). The opt-out shape
  is `<module-path>: warning [W_LOWER]: <message>`.

### E_INTEGER_CEILING

- **Originating requirement.** R-02-INT_RANGE-5 / -6
- **Originating file.** `docs/spec/02_types.md` §2.1 (not yet emitted).
- **Meaning.** A run-time integer sub-expression whose worst-case range,
  computed from its operands' declared ranges, needs more than 128 bits
  (e.g. a three-way product of near-64-bit ranges, `2 ** n` with
  `n: 0..1000`). Split the expression by binding an intermediate to a named
  range type.
- **Expected emission shape.** `E_INTEGER_CEILING at <line>:<col>`

### E_UNIVERSAL_INTEGER_NAME

- **Originating requirement.** R-02-COUNT-14
- **Originating file.** `docs/spec/02_types.md` §2.2 (not yet emitted).
- **Meaning.** User code writes the name `UniversalInteger`, which only the
  standard library and provider units implementing a standard-library slot
  may spell. Message: "integer results must be bound to a named range type".
- **Expected emission shape.** `E_UNIVERSAL_INTEGER_NAME at <line>:<col>`

### E_INTEGRAL_STORAGE

- **Originating requirement.** R-02-COUNT-4
- **Originating file.** `docs/spec/02_types.md` §2.2 (not yet emitted).
- **Meaning.** A variable, constant, field or collection element is declared with type
  `Integral`, which may be written only as a parameter or return type. Message: "integer
  results must be bound to a named range type".
- **Expected emission shape.** `E_INTEGRAL_STORAGE at <line>:<col>`

### E_NAMED_NUMBER_INEXACT

- **Originating requirement.** R-02-NAMEDNUM-4
- **Originating file.** `docs/spec/02_types.md` §2.12 (not yet emitted).
- **Meaning.** A real named number is used where its value is not exactly
  representable in the target type (`angle: Coordinate = PI` for a
  `digits 6` type, `PI` into `delta 0.01`). Write the rounding with its
  mode: `round(PI, to = Coordinate, mode = HalfEven)`.
- **Expected emission shape.** `E_NAMED_NUMBER_INEXACT at <line>:<col>`

### E_CONVERSION_INEXACT

- **Originating requirement.** R-02-CONV-7, R-02-FLOAT-CONV-2
- **Originating file.** `docs/spec/02_types.md` §2.10, §2.4.2 (not yet
  emitted).
- **Meaning.** A type-name conversion `T(x)` that could lose precision: delta
  narrowing, delta or float to integer, integer to float beyond the float's
  exact range, float narrowing. Write the rounding with its mode:
  `round(x, mode)`, `round(x, to = T, mode = m)`. Also a unit conversion
  `x to U` of an integer or `delta` operand (R-02-UNIT-10,
  `llvm_compiler/check/unit_convert.go`) whose exact result does not land on
  the grid of the slot it is bound to (pounds to whole grams), is bound to a
  `digits` slot, or stands where no slot gives it a grid; and a static
  operand whose converted value is off the slot's grid (`3 * Day to Week`
  into whole weeks). The message gives the grid step and the `round` or
  `T'try` form.
- **Expected emission shape.** `E_CONVERSION_INEXACT at <line>:<col>`

### E_HARDWARE_IN_SIGNATURE

- **Originating requirement.** R-16-HWTYPE-2
- **Originating file.** `docs/spec/16_gateways.md` §16.1 (not yet emitted).
- **Meaning.** A gateway function callable from Brava code outside the
  gateway takes or returns a `Hardware` type. Brava-facing signatures use
  `Byte`, named ranges and other Brava types; `Hardware` types appear only in
  private gateway functions, `is external` / `is intrinsic` bindings,
  `callback` declarations and `is exported` functions.
- **Expected emission shape.** `E_HARDWARE_IN_SIGNATURE at <line>:<col>`

### E_UNION_OVERLAP

- **Originating requirement.** R-05-DISJOINT-1
- **Originating file.** `docs/spec/05_union_types.md` §5.1 (not yet emitted).
- **Meaning.** A union lists two members one of which is an ancestor or
  descendant of the other in a subtype chain (`Index | PositiveIndex`), so a
  value's tag would be ambiguous. Sibling nominal types are permitted.
- **Expected emission shape.** `E_UNION_OVERLAP at <line>:<col>`

### E_UNIT_DECL

- **Originating requirement.** R-02-UNIT-2, R-02-UNIT-4, R-02-SCALE-1, R-02-SCALE-2 / §2.14
- **Originating file.** `llvm_compiler/check/unit_decl.go` (declaration-level checks);
  `llvm_compiler/parse/parse_unit.go` (a number other than `1` in a unit expression, a
  malformed exponent, a scale without its `unit` clause or `from` offset).
- **Meaning.** A unit or scale declaration, or the `unit` / `scale` clause of a type,
  is malformed: a definition or offset that depends on the unit or scale being declared,
  names something that is not a unit, a named number or a named quantity (not static),
  names a scale (a point), or is not positive; a `unit` or `scale` clause on a subtype or on
  a declaration that is not an integer range, `delta` or `digits` type, or naming what is
  not a unit (a scale); a unit expression holding a number other than `1`.
- **Expected emission shape.** `E_UNIT_DECL at <line>:<col>`

### E_UNIT_CONVERSION

- **Originating requirement.** R-02-UNIT-9 / §2.14.4
- **Originating file.** `llvm_compiler/check/unit_convert.go`.
- **Meaning.** `x to U` where the unit of `x` and `U` measure different
  things (metres per second to kilograms, a plain number to metres): no
  ratio relates them. The message names both units.
- **Expected emission shape.** `E_UNIT_CONVERSION at <line>:<col>`

### E_UNIT_CONVERSION_IRRATIONAL

- **Originating requirement.** R-02-UNIT-10 / §2.14.4
- **Originating file.** `llvm_compiler/check/unit_convert.go`.
- **Meaning.** `x to U` of an integer or `delta` operand (or a static
  operand bound to such a slot) where the ratio between the units is
  irrational (degrees to milliradians, through π): no exact value is equal
  to the product. The message gives the ratio; convert a value of a `digits`
  type and round from there.
- **Expected emission shape.** `E_UNIT_CONVERSION_IRRATIONAL at <line>:<col>`

### E_UNIT_MISSING

- **Originating requirement.** R-02-UNIT-6, R-02-UNIT-8 / §2.14.3
- **Originating file.** `llvm_compiler/check/unit_expr.go`.
- **Meaning.** A plain number stands where a quantity is due: an operand of
  `+`, `-`, a comparison, `in` or a range bound against a quantity whose unit
  is not one, or a value bound to a slot (initialisation, assignment,
  argument, return value, field, collection element) whose type has a unit.
  The literal zero is exempt. The message names the unit to write
  (`… * Metre`).
- **Expected emission shape.** `E_UNIT_MISSING at <line>:<col>`

### E_UNIT_MISMATCH

- **Originating requirement.** R-02-UNIT-5, R-02-UNIT-6, R-02-UNIT-8, R-02-CONV-1 / §2.14
- **Originating file.** `llvm_compiler/check/unit_expr.go`.
- **Meaning.** Two units that measure the same thing differ where one unit is
  required: operands of `+`, `-`, a comparison or a range, or a value and the
  slot it is bound to (a type conversion `T(x)` keeps the unit of `x`, so
  `Metres(feet)` is one). Also a value whose units cancel but leave a factor
  other than one (`runway / Foot` bound to a plain number). The message gives
  the exact ratio and the `to` conversion.
- **Expected emission shape.** `E_UNIT_MISMATCH at <line>:<col>`

### E_DIMENSION_MISMATCH

- **Originating requirement.** R-02-UNIT-6, R-02-UNIT-8 / §2.14.3
- **Originating file.** `llvm_compiler/check/unit_expr.go`.
- **Meaning.** Two units that measure different things meet where one unit is
  required (metres against seconds), or a quantity is bound to a slot whose
  unit is one, a plain-number parameter of a library function among them
  until Core functions carry units (si_units_plan item 8). No conversion is
  offered, since none exists.
- **Expected emission shape.** `E_DIMENSION_MISMATCH at <line>:<col>`

### E_UNIT_EXPONENT

- **Originating requirement.** R-02-UNIT-7 / §2.14.3
- **Originating file.** `llvm_compiler/check/unit_expr.go` (a value),
  `llvm_compiler/check/unit_erase.go` (a unit operand).
- **Meaning.** `a ** n` where the unit of `a` is not one and `n` is not a
  static integer, so the unit of the result would follow a run-time value; or
  an exponent that is itself a quantity.
- **Expected emission shape.** `E_UNIT_EXPONENT at <line>:<col>`

### E_POINT_ARITHMETIC

- **Originating requirement.** R-02-SCALE-3 / §2.15.1
- **Originating file.** `llvm_compiler/check/unit_expr.go`.
- **Meaning.** A point, a reading on a scale, is used in arithmetic other
  than the four forms a point has (`p - q`, `p + d`, `d + p`, `p - d`; on a
  modular scale `p - q` is `E_MODULAR_DIFFERENCE`, R-02-MOD-4): two
  points added, a point multiplied or divided (other than `p / S`), raised to
  a power, negated, reduced by `mod`, or subtracted from an amount; also
  `p * S`, a point read on a scale again. The message names the scale and
  the difference that is available.
- **Expected emission shape.** `E_POINT_ARITHMETIC at <line>:<col>`

### E_POINT_MISMATCH

- **Originating requirement.** R-02-SCALE-3, R-02-SCALE-4 / §2.15.1
- **Originating file.** `llvm_compiler/check/unit_expr.go`,
  `llvm_compiler/check/unit_convert.go`.
- **Meaning.** A point stands where an amount or a plain number is due, or
  an amount where a point is: a binding (a point bound to a slot of amounts,
  an amount or the literal zero bound to a slot of points), a comparison of a
  point with an amount, `q / S` of an amount, `n * S` of an amount, `p to U`
  of a point to a unit, or `d to S` of an amount to a scale. The literal zero
  is an amount, never a point. The message shows how to form the other.
- **Expected emission shape.** `E_POINT_MISMATCH at <line>:<col>`

### E_SCALE_MISMATCH

- **Originating requirement.** R-02-SCALE-3, R-02-SCALE-4 / §2.15.1
- **Originating file.** `llvm_compiler/check/unit_expr.go`,
  `llvm_compiler/check/unit_convert.go`.
- **Meaning.** Points of two scales meet in one operation (a difference, a
  comparison, a range, `p / S`) or a binding, or `p to S` names a scale not
  related to the scale of `p`. The message offers `… to S` where the scales
  are related and says that no conversion exists where they are not; between
  a modular and a straight scale it names `p / S` and `n * S` (R-02-MOD-6).
- **Expected emission shape.** `E_SCALE_MISMATCH at <line>:<col>`

### E_MODULO_RANGE

- **Originating requirement.** R-02-MOD-2 (§2.15.2).
- **Originating file.** `llvm_compiler/check/unit_modular.go`.
- **Meaning.** A type on a modular scale does not hold one period of residues:
  an integer type whose range is not the residues of its scale (`0..24` on a
  24-hour circle, `0..23` expected), or a `delta` or `digits` type that writes
  a range, which the scale supplies. The message gives the range expected.
- **Expected emission shape.** `E_MODULO_RANGE at <line>:<col>`

### E_MODULO_GRID

- **Originating requirement.** R-02-MOD-2 (§2.15.2).
- **Originating file.** `llvm_compiler/check/unit_modular.go`.
- **Meaning.** The period of a modular scale is not a whole number of the
  steps of the integer or `delta` type declared on it (`delta 0.001` on a
  circle of 2π radians: no grid holds 2π). The message gives the step and the
  period.
- **Expected emission shape.** `E_MODULO_GRID at <line>:<col>`

### E_MODULAR_DIRECTION

- **Originating requirement.** R-02-MOD-4, R-02-MOD-5 (§2.15.2).
- **Originating file.** `llvm_compiler/check/unit_modular.go`.
- **Meaning.** The last point of `ahead`, `nearest` or `within` is not the
  named argument `to`: `ahead(a, b)` reads as "a is ahead of b" and would mean
  the opposite, so the call states which way the answer points. The message
  gives the call with `to =`.
- **Expected emission shape.** `E_MODULAR_DIRECTION at <line>:<col>`

### E_MODULAR_DIFFERENCE

- **Originating requirement.** R-02-MOD-4 (§2.15.2).
- **Originating file.** `llvm_compiler/check/unit_expr.go`,
  `llvm_compiler/check/unit_modular.go`.
- **Meaning.** `p - q` of two points of a modular scale: the difference of two
  points of a circle is a residue class, a number only once a representative is
  chosen. The message offers `ahead(q, to = p)` and `nearest(q, to = p)`.
- **Expected emission shape.** `E_MODULAR_DIFFERENCE at <line>:<col>`

### E_MODULAR_ORDER

- **Originating requirement.** R-02-MOD-5, R-02-CYCLIC-1, R-02-MOD-8 (§2.15.2, §2.5.5).
- **Originating file.** `llvm_compiler/check/unit_expr.go`,
  `llvm_compiler/check/unit_modular.go`, `llvm_compiler/check/rule_enum_glyph.go`,
  `llvm_compiler/check/rule_sort_comparable.go`,
  `llvm_compiler/check/rule_generic_contract.go`.
- **Meaning.** An operation that needs an order is applied to points of a
  circle or to a cyclic enumeration: `<`, `<=`, `>`, `>=`, a range `p..q` used as
  a value, `in` with such a range, `min`, `max`, a sort, or `<` on a type
  parameter declared `Modular`. The message offers `nearest(p, to = q) > 0` and
  `within`.
- **Expected emission shape.** `E_MODULAR_ORDER at <line>:<col>`

### E_CONTRACT_CONFLICT

- **Originating requirement.** R-02-CYCLIC-1 (§2.5.5).
- **Originating file.** `llvm_compiler/parse/parse_decl.go`.
- **Meaning.** An enumeration declared both `Comparable` and `Cyclic`: it is
  ordered or circular, not both.
- **Expected emission shape.** `E_CONTRACT_CONFLICT at <line>:<col>`

### E_UNION_INJECTION

- **Originating requirement.** R-05-INJECT-1, R-05-COMPOSE-3
- **Originating file.** `docs/spec/05_union_types.md` §5.1, §5.6 (not yet
  emitted).
- **Meaning.** A value assigned to a union fits no member, or several (a bare
  literal into a union with two integer members), or reaches a nested union
  member by more than one path. Name the member (`Tally(5)`).
- **Expected emission shape.** `E_UNION_INJECTION at <line>:<col>`

### E_HANDWRITTEN_OPERATOR

- **Originating requirement.** R-06-HASH-5
- **Originating file.** `docs/spec/06_contracts.md` §6.4.2 (not yet emitted).
- **Meaning.** A class defines `"=="`, `"<>"` or `"<"` itself, or a
  `hash_fields` function. Class equality and ordering are derived from an
  `equality_key` / `order_key` projection; hashing is never written.
- **Expected emission shape.** `E_HANDWRITTEN_OPERATOR at <line>:<col>`

### E_JSON_MAPPING

- **Originating requirement.** R-17-JSON-12
- **Originating file.** `docs/spec/library/json.md` §17.25.1;
  emitted by `llvm_compiler/check/json_mapping.go`.
- **Meaning.** `Json.decode_as`, `Json.encode_as`, `HttpServer.decode` or
  `HttpServer.reply` is called with a type that has no JSON mapping: it
  holds a `Map`, a `Set`, an unbounded `List` or `String`, a class, an
  optional of an optional, a function value, a channel, a `Hardware` type,
  an integer range past the signed 128-bit word, or it is recursive.
- **Expected emission shape.** `E_JSON_MAPPING at <line>:<col>: <T> has no JSON mapping: it holds <what>; ...`

### E_KEY_INCONSISTENT

- **Originating requirement.** R-06-HASH-6
- **Originating file.** `docs/spec/06_contracts.md` §6.4.2 (not yet emitted).
- **Meaning.** A type used as a `Set` element or `Map` key whose ordering is
  not consistent with its equality: a group whose `Comparable(field list)`
  omits a field that `==` compares (also through the types of its fields),
  a class whose `equality_key` and `order_key` are different projections, or
  a class whose key projection drops a field a function of the class reads.
- **Expected emission shape.** `E_KEY_INCONSISTENT at <line>:<col>`

### E_KEY_NOT_ORDERED

- **Originating requirement.** R-07-COLL-KEY-1
- **Originating file.** `docs/spec/07_classes.md` §7.8 (not yet emitted).
- **Meaning.** A `Set` element or `Map` key type does not satisfy both
  `Equatable` and `Comparable`: an enumeration not declared `Comparable`,
  `Boolean`, a union without an explicit `<`, a class without an
  `order_key`. Approximate types keep `E_MAP_KEY_NOT_EQUATABLE`.
- **Expected emission shape.** `E_KEY_NOT_ORDERED at <line>:<col>`

### E_PIPELINE_ESCAPE

- **Originating requirement.** R-09-QUERY-12
- **Originating file.** `docs/spec/09_expressions.md` §9.6.7 (not yet
  emitted).
- **Meaning.** A pipeline that captures a `mutable` binding or calls a nested
  function is bound to an `Iterable` variable, stored or returned. Such a
  pipeline may appear only as a `for` source, a call argument or an
  immediate materialisation.
- **Expected emission shape.** `E_PIPELINE_ESCAPE at <line>:<col>`

### E_PIPELINE_SOURCE_MODIFIED

- **Originating requirement.** R-09-QUERY-13
- **Originating file.** `docs/spec/09_expressions.md` §9.6.7 (not yet
  emitted).
- **Meaning.** A `mutable` binding captured by a second-class pipeline is
  modified or lent while the `for` loop or call consuming the pipeline runs.
- **Expected emission shape.** `E_PIPELINE_SOURCE_MODIFIED at <line>:<col>`

### E_DUPLICATE_KEY

- **Originating requirement.** R-07-LIT-11
- **Originating file.** `docs/spec/07_classes.md` §7.8.1 (not yet emitted).
- **Meaning.** Two elements of a `Set` literal, or two keys of a `Map`
  literal, are equal compile-time constants (`Map("alice" = 30, "alice" =
  31)`, `Set(1, 1)`). A computed duplicate in a `Map` literal panics
  `DuplicateKey` at run time instead.
- **Expected emission shape.** `E_DUPLICATE_KEY at <line>:<col>`

### E_IF_NOT_TOTAL

- **Originating requirement.** R-10-IF-4
- **Originating file.** `docs/spec/10_statements.md` §10.1 (not yet emitted).
- **Meaning.** An `if` with one or more `elsif` arms has no `else` and its
  conditions are not proven (R-10-IF-5) to cover every value of the tested
  variable; or its conditions mix variables or call functions and it has no
  `else`.
- **Expected emission shape.** `E_IF_NOT_TOTAL at <line>:<col>`

### E_USE_CASE

- **Originating requirement.** R-10-CASE-3
- **Originating file.** `docs/spec/10_statements.md` §10.2 (not yet emitted).
- **Meaning.** An `if … elsif` chain whose conditions all test the same
  expression of a discrete type (integer range, enumeration, `Byte`) or of a
  union type against compile-time constants or union members. Write `case`.
- **Expected emission shape.** `E_USE_CASE at <line>:<col>`

### E_PANICS_CLAUSE

- **Originating requirement.** R-11-SEPARATE-3
- **Originating file.** `docs/spec/11_functions.md` §11.1.3.
- **Meaning.** An `is separate` declaration has no `panics` clause; or a
  `panics A | B` list appears on a function that is not `is separate`; or the
  clause lists a logic-class or foreign-class catalogue group (only resource
  groups and user payload types are catchable).
- **Expected emission shape.** `E_PANICS_CLAUSE at <line>:<col>`

### E_SEPARATE_GENERIC

- **Originating requirement.** R-12-IMPL-8, R-11-SEPARATE-4
- **Originating file.** `docs/spec/12_packages.md` §12.14.
- **Meaning.** An `is separate` slot takes type parameters or names a generic
  placeholder of its enclosing package. Slots are monomorphic: a link-time
  provider cannot supply a body per unforeseen instantiation.
- **Expected emission shape.** `E_SEPARATE_GENERIC at <line>:<col>`

### E_CTE_PANIC

- **Originating requirement.** R-12-CONST-8
- **Originating file.** `docs/spec/12_packages.md` §12.9.
- **Meaning.** Evaluating a package constant's initialiser at compile time
  panicked. The diagnostic names the constant, the panic type and its
  message; nothing is deferred to run time.
- **Expected emission shape.** `E_CTE_PANIC at <line>:<col>`

### E_CTE_ALLOCATION_LIMIT

- **Originating requirement.** R-12-CONST-10
- **Originating file.** `docs/spec/12_packages.md` §12.9.1.
- **Meaning.** Compile-time evaluation of one constant created more
  allocation units (collection elements, string code points, group/class
  values) than the limit: 2^26 by default, or the manifest's
  `cte_allocation_limit`. Never reported as `AllocationFailure`.
- **Expected emission shape.** `E_CTE_ALLOCATION_LIMIT at <line>:<col>`

### E_CTE_UNSUPPORTED

- **Originating requirement.** R-12-CONST-11
- **Originating file.** `docs/spec/12_packages.md` §12.9.
- **Meaning.** A package constant's initialiser is outside what the
  compile-time evaluator models (a statement form, an operation or a call of
  an external function it does not reproduce), or its value has no static
  data form. Every package constant is evaluated at compile time and held as
  static data, so such a constant is refused where it is declared. The
  diagnostic names the constant and the first construct outside the model.
  The build manifest constant `MANIFEST` is read by the driver and is exempt.
- **Expected emission shape.** `E_CTE_UNSUPPORTED at <line>:<col>`

### E_MANIFEST_IN_SOURCE

- **Originating requirement.** R-14-MANIFEST-7
- **Originating file.** `docs/spec/14_program.md` §14.3.
- **Meaning.** A user compilation unit declares the build-manifest
  constant `MANIFEST: BuildManifest` or says `use BuildManifest`. The
  build manifest lives only in `manifest.brava` in the program's source
  root.
- **Expected emission shape.** `<file>:<line>:<col>: error E_MANIFEST_IN_SOURCE: ...`

### E_MANIFEST_NOT_FOUND

- **Originating requirement.** R-14-MANIFEST-13, R-14-MANIFEST-14
- **Originating file.** `docs/spec/14_program.md` §14.3 (emitted for
  `--manifest` and for a non-script root).
- **Meaning.** The file named by `--manifest <path>` does not exist; or the
  program's source root (the entry-point file's directory) holds no
  `manifest.brava` and the program is not a single-file script. Widened
  from the `--manifest` case alone: a project without a manifest no longer
  falls back to the working directory or a synthesised default.
- **Expected emission shape.** `E_MANIFEST_NOT_FOUND: <path>`

### E_LAYOUT

- **Originating requirement.** R-16-LAYOUT-4, R-16-LAYOUT-7, R-17-CLOCK-17
- **Originating file.** `docs/spec/16_gateways.md` §16.11 (not yet emitted).
- **Meaning.** A layout fails a static check — a domain field placed zero or
  several times, a derived field after its subject or naming no field of the
  type, a width that does not fit its domain, an inexact scale, a bit gap or
  overlap on some path, an ambiguous sentinel — or `decode`/`encode` is
  applied to a type with neither an explicit nor a default layout.
- **Expected emission shape.** `E_LAYOUT at <line>:<col>`

### E_UNPROVEN

- **Originating requirement.** R-00-VERIFY-4, R-02-ARITH-4, R-02-CONV-2, R-02-DELTA-4, R-02-FLOAT-CONV-1, R-09-DIV-2/-7, R-10-STEP-3, R-10-INVARIANT-3, R-17-MATH-2
- **Originating file.** `docs/spec/00_general.md` §0.1.1 (not yet emitted).
- **Meaning.** A logic-panic site is not proven absent: a binding
  (assignment, initialisation, parameter, return, `T(x)`) not proven in
  the target's range, an index or non-empty operation, a divisor or
  computed `step` not proven non-zero, a callee `require` at a call site,
  an `ensure` at a return, an `assert`, a loop `invariant`, or a float
  operation that could produce NaN. The message names the check and the
  worst case found (for a binding, the computed range against the
  target's). Remedies: a guard, a `require`, an `invariant`, `T'try(x)`,
  or an explicit `panic`. For an unproven List or String subscript the hint
  names the position forms: iterate `xs'range`, narrow with
  `Position(xs)'try(n)`, or read with `get(xs, n)`; a subscript by a
  `Position(xs)` is never reported (R-02-POS-5).
- **Expected emission shape.** `E_UNPROVEN at <line>:<col>`

### E_FLOAT_CEILING

- **Originating requirement.** R-09-DIV-7
- **Originating file.** `docs/spec/02_types.md` §2.4.2 (not yet emitted).
- **Meaning.** An approximate-real sub-expression whose worst case,
  computed from its operands' ranges (declared, narrowed by path
  conditions), could reach ±∞ in its format. The analogue of
  `E_INTEGER_CEILING`; narrow the operands with a guard, a `require` or a
  narrower declared range.
- **Expected emission shape.** `E_FLOAT_CEILING at <line>:<col>`

### E_EXTERNAL_NOT_TOTAL

- **Originating requirement.** R-16-EXT-3
- **Originating file.** `docs/spec/16_gateways.md` §16.1 (not yet emitted).
- **Meaning.** A parameter or return type of an `is external` binding to
  foreign code is not total — a narrower range type, an enumeration or a
  union, rather than a `Hardware` type, `Pointer`, `Byte` or a group of
  them. Narrow foreign data in the gateway with `T(x)` where proven or
  `T'try(x)`.
- **Expected emission shape.** `E_EXTERNAL_NOT_TOTAL at <line>:<col>`

### E_EXTERNAL_UNPROVIDED

- **Originating requirement.** R-16-CIF-10
- **Originating file.** `docs/spec/16_gateways.md` §16.3.1.
- **Meaning.** A short-form `is external` gateway function outside the
  standard library binds `brava_rt_<name>`, and the Brava runtime defines no
  such function. Bind the library with `is external "lib" "sym"`, or declare
  the operation `is separate` in a package and bind a provider in the build
  manifest (§12.14).
- **Expected emission shape.** `E_EXTERNAL_UNPROVIDED at <line>:<col>`

### E_ALLOCATION_IN_STEADY_STATE

- **Originating requirement.** R-14-NOALLOC-3, R-14-NOALLOC-6
- **Originating file.** `docs/spec/14_program.md` §14.5.
- **Meaning.** Under `memory_discipline = Static(...)`, a steady-state
  function contains or reaches an operation that may allocate (unbounded
  collection or `String` creation or growth, `&`, f-string, `@T`
  creation, `to_list`, an allocating library call), or calls
  `Task.start`, `Task.detach`, channel creation or `Panic.register`, or
  calls through a function value other than a function-typed parameter.
  The message names the operation and the call chain from the
  steady-state function. Use bounded collections (§17.1.5) and do the
  work at start-up.
- **Expected emission shape.** `E_ALLOCATION_IN_STEADY_STATE at <line>:<col>`

### E_STACK_BOUND_EXCEEDED

- **Originating requirement.** R-14-NOALLOC-9, R-14-NOALLOC-6
- **Originating file.** `docs/spec/14_program.md` §14.5.
- **Meaning.** Under `memory_discipline = Static(...)`, the worst-case stack
  of a steady-state root (the steady-state function, a task body, a
  registered panic sink) exceeds the stack start-up reserves for it. The
  bound is the longest call path of frames, each at the size the code
  generator gives it, plus the room the stack check keeps free below every
  frame (R-15-CAT-8). It is computed at the link (`bravac --link`) from
  llc's frame sizes, the optimised modules' call graphs and the runtime's
  sidecar (`runtime.stack`, written by `rt.bat`). The message names the
  root, the bound and the call path. Hold less in frames (a smaller bounded
  value) or shorten the call path.
- **Expected emission shape.** `E_STACK_BOUND_EXCEEDED: the worst-case stack of <root> ...` (a link-time
  diagnostic with no source position).

### E_IMPORT_CYCLE

- **Originating requirement.** R-12-USE-6
- **Originating file.** `docs/spec/12_packages.md` §12.4.
- **Meaning.** The `use` graph between packages, parent and child
  included, has a cycle. The message lists the whole cycle, each edge
  with the file and line of its `use`.
- **Expected emission shape.** `E_IMPORT_CYCLE at <line>:<col>`

### E_SOURCE_FILE_NAME

- **Originating requirement.** R-12-DISK-7
- **Originating file.** `docs/spec/12_packages.md` §12.11.7 (not yet emitted).
- **Meaning.** A `.brava` file inside a package directory is not named
  `lower_snake.brava`.
- **Expected emission shape.** `E_SOURCE_FILE_NAME at <line>:<col>`

### E_ROOT_NOT_FOUND

- **Originating requirement.** R-14-MANIFEST-18
- **Originating file.** `docs/spec/14_program.md` §14.3.2.
- **Meaning.** A member of the manifest's `roots` set is an absolute path
  or names no directory relative to the program's source root.
- **Expected emission shape.** `E_ROOT_NOT_FOUND at <line>:<col>`

### E_IMAGE_IMPORT

- **Originating requirement.** R-16-EXT-5
- **Originating file.** `docs/spec/16_gateways.md` §16.1 (emitted by the
  link, `cmd/bravac/imports.go`).
- **Meaning.** The finished Windows image imports a C library or C-runtime
  routine (`memcpy`, `strlen`, `__chkstk`, `RtlMoveMemory`, ...) or a name
  no linked module declares with `is external`.
- **Expected emission shape.** `link: the image imports what no Brava code
  declares, or a routine Brava did not compile (R-16-EXT-5) [E_IMAGE_IMPORT]`
  followed by one line per import, `<dll>!<symbol> (<reason>)` (a link
  diagnostic: the image is removed).

### E_CALLBACK_VALUES_UNDECLARED

- **Originating requirement.** R-16-CB-18, R-14-MANIFEST-24
- **Originating file.** `docs/spec/16_gateways.md` §16.4.7 (emitted by the
  link, `cmd/bravac/callback_table.go`).
- **Meaning.** A unit of the program constructs callback values and the
  build declares none: the manifest states no `callback_values` and no
  `-callback-values` option is given, so the image's table of callback
  entry points would be empty.
- **Expected emission shape.** `link: <unit>.ll constructs callback values
  and the build declares none ... [E_CALLBACK_VALUES_UNDECLARED]` (a link
  diagnostic: it names a unit, not a source position).

### E_MEMORY_REGION_UNDECLARED

- **Originating requirement.** R-16-REGION-2, R-14-MANIFEST-25
- **Originating file.** `docs/spec/16_gateways.md` §16.4.8 (emitted by the
  link, `cmd/bravac/memory_region.go`).
- **Meaning.** A hosted program whose manifest selects
  `memory_discipline = Static(...)` (the fixed memory mode) is linked and the
  build declares no memory region: the manifest states no `memory_region` (or
  0) and no `-memory-region` option is given, so the image would have no
  fixed region to carve its values from. An `Unrestricted` program declares
  nothing (its `memory_region` is an optional ceiling).
- **Expected emission shape.** `link: the manifest's memory_discipline is
  Static, which needs a memory region ... [E_MEMORY_REGION_UNDECLARED]` (a
  link diagnostic: it names the build, not a source position).

### E_GLYPH

- **Originating requirement.** R-02-GLYPH-1, R-02-CODE-1
- **Originating file.** `docs/spec/02_types.md` §2.5.1, §2.5.2 (not yet emitted).
- **Meaning.** A variant's glyph is not one printable code point in NFC
  (two or more code points; whitespace, the space included; a format or
  control character), a glyph appears twice in one type, or a `code`
  enumeration lists a number that is not a Unicode scalar value.
- **Expected emission shape.** `E_GLYPH at <line>:<col>`

### E_GLYPH_NOT_MEMBER

- **Originating requirement.** R-02-GLYPH-4, R-02-CODE-3, R-02-CONV-9, R-02-SUBSET-4, R-17-ASCII-5
- **Originating file.** `docs/spec/02_types.md` §2.5.1, §2.5.2, §2.10 (not yet emitted).
- **Meaning.** A literal's code point is no glyph of a member of the
  expected type (`"GATTAXA"` as `List(Base)`); a literal of two or more
  glyphs, or `""`, where one member is expected (`c == "ab"`); a static
  literal conversion `Base("X")` naming no member; a static
  `CodePoint'code(0xD800)`, also as a bound of a subset of `CodePoint`
  (R-02-SUBSET-4); a literal with a code point outside a subset of
  `CodePoint` where a `List` of it is expected (`"café"` as an `Ascii`,
  R-17-ASCII-5).
- **Expected emission shape.** `E_GLYPH_NOT_MEMBER at <line>:<col>`

### E_EXCEPT

- **Originating requirement.** R-02-EXCEPT-1, R-02-EXCEPT-3
- **Originating file.** `docs/spec/02_types.md` §2.5.3 (not yet emitted).
- **Meaning.** An `except` set is empty or reaches outside the declared
  set, or `except` is applied to an integer range.
- **Expected emission shape.** `E_EXCEPT at <line>:<col>`

### E_LITERAL_CHARACTER

- **Originating requirement.** R-03-LITERAL-4
- **Originating file.** `docs/spec/03_strings.md` §3.1 (emitted by the scanner, `llvm_compiler/scan/scanner.go`).
- **Meaning.** A one-line string literal holds a whitespace character
  other than the space, a format character or a control character. Write
  the member by name and join it with `&` (`"a" & Tab & "b"`).
- **Expected emission shape.** `E_LITERAL_CHARACTER at <line>:<col>`

### E_LITERAL_NFC

- **Originating requirement.** R-03-LITERAL-5
- **Originating file.** `docs/spec/03_strings.md` §3.1 (emitted by the scanner, `llvm_compiler/scan/scanner.go`).
- **Meaning.** A string, format-string or glyph literal in the source is
  not in Unicode Normalisation Form C, judged by the tables pinned in
  `llvm_compiler/nfc` (Unicode 15.0.0). Write the composed form.
- **Expected emission shape.** `E_LITERAL_NFC at <line>:<col>`

### E_NAME_SKELETON

- **Originating requirement.** R-01-SKELETON-2, R-01-SKELETON-3
- **Originating file.** `docs/spec/01_lexical.md` §1.1.2 (not yet emitted).
- **Meaning.** Two different names of the same category whose skeletons (letters and digits,
  lowercased, underscores removed) are equal are visible in one scope (`Database` / `DataBase`,
  `half_way` / `halfway`), or two packages of one build have paths with equal skeletons segment by
  segment (`Net.HttpServer` / `Net.HTTPServer`). Both declarations are named.
- **Expected emission shape.** `E_NAME_SKELETON at <line>:<col>`

### E_NAME_SINGLE_CHARACTER

- **Originating requirement.** R-01-SHORT_NAME-1, R-01-SHORT_NAME-2
- **Originating file.** `docs/spec/01_lexical.md` §1.1 (not yet emitted).
- **Meaning.** A lowercase single-character name declared other than as a `for` loop variable or
  a function parameter (a local, field, function or package), a single capital letter declared
  other than as a type parameter (a constant such as `E`, a type, variant or parameter name), or the name `l`, `I` or `O` anywhere.
- **Expected emission shape.** `E_NAME_SINGLE_CHARACTER at <line>:<col>`

### E_DECIMAL_FRACTIONAL_EXPONENT

- **Originating requirement.** R-00-REALPOW-2 / §0.5
- **Originating file.** `docs/spec/00_general.md`; emission in `llvm_compiler/check/rule_real_exponent.go`.
- **Meaning.** The exponent of a `delta` (exact-decimal) base is not a non-negative integer
  literal (fractional, real-typed, negative or non-constant); the result would not be an exact
  decimal. Use approximate (`digits`) exponentiation for non-integer powers.
- **Expected emission shape.** `E_DECIMAL_FRACTIONAL_EXPONENT at <line>:<col>`

### E_NAMED_NUMBER_NON_NUMERIC

- **Originating requirement.** R-02-NAMEDNUM-2 / §2.12
- **Originating file.** `docs/spec/02_types.md`; emission in `llvm_compiler/check/rule_named_number.go`.
- **Meaning.** An untyped UPPERCASE binding (named-number form) has a non-numeric value
  (`DESIGNER = "Alice"`); named numbers are numeric only. Write the typed constant form
  (`DESIGNER: String = "Alice"`).
- **Expected emission shape.** `E_NAMED_NUMBER_NON_NUMERIC at <line>:<col>`

### E_PANIC_SINK_UNRESOLVED

- **Originating requirement.** R-15-FLOOR-4 / §15.8
- **Originating file.** `docs/spec/15_panic.md`; emission in `llvm_compiler/cmd/bravac/main.go`
  (link step). The compiler still also accepts the older `User(class_name)` form naming a `Panic_sink` class.
- **Meaning.** The manifest's `User(function_name)` floor sink does not name, by its dotted
  package-qualified name, a top-level function of type
  `function(PanicRecord) return SinkResult` in the program's package graph.
- **Expected emission shape.** `E_PANIC_SINK_UNRESOLVED: <detail>` (link time)

### E_QUANTIFIER_NESTED

- **Originating requirement.** R-09-QUANT-5 / §9.4.2
- **Originating file.** `docs/spec/09_expressions.md`; emission in `llvm_compiler/check/rule_quantifier.go`.
- **Meaning.** The body of a quantifier expression (`all x in xs: p` / `some x in xs: p`) holds
  another quantifier. The inner quantifier is written in a function the body calls.
- **Expected emission shape.** `E_QUANTIFIER_NESTED at <line>:<col>` (at the inner quantifier)

### E_QUERY_FROM_BINDER

- **Originating requirement.** R-09-QUERY-3 / §9.6.3
- **Originating file.** `docs/spec/09_expressions.md`; emission in `llvm_compiler/check/resolve.go`.
- **Meaning.** A `.from(name)` element binder in a query chain violates its form, position or
  arity.
- **Expected emission shape.** `E_QUERY_FROM_BINDER at <line>:<col>`

### E_QUERY_FUNC_PROJECTION

- **Originating requirement.** R-09-QUERY-10 / §9.6.2
- **Originating file.** `docs/spec/09_expressions.md`; emission in `llvm_compiler/check/rule_query_func_arg.go`.
- **Meaning.** A bare function name was passed as a query projection or predicate
  (`students.select(promote)`); Brava has no function-valued projection. Apply the function to
  the element (`select(promote(name))`).
- **Expected emission shape.** `E_QUERY_FUNC_PROJECTION at <line>:<col>`

### E_REDUNDANT_MATERIALISER

- **Originating requirement.** R-09-IDX-11 / §9.6.4
- **Originating file.** `docs/spec/09_expressions.md`; emission in `llvm_compiler/check/rule_materialiser.go`.
- **Meaning.** An explicit terminal materialiser (`.to_list()`, `.to_set()`, `.to_sequence()`,
  `.to_collection()`) whose result is bound into a concrete-collection slot; the target type
  already directs the collect.
- **Expected emission shape.** `E_REDUNDANT_MATERIALISER at <line>:<col>`

### E_COMPOUND_TARGET

- **Status.** Not emitted by the current compiler; kept so that older fixtures and reports remain readable.
- **Meaning.** Formerly: the left-hand side of a compound assignment was not a bare local identifier (`xs[i] += v`). A compound assignment `x op= e` is now shorthand for `x = x op (e)` (R-01-OP_COMPOUND-6).
- **Expected emission shape.** `E_COMPOUND_TARGET at <line>:<col>`

### E_PARSER_CYCLIC_RULE

- **Originating requirement.** R-17-GRAMMAR-4
- **Originating file.** `docs/spec/library/parse.md` §17.22.3 (not yet emitted).
- **Meaning.** A compile-time-evaluable grammar has a cyclic rule: a rule that can derive exactly
  itself with everything else on the path matching the empty text (`A = either(rule(A),
  text("x"))`). The diagnostic names the rule. The same defect in a grammar built at run time is
  `Err(ParseBuildError)` of kind `CyclicRule` from `Parse.build`, never a panic.
- **Expected emission shape.** `E_PARSER_CYCLIC_RULE at <line>:<col>`

### E_PARSER_RULE_IN_EXCEPT

- **Originating requirement.** R-17-PARSE-28
- **Originating file.** `docs/spec/library/parse.md` §17.22.1.
- **Meaning.** A compile-time-evaluable parser has an exclusion `except(a, b)` whose excluded
  operand `b` refers to a rule. `b` must be rule-free (a regular language), so that `a` minus `b`
  stays context-free. The same defect in a parser built at run time is `Err(ParseBuildError)` of
  kind `RuleInExcept` from `Parse.build`, never a panic.
- **Expected emission shape.** `E_PARSER_RULE_IN_EXCEPT at <line>:<col>`

### E_PARSER_TOO_LARGE

- **Originating requirement.** R-17-PARSE-24
- **Originating file.** `docs/spec/library/parse.md` §17.22.1 (not yet emitted).
- **Meaning.** A compile-time-evaluable parser larger than `MAX_PARSER_SIZE` nodes, its grammar
  closure included (e.g. `between(p, 0, n)` with an astronomically large
  `n`). The same defect in a parser built at run time is `Err(ParseBuildError)` of kind
  `TooLarge` from `Parse.build`, never a panic.
- **Expected emission shape.** `E_PARSER_TOO_LARGE at <line>:<col>`

### E_PARSER_UNPRODUCTIVE_RULE

- **Originating requirement.** R-17-GRAMMAR-9
- **Originating file.** `docs/spec/library/parse.md` §17.22.3 (not yet emitted).
- **Meaning.** A compile-time-evaluable grammar has an unproductive rule: a rule that derives
  no finite string (`A = char("x") & rule(A)`). The diagnostic names the rule. The same defect
  in a grammar built at run time is `Err(ParseBuildError)` of kind `UnproductiveRule` from
  `Parse.build`, never a panic.
- **Expected emission shape.** `E_PARSER_UNPRODUCTIVE_RULE at <line>:<col>`

### E_POSITION_ESCAPE

- **Originating requirement.** R-02-POS-7
- **Originating file.** `docs/spec/02_types.md` §2.13 (not yet emitted).
- **Meaning.** A position type (`Position(xs)`, `@Position(xs)`, `Range(Position(xs))`) is used
  other than as the type of a local binding, a `for` variable, a parameter, a function result or
  a yield element: as a group or class field, a collection element, a `Map` key or value, a
  channel or panic payload, or a capture of a nested function. Store the widened `Integral`
  instead and narrow it back with `Position(xs)'try(n)`.
- **Expected emission shape.** `E_POSITION_ESCAPE at <line>:<col>`

### E_POSITION_STALE

- **Originating requirement.** R-02-POS-6
- **Originating file.** `docs/spec/02_types.md` §2.13 (not yet emitted).
- **Meaning.** A `Position(xs)` binding is read after it died: on some path since it was
  produced, `xs` was assigned (other than by an element update `xs[p] = v`), lent (`f(mutable
  xs)`) or moved out. A position is valid only for the value of `xs` it was produced from; the
  rule is the dead-binding rule of R-00-MUTABLE-20 (dead on any path is dead). Assigning a
  position of the current value makes the binding live again.
- **Expected emission shape.** `E_POSITION_STALE at <line>:<col>`

### E_KERNEL_NOT_STATIC

- **Originating requirement.** R-11-KERNEL-1
- **Originating file.** `docs/spec/11_functions.md` §11.13 and `docs/spec/library/kernel.md` §17.48; emitted by `llvm_compiler/check/kernel*.go`.
- **Meaning.** `Kernel.shader` is not the initialiser of a package constant, or its argument does not name a top-level function. The message names the kernel function and the chain of calls from it.
- **Expected emission shape.** `E_KERNEL_NOT_STATIC at <line>:<col>`

### E_KERNEL_SIGNATURE

- **Originating requirement.** R-11-KERNEL-2
- **Originating file.** `docs/spec/11_functions.md` §11.13 and `docs/spec/library/kernel.md` §17.48; emitted by `llvm_compiler/check/kernel*.go`.
- **Meaning.** A kernel function does not take `(PixelPoint, K)` and return `Pixel`, has a `mutable` parameter, or is not pure with `panics none`. The message names the kernel function and the chain of calls from it.
- **Expected emission shape.** `E_KERNEL_SIGNATURE at <line>:<col>`

### E_KERNEL_TYPE

- **Originating requirement.** R-11-KERNEL-3, R-17-KERNEL-9
- **Originating file.** `docs/spec/11_functions.md` §11.13 and `docs/spec/library/kernel.md` §17.48; emitted by `llvm_compiler/check/kernel*.go`.
- **Meaning.** A value in a kernel has an ineligible type (a `digits` type, a growable collection, a reference, a class other than `Raster`, a function value, a `Releasable`, `Integral`, a `Raster` not a direct member of the input, more than `MAX_TEXTURES` textures, a `BoundedList` above `MAX_TABLE`), with the reason. The message names the kernel function and the chain of calls from it.
- **Expected emission shape.** `E_KERNEL_TYPE at <line>:<col>`

### E_KERNEL_CALL

- **Originating requirement.** R-11-KERNEL-4, R-11-KERNEL-7, R-17-KERNEL-8
- **Originating file.** `docs/spec/11_functions.md` §11.13 and `docs/spec/library/kernel.md` §17.48; emitted by `llvm_compiler/check/kernel*.go`.
- **Meaning.** A kernel makes a call or uses a construct it may not: a function value, a nested function, a gateway, separate or external function, a call statement, `say`, or a Core operation outside the kernel library (or one whose kernel translation is not yet written). The message names the kernel function and the chain of calls from it.
- **Expected emission shape.** `E_KERNEL_CALL at <line>:<col>`

### E_KERNEL_RECURSION

- **Originating requirement.** R-11-KERNEL_ACYCLIC-4
- **Originating file.** `docs/spec/11_functions.md` §11.13 and `docs/spec/library/kernel.md` §17.48; emitted by `llvm_compiler/check/kernel*.go`.
- **Meaning.** The call graph from a kernel function has a cycle. The message names the kernel function and the chain of calls from it.
- **Expected emission shape.** `E_KERNEL_RECURSION at <line>:<col>`

### E_KERNEL_LOOP

- **Originating requirement.** R-11-KERNEL-6
- **Originating file.** `docs/spec/11_functions.md` §11.13 and `docs/spec/library/kernel.md` §17.48; emitted by `llvm_compiler/check/kernel*.go`.
- **Meaning.** A kernel has a `while` or `loop`, a labelled loop or exit, a loop over several variables, or a `for` without a static bound or step. The message names the kernel function and the chain of calls from it.
- **Expected emission shape.** `E_KERNEL_LOOP at <line>:<col>`

### E_KERNEL_WORK

- **Originating requirement.** R-11-KERNEL_WORK-6
- **Originating file.** `docs/spec/11_functions.md` §11.13 and `docs/spec/library/kernel.md` §17.48; emitted by `llvm_compiler/check/kernel*.go`.
- **Meaning.** The static work bound of one call of the kernel is above `MAX_STEPS`. The message names the kernel function and the chain of calls from it.
- **Expected emission shape.** `E_KERNEL_WORK at <line>:<col>`

### E_KERNEL_WIDTH

- **Originating requirement.** R-11-KERNEL-5
- **Originating file.** `docs/spec/11_functions.md` §11.13 and `docs/spec/library/kernel.md` §17.48; emitted by `llvm_compiler/check/kernel*.go`.
- **Meaning.** An intermediate or stored value of a kernel lies outside both 32-bit ranges, with its worst case. The message names the kernel function and the chain of calls from it.
- **Expected emission shape.** `E_KERNEL_WIDTH at <line>:<col>`

