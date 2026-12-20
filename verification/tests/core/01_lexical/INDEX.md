# 1. Lexical elements: fixture index

One row per normative rule `R-01-*` of the specification, in document order. The chapter is [`docs/spec/01_lexical.md`](../../../../docs/spec/01_lexical.md); rules of this chapter that live in a library reference page link to that page.

- **Category** is the rule's kind as tagged in the specification: `normal` (a program must be accepted and behave as stated), `robust` (a program must be rejected with the named diagnostic), `runtime` (a program must panic as stated), and `boundary` or `structural` where the rule says so.
- **Diagnostic** is the code or panic group the rule names, if any. Codes are listed in [`diagnostic_codes.md`](../../../diagnostic_codes.md).
- **Fixtures** are the files in the rule's directory. By convention `pos.brava` must be accepted and `neg.brava` must be rejected; each file's `#@` header states exactly what is expected of it. A trailing `/` marks a directory of packages or data the fixtures use.
- **Rule** is the first sentence of the rule's text; the specification is authoritative.

77 rules; 74 have a fixture directory here.

| Rule | Category | Diagnostic | Fixtures | Rule text |
|---|---|---|---|---|
| [R-01-IDENT_CASE-1](R-01-IDENT_CASE-1/README.md) | normal | — | `adjacent_type_position.brava`, `pos.brava`, `run_param_label_names.brava` | **Variables, functions and parameters** contain no uppercase letter — `counter`, `c1`, `utf8_length`, `half_way_point`. |
| [R-01-IDENT_CASE-2](R-01-IDENT_CASE-2/README.md) | normal | — | `adjacent_lowercase_not_constant.brava`, `pos.brava` | **Constants** contain no lowercase letter — `PI`, `RATE_44100`, `D2`, `HALF_WAY_POINT`. |
| R-01-IDENT_CASE-10 | normal | — | — | **Type-category names** — types, classes, groups, contracts, packages, gateways, union variants, enumeration literals, units and scales (§2.14) — begin with an uppercase letter, contain a lowercase letter and contain … |
| [R-01-IDENT_CASE-11](R-01-IDENT_CASE-11/README.md) | normal | — | `run_digits_do_not_change_case.brava` | **Classification is by letters.** The category is decided by the name's letters (A–Z, a–z) only. |
| [R-01-IDENT_CASE-12](R-01-IDENT_CASE-12/README.md) | normal | — | `pos.brava` | **Consecutive capitals are allowed** in type-category names. |
| [R-01-IDENT_CASE-13](R-01-IDENT_CASE-13/README.md) | robust | `E_LEX_CASE` | `neg_word_param.brava` | **A single capital letter names a type parameter, and nothing else**. |
| [R-01-IDENT_CASE-7](R-01-IDENT_CASE-7/README.md) | robust | `E_LEX_CASE` | `adjacent_pascal_case_type.brava`, `boundary_snake_case_ok.brava`, `neg.brava`, `neg_underscore_type.brava` | A name that fits no category is rejected at its definition site. |
| [R-01-IDENT_CASE-8](R-01-IDENT_CASE-8/README.md) | robust | `E_LEX_CASE` | `adjacent_d435_camera_type_ok.brava`, `boundary_constant_ok.brava`, `neg.brava` | A name of two or more characters with no lowercase letter (e.g. |
| [R-01-UNDERSCORE-1](R-01-UNDERSCORE-1/README.md) | robust | `E_LEX_CASE` | `neg_double.brava`, `neg_leading.brava` | **Underscore hygiene.** In variable, function and constant names an underscore appears only singly, between two letters or digits. |
| [R-01-SHORT_NAME-1](R-01-SHORT_NAME-1/README.md) | robust | `E_NAME_SINGLE_CHARACTER` | `neg_constant.brava`, `neg_field.brava`, `neg_function.brava`, `neg_local.brava`, `pos_loop_var_and_param.brava` | **Single-character names** are of two kinds. |
| [R-01-SHORT_NAME-2](R-01-SHORT_NAME-2/README.md) | robust | `E_NAME_SINGLE_CHARACTER` | `neg_loop_var_l.brava`, `neg_param_l.brava` | `l`, `I` and `O` are never legal names, not even as loop variables, parameters or type parameters. |
| [R-01-DISCARD-1](R-01-DISCARD-1/README.md) | normal | — | `adjacent_underscore_in_identifier.brava`, `pos.brava` | A single underscore `_` is a reserved lexical token meaning "discard this value". |
| [R-01-DISCARD-2](R-01-DISCARD-2/README.md) | normal | — | `adjacent_named_lhs.brava`, `pos.brava` | `_` is legal as the left-hand side of an assignment. |
| [R-01-DISCARD-3](R-01-DISCARD-3/README.md) | normal | — | `adjacent_named_destructure.brava`, `pos.brava` | `_` is legal as any target in a destructuring assignment. |
| [R-01-DISCARD-4](R-01-DISCARD-4/README.md) | normal | — | `adjacent_named_for_var.brava`, `pos.brava` | `_` is legal as the variable in a `for` loop when the index is not used. |
| [R-01-DISCARD-5](R-01-DISCARD-5/README.md) | robust | `E_LEX_RESERVED` | `adjacent_underscore_in_identifier.brava`, `boundary_assignment_only.brava`, `neg.brava` | Reading `_` in any expression position is a compile error. |
| R-01-SKELETON-1 | normal | — | — | A name's **skeleton** is its letters and digits, lowercased, with underscores removed. |
| [R-01-SKELETON-2](R-01-SKELETON-2/README.md) | robust | `E_NAME_SKELETON` | `neg_locals.brava`, `neg_types.brava`, `pos_categories.brava` | **One skeleton per category in a scope.** Two different names of the same category (R-01-IDENT_CASE-1/-2/-10) whose skeletons are equal may not both be visible in one scope. |
| R-01-SKELETON-3 | robust | `E_NAME_SKELETON` | — | **Packages: the whole build.** For packages the scope is the whole build. |
| [R-01-SKELETON-4](R-01-SKELETON-4/README.md) | normal | — | `run_bare_glyph_case.brava` | **Bare glyphs have no skeleton.** A bare-glyph variant (`"A"`, R-02-GLYPH-2) is named by its quoted literal, which is not an identifier. |
| [R-01-COMMENT-1](R-01-COMMENT-1/README.md) | normal | — | `adjacent_hash_in_string.brava`, `pos.brava` | Comments use the `#` token and extend to the end of the line. |
| [R-01-COMMENT-2](R-01-COMMENT-2/README.md) | normal | — | `adjacent_slashstar_in_string.brava`, `pos.brava` | There is no block-comment syntax. |
| [R-01-COMMENT-3](R-01-COMMENT-3/README.md) | normal | — | `adjacent_math_remainder.brava`, `pos.brava` | `#` has no other parse in Brava (no operator role. |
| [R-01-NUMLIT_GROUP-1](R-01-NUMLIT_GROUP-1/README.md) | normal | — | `adjacent_no_underscores.brava`, `pos.brava` | Underscores group digits in numeric literals for readability. |
| [R-01-NUMLIT_GROUP-2](R-01-NUMLIT_GROUP-2/README.md) | robust | `E_LEX_NUM_UNDERSCORE` | `adjacent_unprefixed_decimal.brava`, `boundary_valid_grouping.brava`, `neg.brava` | Underscore grouping is **strict and base-aware** — non-conforming literals are compile errors. |
| [R-01-NUMLIT_DEC-1](R-01-NUMLIT_DEC-1/README.md) | normal | — | `adjacent_short_leftmost.brava`, `pos.brava` | Decimal integers and reals group their digits in **threes**, right-aligned from the units (or from the decimal point, on each side). |
| [R-01-NUMLIT_DEC-2](R-01-NUMLIT_DEC-2/README.md) | robust | `E_LEX_NUM_UNDERSCORE` | `adjacent_short_left_only.brava`, `boundary_valid_groups.brava`, `neg.brava` | A decimal literal with a non-leftmost group whose length is not exactly three digits (e.g. |
| [R-01-NUMLIT_DEC-3](R-01-NUMLIT_DEC-3/README.md) | robust | `E_LEX_NUM_UNDERSCORE` | `adjacent_separated_underscores.brava`, `boundary_single_underscore.brava`, `neg.brava` | A decimal literal with consecutive underscores (e.g. |
| [R-01-NUMLIT_DEC-4](R-01-NUMLIT_DEC-4/README.md) | robust | `E_LEX_NUM_UNDERSCORE` | `adjacent_no_underscores.brava`, `boundary_internal_underscore.brava`, `neg.brava` | A decimal literal beginning or ending with an underscore (e.g. |
| [R-01-NUMLIT_HEX-1](R-01-NUMLIT_HEX-1/README.md) | normal | — | `adjacent_no_groups.brava`, `pos.brava` | Hexadecimal literals use the `0x` prefix and group their digits in **fours**, right-aligned from the least-significant nibble. |
| [R-01-NUMLIT_HEX-2](R-01-NUMLIT_HEX-2/README.md) | normal | — | `adjacent_mixed_case.brava`, `pos.brava` | Hex digits are case-insensitive (`0xff ≡ 0xFF`). |
| [R-01-NUMLIT_HEX-3](R-01-NUMLIT_HEX-3/README.md) | robust | `E_LEX_NUM_UNDERSCORE` | `adjacent_short_left_only.brava`, `boundary_valid_nibble_groups.brava`, `neg.brava` | A hexadecimal literal with a non-leftmost group whose length is not exactly four digits (e.g. |
| [R-01-NUMLIT_HEX-4](R-01-NUMLIT_HEX-4/README.md) | robust | `E_LEX_NUM_UNDERSCORE` | `adjacent_internal_underscore_ok.brava`, `boundary_no_underscore_after_prefix.brava`, `neg.brava` | A hexadecimal literal with an underscore immediately following the `0x` prefix (e.g. |
| [R-01-NUMLIT_BIN-1](R-01-NUMLIT_BIN-1/README.md) | normal | — | `adjacent_no_groups.brava`, `pos.brava` | Binary literals use the `0b` prefix and group their digits in **fours**, right-aligned from the LSB nibble. |
| [R-01-NUMLIT_OCT-1](R-01-NUMLIT_OCT-1/README.md) | normal | — | `adjacent_no_groups.brava`, `pos.brava` | Octal literals use the `0o` prefix and group their digits in **threes**, right-aligned from the LSB. |
| [R-01-NUMLIT_TYPE-1](R-01-NUMLIT_TYPE-1/README.md) | normal | — | `adjacent_different_target_types.brava`, `pos.brava` | Numeric literals carry no inherent type. They acquire one from context — the declared type of the binding, the expected parameter type, the type of the other operand in mixed arithmetic. |
| [R-01-NUMLIT_TYPE-2](R-01-NUMLIT_TYPE-2/README.md) | normal | — | `adjacent_explicit_context.brava`, `pos.brava` | With no context, an integer literal is a static `Integral` (§2.2). |
| [R-01-NUMLIT_TYPE-3](R-01-NUMLIT_TYPE-3/README.md) | robust | `E_TYPE` | `adjacent_integer_literal_ok.brava`, `boundary_real_with_context.brava`, `neg.brava` | A real literal that lands in no context is a compile error. |
| [R-01-NUMLIT_TYPE-4](R-01-NUMLIT_TYPE-4/README.md) | robust | `E_NAME_AMBIGUOUS` | `adjacent_single_overload.brava`, `boundary_explicit_conversion.brava`, `neg.brava` | Ambiguous overload resolution on a literal (`process(0)` where `process` exists with parameter types `Index` and `Score`) is a compile error. |
| [R-01-NUMLIT_TYPE-5](R-01-NUMLIT_TYPE-5/README.md) | normal | — | `neg.brava`, `neg_digits.brava`, `neg_subtype.brava`, `pos.brava` | Real-typed range bounds in `delta D a..b` and `digits N a..b` declarations accept real literals in decimal-point or exponent form. |
| [R-01-NUMLIT_TYPE-6](R-01-NUMLIT_TYPE-6/README.md) | normal | — | `adjacent_conversion_ok.brava`, `neg_arg.brava`, `neg_arith.brava`, `neg_compare.brava`, `neg_compound.brava`, `neg_ctor_field.brava`, `neg_field_default.brava`, `neg_init.brava`, `neg_return.brava`, `pos.brava` | Every real-typed position accepts a real literal — initialisers, group member defaults, operands, arguments, returns. |
| [R-01-CHAR_STR-5](R-01-CHAR_STR-5/README.md) | normal | — | `neg_char_literal.brava` | **No character literals.** Brava has one quoted literal form, `"..."`, and no escapes. |
| [R-01-CHAR_STR-2](R-01-CHAR_STR-2/README.md) | normal | — | `adjacent_quote_inside_text.brava`, `pos.brava` | A doubled double quote `""""` inside a string literal embeds a single literal `"` character. |
| [R-01-CHAR_STR-6](R-01-CHAR_STR-6/README.md) | normal | — | `run_nonliteral_codepoints.brava` | A code point that cannot be written in a literal (R-03-LITERAL-4) is named (`Tab`, `LineFeed`) or given by number with `CodePoint'code(n)` (R-02-CODE-3), which is checked at compile time for a static `n`. |
| [R-01-OP_ASSIGN-1](R-01-OP_ASSIGN-1/README.md) | normal | — | `adjacent_assignment_only.brava`, `pos.brava` | `=` appears in declarations, assignment statements, named arguments in function calls, and key-value pairs in collection construction. |
| [R-01-NEQ-1](R-01-NEQ-1/README.md) | robust | `E_NEQ_OPERATOR` | `boundary_neq_spelling.brava`, `neg.brava`, `neg_statement_slash_eq.brava` | Inequality is spelled `<>`. The Ada/C-style `/=` used in a comparison (expression) position is rejected with `E_NEQ_OPERATOR`, directing the programmer to `<>`. |
| [R-01-OP_ARITH-1](R-01-OP_ARITH-1/README.md) | normal | — | `adjacent_exact_decimal.brava`, `pos.brava`, `run_delta_integer_product.brava`, `run_delta_whole_literal_product.brava` | `+`, `-`, `*` are applicable to integers, range subtypes, delta (fixed-point exact-decimal), and digits (IEEE-float) reals. |
| [R-01-OP_ARITH-2](R-01-OP_ARITH-2/README.md) | normal | — | `adjacent_approximate_divide.brava`, `pos.brava` | `/` is **real division only** — applicable to digits (float) and delta (exact-decimal) operands. |
| [R-01-OP_ARITH-3](R-01-OP_ARITH-3/README.md) | robust | `E_TYPE` | `adjacent_real_divide_ok.brava`, `boundary_use_math_quotient.brava`, `neg.brava` | `/` applied to integer or range operands produces a compile error directing the programmer to `Math.quotient` or `Math.remainder`. |
| [R-01-OP_ARITH-4](R-01-OP_ARITH-4/README.md) | normal | — | `adjacent_chained_exponent.brava`, `pos.brava` | `**` is exponentiation; right-associative. |
| [R-01-OP_ARITH-5](R-01-OP_ARITH-5/README.md) | normal | — | `adjacent_real_divide_does_not_use.brava`, `pos.brava` | Integer quotient and remainder are functions in package `Math` (§17.4) — `Math.quotient(a, b)` and `Math.remainder(a, b)`. |
| [R-01-OP_ARITH-6](R-01-OP_ARITH-6/README.md) | robust | `E_UNPROVEN` | `adjacent_remainder_nonzero.brava`, `boundary_nonzero_divisor.brava`, `pos.brava` | `Math.quotient(a, b)` and `Math.remainder(a, b)` require `b <> 0`, a proof obligation at the call site (R-09-DIV-2). |
| [R-01-OP_ARITH-7](R-01-OP_ARITH-7/README.md) | normal | — | `adjacent_quotient_separate.brava`, `pos.brava` | `Math.remainder` is Euclidean (result always in `0..\|b\|-1`). |
| [R-01-OP_COMPOUND-6](R-01-OP_COMPOUND-6/README.md) | normal | — | `neg_delta_precision.brava`, `pos_shorthand.brava` | `+=`, `-=`, `*=`, `**=` and `&=` are shorthand for the plain assignment. |
| [R-01-OP_FLOAT_EQ-1](R-01-OP_FLOAT_EQ-1/README.md) | robust | `E_FLOAT_EQUALITY` | `adjacent_exact_decimal_eq_ok.brava`, `boundary_comparison_ok.brava`, `neg.brava` | `==` and `<>` are not permitted on IEEE-float (`digits N`) types (see §2.4.2) — use `Real.is_close(a, b, tolerance = ...)` from package `Math`. |
| [R-01-OP_CHAIN-1](R-01-OP_CHAIN-1/README.md) | robust | `E_COMPARE_CHAIN` | `adjacent_single_comparison.brava`, `boundary_explicit_and.brava`, `neg.brava` | Comparisons are **non-chaining**: `a < b < c` is a syntax error. |
| [R-01-OP_BOOL-1](R-01-OP_BOOL-1/README.md) | normal | — | `adjacent_or_xor_chain.brava`, `pos.brava` | `not` is a unary prefix operator. `and`, `or`, `xor`, `implies` are binary infix operators sitting at a single precedence tier. |
| [R-01-OP_BOOL-2](R-01-OP_BOOL-2/README.md) | robust | `E_TYPE` | `adjacent_single_operator.brava`, `boundary_parens_disambiguate.brava`, `neg.brava` | **Mixing** two of `{and, or, xor}` in one expression without explicit parentheses is a syntax error. |
| [R-01-OP_BOOL-3](R-01-OP_BOOL-3/README.md) | normal | — | `adjacent_constant_operands.brava`, `pos.brava` | `and` and `or` short-circuit (left to right). |
| [R-01-OP_BOOL-4](R-01-OP_BOOL-4/README.md) | robust | `E_TYPE` | `neg_not_integer.brava`, `neg_type_param.brava` | The operands of `not`, `and`, `or`, `xor` and `implies` are Boolean. |
| [R-01-OP_SYMBOL-1](R-01-OP_SYMBOL-1/README.md) | normal | — | `pos.brava` | `&` — concatenation of ordered sequences (String, List, Parser-sequence). |
| [R-01-BITS_PKG-1](R-01-BITS_PKG-1/README.md) | normal | — | `adjacent_shift_functions.brava`, `pos.brava` | Bit-level operations are not operators in Brava. |
| [R-01-BITS_PKG-2](R-01-BITS_PKG-2/README.md) | normal | — | `adjacent_byte_type.brava`, `pos.brava` | Applicable types are `Byte` and bounded integer range types. |
| [R-01-BITS_PKG-3](R-01-BITS_PKG-3/README.md) | robust | `E_UNPROVEN` | `adjacent_zero_shift_ok.brava`, `boundary_shift_at_limit.brava`, `pos.brava` | The shift amount passed to `shift_left` or `shift_right` must be a non-negative `Integral` and strictly less than the bit width of the left operand (`require`). |
| [R-01-BITS_PKG-4](R-01-BITS_PKG-4/README.md) | normal | — | `adjacent_bounded_subtype.brava`, `pos.brava` | `shift_right` is logical (zero-fill) on a type whose lower bound is non-negative (`Byte` included) and arithmetic (sign-extend) on a type with a negative lower bound. |
| [R-01-BITS_PKG-5](R-01-BITS_PKG-5/README.md) | normal | — | `adjacent_unbounded_byte.brava`, `pos.brava` | Results on bounded range subtypes are range-checked. |
| [R-01-BITS_PKG-6](R-01-BITS_PKG-6/README.md) | normal | — | `adjacent_shift_rewrite.brava`, `pos.brava` | Compound bitwise-assignment forms are gone. |
| [R-01-OP_OVERLOAD-1](R-01-OP_OVERLOAD-1/README.md) | normal | — | `adjacent_class_without_overload.brava`, `pos.brava`, `run_class_arith.brava` | Classes may define these operators as functions. |
| [R-01-OP_OVERLOAD-2](R-01-OP_OVERLOAD-2/README.md) | robust | `E_FLOAT_EQUALITY` | `adjacent_ordered_cmp_on_approx.brava`, `boundary_exact_decimal_eq.brava`, `neg.brava` | IEEE-float types have no `==` or `<>` (§2.4.2), so an approximate value cannot be a class's `equality_key`, nor an `order_key` that also gives the class its equality. |
| [R-01-RESERVED-1](R-01-RESERVED-1/README.md) | normal | — | `adjacent_lookalike_identifier.brava`, `pos.brava` | The following are reserved words: `and`, `assert`, `callback`, `case`, `class`, `constructor`, `contract`, `delta`, `digits`, `else`, `elsif`, `end`, `ensure`, `exit`, `external`, `for`, `from`, `function`, … |
| [R-01-CONTEXTUAL-1](R-01-CONTEXTUAL-1/README.md) | normal | — | `adjacent_next_identifier.brava`, `pos.brava`, `pos_provides_identifier.brava`, `pos_unit_words.brava` | **Contextual keywords** are words with a keyword meaning only in one syntactic position. |
| [R-01-RESERVED-2](R-01-RESERVED-2/README.md) | robust | `E_LEX_RESERVED` | `adjacent_keyword_in_keyword_position.brava`, `boundary_renamed_identifier.brava`, `neg.brava` | A reserved word used as an identifier (variable, parameter, function, type, package, contract name) is rejected. |
| [R-01-REMOVED-1](R-01-REMOVED-1/README.md) | robust | `E_LEX_REMOVED_KEYWORD` | `manifest.brava`, `neg.brava`, `neg_implements.brava`, `pos.brava` | The following words were removed from the language. |
| [R-01-STMT_BOUND-1](R-01-STMT_BOUND-1/README.md) | normal | — | `adjacent_continuation_line.brava`, `pos.brava` | Brava uses no semicolons. |
| [R-01-STMT_BOUND-2](R-01-STMT_BOUND-2/README.md) | normal | — | `adjacent_end_token_terminates.brava`, `pos.brava` | The lexer inserts an implicit terminator when the last token on a line *can* end a statement — an identifier, literal, `)`, `]`, `end`, `TRUE`, `FALSE`, `NONE`. |
| [R-01-STMT_BOUND-3](R-01-STMT_BOUND-3/README.md) | normal | — | `adjacent_concat_continuation.brava`, `pos.brava` | Operators that cannot end a statement (binary `+`, `*`, `&`, `==`, `and`, etc.) keep the next physical line continuing the same statement. |
| [R-01-STMT_BOUND-4](R-01-STMT_BOUND-4/README.md) | robust | `E_TYPE` | `adjacent_single_line_expr.brava`, `boundary_operator_at_eol.brava`, `neg.brava` | Continuation operators must appear at the **end** of the previous line, not at the start of the next. |

## Further fixture directories

These directories are named for a rule id that is not, or is no longer, a rule comment in the specification (the rule was renumbered, merged or retired, or the directory groups extra cases). The rule each one tests is the `#@spec` line of its fixtures.

| Directory | Tests (`#@spec`) | Fixtures |
|---|---|---|
| [R-01-CHAR_STR-1](R-01-CHAR_STR-1/README.md) | R-01-CHAR_STR-1 (the directory's own id is retired) | `adjacent_multichar_string.brava`, `pos.brava` |
| [R-01-CHAR_STR-3](R-01-CHAR_STR-3/README.md) | R-01-CHAR_STR-3 (the directory's own id is retired) | `adjacent_ascii_via_string_literal.brava`, `pos.brava` |
| [R-01-CHAR_STR-4](R-01-CHAR_STR-4/README.md) | R-01-CHAR_STR-4 (the directory's own id is retired) | `adjacent_ascii_range.brava`, `boundary_max_codepoint.brava`, `pos.brava`, `run_out_of_range_prove_off.brava` |
| [R-01-COV-DRV-CLSOP](R-01-COV-DRV-CLSOP/README.md) | R-01-OP_OVERLOAD-1 | `pos.brava` |
| [R-01-COV-REALCTX](R-01-COV-REALCTX/README.md) | R-01-NUMLIT_TYPE-6 | `neg_field_default.brava`, `neg_named_arg.brava`, `neg_return.brava`, `neg_subtype_bound.brava`, `pos_pow_carveout.brava` |
| [R-01-COV-REMOVED](R-01-COV-REMOVED/README.md) | R-01-REMOVED-1 | `neg_spawn.brava`, `neg_subtype.brava` |
| [R-01-FIX-NONEIDENT](R-01-FIX-NONEIDENT/README.md) | R-01-RESERVED-1, R-01-CONTEXTUAL-1 | `pos.brava` |
| [R-01-IDENT_CASE-3](R-01-IDENT_CASE-3/README.md) | R-01-IDENT_CASE-3 (the directory's own id is retired) | `adjacent_all_upper_is_constant.brava`, `pos.brava` |
| [R-01-IDENT_CASE-4](R-01-IDENT_CASE-4/README.md) | R-01-IDENT_CASE-4 (the directory's own id is retired) | `adjacent_d435_camera_type.brava`, `pos.brava` |
| [R-01-IDENT_CASE-5](R-01-IDENT_CASE-5/README.md) | R-01-IDENT_CASE-5 (the directory's own id is retired) | `adjacent_singleletter_type_param.brava`, `pos.brava` |
| [R-01-IDENT_CASE-6](R-01-IDENT_CASE-6/README.md) | R-01-IDENT_CASE-6 (the directory's own id is retired) | `adjacent_constant_two_caps.brava`, `boundary_single_cap.brava`, `neg.brava` |
| [R-01-IDENT_CASE-9](R-01-IDENT_CASE-9/README.md) | R-01-IDENT_CASE-9 (the directory's own id is retired) | `pos.brava` |

## Generated type-matrix fixtures

These directories are generated (their fixtures say so in their header): one program skeleton is expanded across a set of scalar types (integer ranges, `Byte`, `delta`, `digits`, subranges and others) and positions (a constant, a field, a collection element, a constructor argument and others), so that a rule is checked for every type it covers and not only the one a hand-written fixture happens to use. Each generated program computes its own expected output. Their header says not to edit them by hand.

| Family | Tests (`#@spec`) | Directories |
|---|---|---|
| `R-01-STRCP-MX-*` | R-01-CHAR_STR-3 | 8 |
