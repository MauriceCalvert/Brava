# 3. Strings: fixture index

One row per normative rule `R-03-*` of the specification, in document order. The chapter is [`docs/spec/03_strings.md`](../../../../docs/spec/03_strings.md); rules of this chapter that live in a library reference page link to that page.

- **Category** is the rule's kind as tagged in the specification: `normal` (a program must be accepted and behave as stated), `robust` (a program must be rejected with the named diagnostic), `runtime` (a program must panic as stated), and `boundary` or `structural` where the rule says so.
- **Diagnostic** is the code or panic group the rule names, if any. Codes are listed in [`diagnostic_codes.md`](../../../diagnostic_codes.md).
- **Fixtures** are the files in the rule's directory. By convention `pos.brava` must be accepted and `neg.brava` must be rejected; each file's `#@` header states exactly what is expected of it. A trailing `/` marks a directory of packages or data the fixtures use.
- **Rule** is the first sentence of the rule's text; the specification is authoritative.

53 rules; 50 have a fixture directory here.

| Rule | Category | Diagnostic | Fixtures | Rule text |
|---|---|---|---|---|
| [R-03-LITERAL-1](R-03-LITERAL-1/README.md) | normal | — | `pos.brava` | String literals are enclosed in double quotes. |
| [R-03-LITERAL-2](R-03-LITERAL-2/README.md) | normal | — | `pos.brava` | There are no escape sequences. Backslash and other special characters are literal inside a string. |
| [R-03-LITERAL-3](R-03-LITERAL-3/README.md) | normal | — | `pos.brava` | A literal double quote inside a string is represented by two consecutive double quotes (`""`). |
| [R-03-LITERAL-4](R-03-LITERAL-4/README.md) | robust | `E_LITERAL_CHARACTER` | `neg_format.brava`, `neg_multiline_tab.brava`, `neg_tab.brava`, `pos.brava` | **What a literal may contain.** A one-line string literal holds printable code points and the space character (U+0020), judged by the general-category table the standard library pins with its Unicode version (§17.3, … |
| [R-03-LITERAL-5](R-03-LITERAL-5/README.md) | robust | `E_LITERAL_NFC` | `neg.brava`, `neg_format.brava`, `neg_order.brava`, `pos.brava` | **Literals are in NFC.** The compiler is the gateway for source text. |
| [R-03-LITERAL-6](R-03-LITERAL-6/README.md) | normal | — | `run_literal_context.brava` | **A literal takes its type from context**. |
| [R-03-CONTROL-1](R-03-CONTROL-1/README.md) | normal | — | `pos.brava` | Control and whitespace characters are named members of `Core`'s `CodePoint` (R-02-CODE-2). |
| [R-03-CONTROL-2](R-03-CONTROL-2/README.md) | normal | — | `pos.brava`, `run_prove_line_endings.brava` | `StringOps` exports two line-ending strings. |
| [R-03-CONCAT-1](R-03-CONCAT-1/README.md) | normal | — | `pos.brava` | Long strings are built with explicit concatenation via `&`. |
| [R-03-CONCAT-2](R-03-CONCAT-2/README.md) | normal | — | `pos.brava` | The compiler optimises consecutive `&` on string literals into a single string at compile time. |
| [R-03-FSTR-1](R-03-FSTR-1/README.md) | normal | — | `pos.brava` | Format strings use the `f"..."` prefix. Expressions inside `{...}` are evaluated and converted to strings. |
| [R-03-FSTR-2](R-03-FSTR-2/README.md) | normal | — | `neg_class_not_formattable.brava`, `neg_list_interpolation.brava`, `neg_to_string_collection.brava`, `neg_union_with_data.brava`, `pos.brava`, `run_class_to_string.brava`, `run_signed_wide_chunks.brava`, `run_subscripted_group_element.brava`, `run_unsigned_wide_chunks.brava` | The compiler rewrites `f"..."` into concatenation. |
| [R-03-FSTR-3](R-03-FSTR-3/README.md) | robust | `E_FSTR_GRAMMAR` | `neg.brava`, `neg_align.brava`, `pos.brava`, `pos_fixed.brava`, `run_bounded_whole_delta_pieces.brava` | There is no format specifier syntax: `{x:.2}` is rejected with `E_FSTR_GRAMMAR`. |
| [R-03-FSTR_GRAM-1](R-03-FSTR_GRAM-1/README.md) | normal | — | `pos.brava` | The expression inside `{...}` is a restricted subset of the full expression grammar. |
| [R-03-FSTR_GRAM-2](R-03-FSTR_GRAM-2/README.md) | robust | `E_FSTR_GRAMMAR` | `neg.brava`, `pos.brava` | The following are **not** permitted inside `{...}`. |
| [R-03-FSTR-4](R-03-FSTR-4/README.md) | structural | — | `pos.brava` | The compiler rewrites each f-string into a sequence of `to_string` conversions joined by `&` (§3.6), the interpolated values formatted as `Format` specifies (§17.5). |
| [R-03-FSTR_GRAM-6](R-03-FSTR_GRAM-6/README.md) | normal | — | `pos.brava` | Format strings perform **no escape processing**. |
| [R-03-MULTI-1](R-03-MULTI-1/README.md) | normal | — | `pos.brava` | Multi-line strings are delimited by triple double-quotes. |
| [R-03-MULTI-2](R-03-MULTI-2/README.md) | normal | — | `pos.brava` | Content starts after the first newline following `"""`. |
| [R-03-MULTI-3](R-03-MULTI-3/README.md) | normal | — | `pos.brava` | The closing `"""` must be on its own line. |
| [R-03-MULTI-4](R-03-MULTI-4/README.md) | normal | — | `pos.brava` | The indentation of the closing `"""` sets the baseline. |
| [R-03-MULTI-5](R-03-MULTI-5/README.md) | robust | `E_MULTILINE_INDENT` | `neg.brava`, `pos.brava` | Content lines with less indentation than the baseline are a compile error. |
| [R-03-MULTI-6](R-03-MULTI-6/README.md) | normal | — | `pos.brava` | The opening newline (immediately after the opening `"""`) is not included in the string. |
| [R-03-MULTI-7](R-03-MULTI-7/README.md) | normal | — | `pos.brava` | Regardless of the source file's line endings, line breaks within a triple-quoted string are normalised to LF (U+000A). |
| [R-03-MULTI-8](R-03-MULTI-8/README.md) | normal | — | `pos.brava` | No escape processing, same as regular strings. |
| [R-03-MULTI-9](R-03-MULTI-9/README.md) | normal | — | `neg_fmt_underindent.brava`, `pos.brava`, `run_fmt_triple_normalised.brava` | `f"""..."""` is the multi-line format string form. |
| [R-03-STRING-1](R-03-STRING-1/README.md) | normal | — | `pos_list_operations_without_use.brava` | **`String` is `List(CodePoint)`.** `Core` declares `String` as its name for `List(CodePoint)` (R-02-CODE-2), not as a distinct type. |
| [R-03-STRING-4](R-03-STRING-4/README.md) | structural | — | `pos_bounded_local_append.brava`, `pos_generic_roundtrip.brava`, `pos_split_samples.brava` | **`String` is nothing special.** Every rule of this specification that applies to a `String` is a rule of `List(T)` with `T` = `CodePoint`, or a rule of `CodePoint`. |
| R-03-STRING-2 | structural | — | — | **Every `String` is valid by construction.** `CodePoint` has no surrogate members, so no `List(CodePoint)` is an invalid string. |
| [R-03-CLASS-2](R-03-CLASS-2/README.md) | normal | — | `call_lhs_equality.brava`, `pos.brava` | Indexing is **1-based**: `name[1]` is the first code point, `name[count(name)]` the last. |
| [R-03-CLASS-3](R-03-CLASS-3/README.md) | robust | `E_UNPROVEN` | `pos.brava` | An index must be proven in range, as for every `List` (R-09-IDX-1). |
| [R-03-CLASS-4](R-03-CLASS-4/README.md) | normal | — | `pos.brava`, `run_runtime_code.brava` | The `&` operator is `List` concatenation (R-17-LIST-6). |
| [R-03-CLASS-5](R-03-CLASS-5/README.md) | robust | `E_CONCAT_TYPE` | `neg.brava`, `neg_unnarrowed_ref.brava`, `pos.brava`, `pos_narrowed_ref.brava` | `&` is not defined between a `String` and a value of any type other than `String` and `CodePoint`. |
| [R-03-CLASS-6](R-03-CLASS-6/README.md) | normal | — | `pos.brava` | A substring is taken with `List`'s eager `slice` (§9.5.1). |
| R-03-STRING-3 | normal | — | — | **`[]` is O(1).** Indexing takes constant time for every `List`, strings included. |
| [R-03-CLASS-8](R-03-CLASS-8/README.md) | normal | — | `run_exact_string_comparison.brava` | **Equality is exact.** `==` is `List` equality over code points (R-17-LIST-5), with no normalisation and no case folding. |
| R-03-CLASS-9 | normal | — | — | **Ordering is code-point order.** `<` on strings is `List`'s lexicographic order (R-17-LIST-9) over `CodePoint`, whose order is code-point order (R-02-CODE-2). |
| [R-03-ITER_CHARS-3](R-03-ITER_CHARS-3/README.md) | normal | — | `run_mixed_codepoints.brava` | `for c in s` yields the code points of `s` in order, each a `CodePoint`, by `List` iteration (R-17-LIST-10). |
| [R-03-OPS_PURE-1](R-03-OPS_PURE-1/README.md) | normal | — | `pos.brava` | The operations on sublists — `includes`, `find`, `starts_with`, `ends_with`, `split`, `left`, `right`, `replace`, `pad_left`, `pad_right`, `join` and `repeat` — are `List` operations, declared over `List(T)` (`T. |
| [R-03-OPS_PURE-2](R-03-OPS_PURE-2/README.md) | normal | — | `neg_decode_with_output.brava`, `run_pure_decode.brava` | **The purity line.** Whatever is pure and deterministic lives outside gateways. |
| [R-03-OPS_NAMES-1](R-03-OPS_NAMES-1/README.md) | normal | — | `run_element_and_sublist.brava` | **One name per meaning.** The sublist forms are named `includes` and `find` because `List` already has `contains(s, e)` and `index_of(s, e)` on one element. |
| [R-03-OPS_SPLIT-1](R-03-OPS_SPLIT-1/README.md) | normal | — | `pos.brava` | `split` of an empty list returns a list holding one empty list (`split("", ",")` is `List("")`). |
| [R-03-OPS_SPLIT-2](R-03-OPS_SPLIT-2/README.md) | robust | `E_UNPROVEN` | `neg.brava`, `pos.brava` | `split` requires a non-empty separator, a logic obligation. |
| [R-03-OPS_SPLIT-3](R-03-OPS_SPLIT-3/README.md) | normal | — | `pos.brava` | `split` with consecutive separators produces empty elements between them. |
| [R-03-OPS_INDEX-1](R-03-OPS_INDEX-1/README.md) | normal | — | `pos.brava` | `find` returns `NONE` when the sublist is not found. |
| [R-03-OPS_GLYPH-1](R-03-OPS_GLYPH-1/README.md) | structural | — | `pos.brava` | **No case or character-class operations in the core.** `List`, `StringOps`, `Parse` and the other core packages classify no code points and map no case. |
| [R-03-OPS_REPLACE-1](R-03-OPS_REPLACE-1/README.md) | normal | — | `pos.brava` | `replace` replaces **all** non-overlapping occurrences of `old` with `new`, left-to-right. |
| [R-03-OPS_REPLACE-2](R-03-OPS_REPLACE-2/README.md) | robust | `E_UNPROVEN` | `neg.brava`, `pos.brava` | `replace` requires a non-empty `old` (an empty one would produce an infinite replacement chain), a logic obligation. |
| [R-03-OPS_LR-1](R-03-OPS_LR-1/README.md) | normal | — | `pos.brava` | `left` / `right` with `length` greater than `count(s)` return the whole list (no panic). |
| [R-03-OPS_BUILDER-1](R-03-OPS_BUILDER-1/README.md) | normal | — | `pos.brava` | **Building text is building a list.** There is no builder type. |
| [R-03-OPS_PAD-1](R-03-OPS_PAD-1/README.md) | normal | — | `char_width_padding.brava`, `pos.brava` | `pad_left` / `pad_right` measure `width` in elements, as `count` does. |
| [R-03-OPS_BOUND-1](R-03-OPS_BOUND-1/README.md) | normal | — | `pos.brava`, `run_produced_limit.brava`, `run_repeat_elements_hold_references.brava`, `run_repeat_empty_and_nonpositive.brava`, `run_repeat_one_element_acquires_once.brava`, `run_repeat_wide_and_optional_elements.brava` | **The cost follows the result.** `pad_left`, `pad_right`, `join` and `repeat` take time and space proportional to the number of elements of the list they return plus the sizes of their arguments, whatever the size of … |
| [R-03-OPS_PREDICATE-1](R-03-OPS_PREDICATE-1/README.md) | normal | — | `pos.brava` | `includes`, `starts_with`, `ends_with` with an empty probe argument all return `TRUE` (the empty list is a sublist, prefix and suffix of every list). |

## Further fixture directories

These directories are named for an id that is not a rule comment in the specification, or they group extra cases. The rule each one tests is the `#@spec` line of its fixtures.

| Directory | Tests (`#@spec`) | Fixtures |
|---|---|---|
| [R-03-CLASS-1](R-03-CLASS-1/README.md) | R-03-CLASS-1 (the directory's own id is not a rule id) | `pos.brava` |
| [R-03-FIX-CODEPOINT](R-03-FIX-CODEPOINT/README.md) | R-03-STRING-1, R-03-ITER_CHARS-3, R-02-CODE-2, R-02-CODE-3, R-02-GLYPH-4, R-03-CLASS-4 | `pos.brava` |
| [R-03-FIX-CONCATCALL](R-03-FIX-CONCATCALL/README.md) | R-03-CONCAT-1 | `neg.brava` |
| [R-03-FIX-FSTRMAP](R-03-FIX-FSTRMAP/README.md) | R-03-FSTR-2 | `pos.brava` |
| [R-03-FIX-STRCOUNT](R-03-FIX-STRCOUNT/README.md) | R-03-STRING-1, R-03-STRING-3 | `pos.brava` |
| [R-03-FSTR_GRAM-5](R-03-FSTR_GRAM-5/README.md) | R-03-FSTR_GRAM-5 (the directory's own id is not a rule id) | `collection_source.brava`, `pos.brava`, `query_source.brava` |
| [R-03-INDEX_LOOP-1](R-03-INDEX_LOOP-1/README.md) | R-03-INDEX_LOOP-1 (the directory's own id is not a rule id) | `pos.brava` |
| [R-03-ITER_BYTES-1](R-03-ITER_BYTES-1/README.md) | R-03-ITER_BYTES-1 (the directory's own id is not a rule id) | `pos.brava` |
| [R-03-ITER_CHARS-1](R-03-ITER_CHARS-1/README.md) | R-03-ITER_CHARS-1 (the directory's own id is not a rule id) | `pos.brava` |
| [R-03-ITER_CHARS-2](R-03-ITER_CHARS-2/README.md) | R-03-ITER_CHARS-2 (the directory's own id is not a rule id) | `pos.brava` |
| [R-03-OPS_REPLACE-3](R-03-OPS_REPLACE-3/README.md) | R-03-OPS_REPLACE-1 | `run_replace_list_of_lists.brava`, `run_replace_rounds.brava` |

## Generated type-matrix fixtures

These directories are generated (their fixtures say so in their header): one program skeleton is expanded across a set of scalar types (integer ranges, `Byte`, `delta`, `digits`, subranges and others) and positions (a constant, a field, a collection element, a constructor argument and others), so that a rule is checked for every type it covers and not only the one a hand-written fixture happens to use. Each generated program computes its own expected output. Their header says not to edit them by hand.

| Family | Tests (`#@spec`) | Directories |
|---|---|---|
| `R-03-PADWIDTH-MX-*` | R-03-OPS_PURE-1 | 5 |
| `R-03-STRCAT-MX-*` | R-03-CLASS-4 | 10 |
| `R-03-STRCHARS-MX-*` | R-03-ITER_CHARS-3 | 4 |
| `R-03-STRIDX-MX-*` | R-03-CLASS-2 | 8 |
| `R-03-STRIDXOOR-MX-*` | R-03-CLASS-3 | 1 |
| `R-03-STROPS-MX-*` | R-03-OPS_PURE-1 | 5 |
