## 17.3 String and StringOps

**String** is `Core`'s name for `List(CodePoint)` (chapter 3,
R-03-STRING-1). Its operations are those of `List` (§17.1.1): `[]`
returns a `CodePoint`, `slice` a `String`, `count` the number of code
points; `&` concatenates or joins one `CodePoint` (R-17-LIST-11); `==`
is exact and `<` lexicographic in code-point order (R-03-CLASS-8/-9);
iteration yields `CodePoint` values. There is no `String` class and no
`StringIterator`: the iterator is `ListIterator(CodePoint)`
(R-17-LIST-10). Encoding to and decoding from bytes is `Utf8` (§17.30).

**String is nothing special** (R-03-STRING-4): no operation, layout,
rule or diagnostic applies to a `String` that does not apply to every
`List(CodePoint)`. The sublist operations (`includes`, `find`,
`split`, `replace`, `pad_left`, …) are `List`'s (§17.1.1). The number of
code points is `count(s)`; the number of UTF-8 bytes is
`Utf8.byte_length(s)` (§17.30).

**StringOps** provides only what is meaningful for text alone: the
line endings `CRLF` and `NEWLINE` (R-03-CONTROL-2; see §3.7).

**Pinned Unicode tables** (R-03-OPS_PURE-2). The standard library pins
one Unicode edition, **Unicode 15.0.0**, for every Unicode table it
uses; the compiler, the gateway for source text, judges literals by
the same tables:

| Table (Unicode 15.0.0) | Used by |
|---|---|
| General category: a code point is printable when its category is a letter (L), mark (M), number (N), punctuation (P) or symbol (S), or it is the space U+0020 | what a literal may contain (R-03-LITERAL-4) |
| Canonical decomposition, canonical combining class and composition exclusions (UAX #15) | literals are in NFC (R-03-LITERAL-5); the planned `StringOps.normalise` (§3.7) |

No other part of the standard library depends on Unicode data:
`CodePoint` covers every scalar value whatever the edition
(R-02-CODE-2), `Utf8` is defined by the encoding alone (§17.30), and
`StringOps` and `Parse` classify no code points (R-03-OPS_GLYPH-1,
R-19-CLASS-1). A change of edition is a change to this table, and every
use listed in it moves together.
