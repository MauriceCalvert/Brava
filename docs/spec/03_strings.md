# 3. Strings

*Normative specification. For design rationale, see [`rationale/02_types_and_ranges.md`](../rationale/02_types_and_ranges.md).*

## 3.1 String literals

<!-- R-03-LITERAL-1, normal -->
String literals are enclosed in double quotes.

<!-- R-03-LITERAL-2, normal -->
There are no escape sequences. Backslash and other special
characters are literal inside a string.

<!-- R-03-LITERAL-3, normal -->
A literal double quote inside a string is represented by two
consecutive double quotes (`""`).

```brava
name: String = "Hello World"
quote: String = "He said ""hello"" to me"
```

<!-- R-03-LITERAL-4, robust, E_LITERAL_CHARACTER -->
**What a literal may contain.** A one-line string literal holds
printable code points and the space character (U+0020), judged by the
general-category table the standard library pins with its Unicode
version (§17.3, R-03-OPS_PURE-2). Other
whitespace (a tab), format characters and control characters cannot
be written inside a literal: they are named members of `CodePoint`
(`Tab`, `LineFeed`, `CarriageReturn`, R-02-CODE-2) joined with `&`
(R-03-CLASS-4), and a literal holding one is rejected with
`E_LITERAL_CHARACTER`. The line breaks of a multi-line string are the
one exception (R-03-MULTI-7). The exclusion of whitespace from glyphs
(R-02-GLYPH-1) concerns the glyph of a declared variant, not string
literals: `" "` and `"disk full"` are ordinary literals.

<!-- R-03-LITERAL-5, robust, E_LITERAL_NFC -->
**Literals are in NFC.** The compiler is the gateway for source text:
a string, format-string or glyph literal that is not in Unicode
Normalisation Form C is rejected with `E_LITERAL_NFC`, judged by the
normalisation tables the standard library pins with their Unicode
version (§17.3, R-03-OPS_PURE-2). A decomposed `"é"` (U+0065 U+0301) written
in source is rejected; the same code points arriving from a gateway
are an ordinary `String`, unequal to the precomposed one
(R-03-CLASS-8).

<!-- R-03-LITERAL-6, normal -->
**A literal takes its type from context**: a `String`, a
`List(T)` for a type `T` whose members carry glyphs, or — with exactly
one glyph — a single member (R-02-GLYPH-4). Where nothing fixes the
type it is a `String`.

## 3.2 Control characters

<!-- R-03-CONTROL-1, normal -->
Control and whitespace characters are named members of `Core`'s
`CodePoint` (R-02-CODE-2): `Nul`, `Tab`, `LineFeed`,
`CarriageReturn`, `Space` and `Replacement`; any other code point is
`CodePoint'code(n)` (R-02-CODE-3). They are joined to strings with
`&`; there is no in-string escape form.

```brava
message: String = "line one" & LineFeed & "line two"
heading: String = "Name" & Tab & "Score"
bell: CodePoint = CodePoint'code(0x7)
```

<!-- R-03-CONTROL-2, normal -->
`StringOps` exports two line-ending strings: `CRLF`
(`String(CarriageReturn, LineFeed)`) and `NEWLINE` (the target
platform's line ending, a compile-time constant). A single line feed,
carriage return or tab is the member `LineFeed`, `CarriageReturn` or
`Tab`; `StringOps` has no `LF`, `CR` or `TAB` constant.

## 3.3 Line continuation

<!-- R-03-CONCAT-1, normal -->
Long strings are built with explicit concatenation via `&`.

<!-- R-03-CONCAT-2, normal -->
The compiler optimises consecutive `&` on string literals into a
single string at compile time.

```brava
message: String = "This is a very long string that " &
                  "continues on the next line and " &
                  "the compiler joins them"
```

## 3.4 Format strings

<!-- R-03-FSTR-1, normal -->
Format strings use the `f"..."` prefix. Expressions inside
`{...}` are evaluated and converted to strings.

```brava
report: String = f"Temperature is {fixed(temp, 2, HalfEven)} C at {time_string(t)}"
row: String = f"Name: {pad_left(name, 20, " ")} Score: {score}"
```

<!-- R-03-FSTR-2, normal -->
The compiler rewrites `f"..."` into concatenation. Each `{expr}`
is evaluated: if the expression already returns String, it is
used directly; if the expression's type satisfies `Formattable`,
`to_string` is inserted.

<!-- R-03-FSTR-3, robust, E_FSTR_GRAMMAR -->
There is no format specifier syntax: `{x:.2}` is rejected with
`E_FSTR_GRAMMAR`. Each interpolated value prints in its default,
exact or shortest-round-trip form (R-17-FORMAT-2..5); fewer digits are
produced only by a named rounding, `fixed(x, places, mode)` (§17.5),
and richer formatting is done by calling functions inside the
interpolation braces.

### 3.4.1 Interpolation expression grammar

<!-- R-03-FSTR_GRAM-1, normal -->
The expression inside `{...}` is a restricted subset of the full
expression grammar:

- Identifiers (variables, parameters, constants).
- Member access: `a.b`, `a.b.c`.
- Function calls with arguments that are themselves interpolation
  expressions.
- Arithmetic operators: `+`, `-`, `*`, `**`, and `/` on real operands
  (there is no `mod` or integer `/`; use `Math.quotient` /
  `Math.remainder`, §9.7).
- Comparison and logical operators.
- Indexing: `x[i]` for constant or simple indices.

<!-- R-03-FSTR_GRAM-2, robust, E_FSTR_GRAMMAR -->
The following are **not** permitted inside `{...}`:

- Control flow: no `if`, `case`, loops.
- Nested f-strings: no `f"..."` inside `{...}`.
- Assignment.
- `try`, `panic`, `with`, or any statement form.

```brava
price: Currency = 12_500.00                  # delta 0.01
Io.print_line(f"price = {price}")               # "price = 12500.00"
Io.print_line(f"rate  = {fixed(rate, 5, HalfEven)}")   # "rate  = 1.08432"
```

For richer formatting (padding, alignment, named conversions,
custom representations) call a formatting function inside the
braces, e.g. `f"{pad_left(name, 20, " ")} {fixed(score, 2, HalfUp)}"`.

<!-- R-03-FSTR-4, structural -->
The compiler rewrites each f-string into a sequence of `to_string`
conversions joined by `&` (§3.6), the interpolated values formatted as
`Format` specifies (§17.5).

<!-- R-03-FSTR_GRAM-6, normal -->
Format strings perform **no escape processing**. The character
sequence `\n` inside an f-string is two literal characters (a
backslash followed by an `n`), not a newline. To produce
multi-line output, call `Io.print_line` repeatedly or build the
string from explicit components joined with the named members
of `CodePoint` (`LineFeed`, `CarriageReturn`, `Tab`). The same
rule applies to plain string literals (§3.1).

## 3.5 Multi-line strings

<!-- R-03-MULTI-1, normal -->
Multi-line strings are delimited by triple double-quotes.

```brava
query: String = """
    SELECT name, score
    FROM students
    WHERE score > 90
    """
```

Rules:

<!-- R-03-MULTI-2, normal -->
Content starts after the first newline following `"""`.

<!-- R-03-MULTI-3, normal -->
The closing `"""` must be on its own line.

<!-- R-03-MULTI-4, normal -->
The indentation of the closing `"""` sets the baseline. That
many leading spaces are stripped from every content line.

<!-- R-03-MULTI-5, robust, E_MULTILINE_INDENT -->
Content lines with less indentation than the baseline are a
compile error.

<!-- R-03-MULTI-6, normal -->
The opening newline (immediately after the opening `"""`) is not
included in the string. The closing newline (immediately before
the closing `"""`) is not included in the string.

<!-- R-03-MULTI-7, normal -->
Regardless of the source file's line endings, line breaks within
a triple-quoted string are normalised to LF (U+000A). If the
programmer needs CRLF or CR, they must use explicit concatenation
with `StringOps.CRLF` or the member `CarriageReturn`.

<!-- R-03-MULTI-8, normal -->
No escape processing, same as regular strings. `""` inside the
block represents a literal double quote.

<!-- R-03-MULTI-9, normal -->
`f"""..."""` is the multi-line format string form.

## 3.6 String is a list of code points

<!-- R-03-STRING-1, normal -->
**`String` is `List(CodePoint)`.** `Core` declares `String` as its
name for `List(CodePoint)` (R-02-CODE-2), not as a distinct type:
the two spellings denote one type, and every operation on `List(T)`
applies to strings. Brava has no user type-alias declaration; this
name is `Core`'s alone. A `String`'s `List` operations are available
wherever `String` is, without `use Collections`; naming `List` itself
still needs it (R-17-COLL-3).

```brava
name: String = "Hello"
initial: CodePoint = name[1]          # "H", a CodePoint member
size: Quantity = count(name)        # 5
greeting: String = name & " World"

for initial in name
    # initial is a CodePoint
    ...
end for
```

<!-- R-03-STRING-4, structural -->
**`String` is nothing special.** Every rule of this specification that
applies to a `String` is a rule of `List(T)` with `T` = `CodePoint`, or
a rule of `CodePoint`: its operations, indexing, iteration, equality,
ordering, formatting, sendability, bounded form, length bound,
representation, cost and diagnostics are those of every
`List(CodePoint)`. Three things are text-specific, and none of them
adds a rule to the type:

1. the name `String`, which `Core` gives to `List(CodePoint)` (and
   `BoundedString(N)`, its name for `BoundedList(CodePoint, N)`,
   R-17-BOUNDED-1);
2. the literal forms `"..."`, `f"..."` and `"""..."""` (§3.1, §3.4,
   §3.5), which write a `List(CodePoint)` value as `List(...)` writes
   any list;
3. encoding: the conversion between a `List(CodePoint)` and the bytes
   of an encoding, which `Utf8` performs on values in hand (§17.30) and
   a gateway performs at the boundary (R-16-STR-1).

A text operation that is meaningful for any element type is a `List`
operation (§17.1.1), declared over `List(T)` and available on every
list; `StringOps` holds only what is meaningful for text alone
(§3.7). A compiler has no `String` type, value layout or operation
distinct from `List(CodePoint)`'s.

<!-- R-03-STRING-2, structural -->
**Every `String` is valid by construction.** `CodePoint` has no
surrogate members, so no `List(CodePoint)` is an invalid string.
There is no checked string constructor and no invalid-string value
anywhere, gateways included: foreign bytes become a `String` only by
decoding (R-16-STR-1).

<!-- R-03-CLASS-2, normal -->
Indexing is **1-based**: `name[1]` is the first code point,
`name[count(name)]` the last.

<!-- R-03-CLASS-3, robust, E_UNPROVEN -->
An index must be proven in range, as for every `List` (R-09-IDX-1):
`name[0]`, or an index past the end, is an `IndexOutOfRange`, a
logic panic (R-15-CAT-6).

<!-- R-03-CLASS-4, normal -->
The `&` operator is `List` concatenation (R-17-LIST-6): it joins two
strings, or a string and one `CodePoint` on either side
(R-17-LIST-11), and returns a `String`. Non-printable members are
joined this way (R-02-GLYPH-7). Where a quoted literal operand could
be read either as a `String` or as one member, it is read as a
`String`; both readings give the same result.

```brava
"Hello" & " World"           # "Hello World"
"Hello" & "!"                # "Hello!"
"Name:" & Tab & value & LineFeed
String(Tab, LineFeed)       # a two-code-point String (R-07-LIT-2)
```

<!-- R-03-CLASS-5, robust, E_CONCAT_TYPE -->
`&` is not defined between a `String` and a value of any type other
than `String` and `CodePoint`: `"n = " & 5` is rejected; format the
value with an f-string (§3.4). List concatenation in general is §17.1.

<!-- R-03-CLASS-6, normal -->
A substring is taken with `List`'s eager `slice` (§9.5.1); `[]` takes
a single position only:

```brava
sub: String = slice(name, 2..4)    # "ell"
slice("Brava", 2..5) == "rava"     # TRUE
name[2..4]                         # compile error (E_INDEX)
```

<!-- R-03-STRING-3, normal -->
**`[]` is O(1).** Indexing takes constant time for every `List`,
strings included: a `String` is stored as every `List(CodePoint)` is
(R-03-STRING-4), with no text-specific layout, and appending one code
point costs what appending one element to any list costs. Strings take
`[]`, `get`, `slice`, `count` and the empty-range rule from `List`,
with nothing string-specific.

<!-- R-03-CLASS-8, normal -->
**Equality is exact.** `==` is `List` equality over code points
(R-17-LIST-5), with no normalisation and no case folding: precomposed
`"é"` (U+00E9) and decomposed `"é"` (U+0065 U+0301) values are unequal
by design. Normalisation is explicit, through a named function
(`StringOps.normalise`, planned, §3.7).

<!-- R-03-CLASS-9, normal -->
**Ordering is code-point order.** `<` on strings is `List`'s
lexicographic order (R-17-LIST-9) over `CodePoint`, whose order is
code-point order (R-02-CODE-2): total and machine-independent, so a
`Set(String)` iterates in the same order everywhere. Human collation
is a library function that takes an explicit locale, never the
operator. Nothing in the behaviour of a `String` depends on locale or
Unicode version unless a function names it.

### 3.6.1 String iteration

<!-- R-03-ITER_CHARS-3, normal -->
`for c in s` yields the code points of `s` in order, each a
`CodePoint`, by `List` iteration (R-17-LIST-10): `"héllo"` gives five
iterations — `h`, `é`, `l`, `l`, `o`. The bytes of an encoding are a
separate value, produced by encoding: `Utf8.encode(s)` (§17.30).

## 3.7 String operations

<!-- R-03-OPS_PURE-1, normal -->
The operations on sublists — `includes`, `find`, `starts_with`,
`ends_with`, `split`, `left`, `right`, `replace`, `pad_left`,
`pad_right`, `join` and `repeat` — are `List` operations, declared over
`List(T)` (`T: Equatable` where they compare elements) in §17.1.1 and
written in Brava; on a `String` they act on code points
(R-03-STRING-4). The `StringOps` package provides only what is
meaningful for text alone: the line endings. All are pure,
deterministic functions.

<!-- R-03-OPS_PURE-2, normal -->
**The purity line.** Whatever is pure and deterministic lives outside
gateways: parsing and formatting numbers, splitting, tokenising,
range tests on `CodePoint` (`c in "0".."9"`), and any Unicode property
or normalisation whose tables a package pins together with their
Unicode version (the core provides none, R-03-OPS_GLYPH-1). What depends on the outside world belongs to a
gateway: reading or receiving bytes, operating-system names
(R-16-OSNAME-1), locale collation, and the operating system's Unicode
data. Decoding a `List(Byte)` already in hand is pure computation
(`Utf8.decode`, §17.30); a source that promises UTF-8 decodes at the
boundary (R-16-STR-1).

```brava
package StringOps is
public
    # line endings (R-03-CONTROL-2)
    CRLF: String
    NEWLINE: String
end StringOps
```

The sublist operations, as `List` declares them (§17.1.1); a `String`
argument binds `T` to `CodePoint`:

```brava
    # querying (count, is_empty, [] and slice are List's too)
    function includes(s: List(T: Equatable), sub: List(T)) return Boolean
        require none
        ensure  none
    function starts_with(s: List(T: Equatable), prefix: List(T)) return Boolean
        require none
        ensure  none
    function ends_with(s: List(T: Equatable), suffix: List(T)) return Boolean
        require none
        ensure  none
    function find(s: List(T: Equatable), sub: List(T)) return @Integral
        require none
        ensure  none

    # extraction
    function split(s: List(T: Equatable), separator: List(T)) return List(List(T))
        require count(separator) >= 1
        ensure  count(split'result) >= 1
    function left(s: List(T), length: Integral) return List(T)
        require none
        ensure  none
    function right(s: List(T), length: Integral) return List(T)
        require none
        ensure  none

    # transformation
    function replace(s: List(T: Equatable), old: List(T), new: List(T)) return List(T)
        require count(old) >= 1
        ensure  none
    function pad_left(s: List(T), width: Integral, fill: List(T)) return List(T)
        require count(fill) >= 1 or count(s) >= width
        ensure  none
    function pad_right(s: List(T), width: Integral, fill: List(T)) return List(T)
        require count(fill) >= 1 or count(s) >= width
        ensure  none
    function join(parts: List(List(T)), separator: List(T)) return List(T)
        require none
        ensure  none
    function repeat(s: List(T), n: Integral) return List(T)
        require none
        ensure  none
```

`split("a,b", ",")` is a `List(String)`, since `List(List(CodePoint))`
is `List(String)`; `split(readings, List(0))` splits a `List(Sample)`
at each zero the same way.

<!-- R-03-OPS_NAMES-1, normal -->
**One name per meaning.** The sublist forms are named `includes` and
`find` because `List` already has `contains(s, e)` and
`index_of(s, e)` on one element: a one-glyph literal argument fits
both a `CodePoint` and a `String` parameter, which would make
`contains(s, "x")` ambiguous (R-02-GLYPH-5). `contains(s, "x")` and
`index_of(s, "x")` are the element operations on the member `"x"`;
`includes(s, "xy")` and `find(s, "xy")` the sublist operations.

The number of code points is `count(s)` (§17.1.1). Encoding and
decoding live in `Utf8` (§17.30): `Utf8.encode(s)` gives the UTF-8
bytes, `Utf8.byte_length(s)` their number, and `Utf8.decode(bytes)`
returns `Result(String, Utf8.DecodeError)`.

### 3.7.1 Behavioural notes

<!-- R-03-OPS_SPLIT-1, normal -->
`split` of an empty list returns a list holding one empty list
(`split("", ",")` is `List("")`).
`split` always returns at least one element (`ensure count(split'result) >= 1`,
R-17-LIST-13): a list with no separator, an empty one included, is one piece.

<!-- R-03-OPS_SPLIT-2, robust, E_UNPROVEN -->
`split` requires a non-empty separator, a logic obligation: a call
whose separator is not proven non-empty is rejected with `E_UNPROVEN`.

<!-- R-03-OPS_SPLIT-3, normal -->
`split` with consecutive separators produces empty elements
between them.

<!-- R-03-OPS_INDEX-1, normal -->
`find` returns `NONE` when the sublist is not found.
Returns the **first** occurrence as a 1-based position (the
position of the sublist's first element within `s`); on a
`String` that is a code-point position, since a `String`'s
elements are code points (R-03-STRING-4). To find all
occurrences, call repeatedly on the `slice` after the last
match.

<!-- R-03-OPS_GLYPH-1, structural -->
**No case or character-class operations in the core.** `List`,
`StringOps`, `Parse` and the other core packages classify no code points and map
no case: which glyphs count as letters, digits, blanks or capitals,
and how case maps, depends on the script, the language and the
Unicode version, so it is the program's decision. A program declares
the glyph subsets it means (§2.5.4) and its own mappings over them,
or uses a non-core package that states its tables and their Unicode
version:

```brava
type Lowercase is "a".."z"

function shout(s: String) return String
    require none
    ensure  none
is
    mutable loud: String = ""
    for glyph in s
        small: @Lowercase = Lowercase'try(glyph)
        capital: @CodePoint = NONE
        if small?
            capital = CodePoint'code(Discrete.code(small) - 32)
        end if
        if capital?
            loud = append(loud, capital)
        else
            loud = append(loud, glyph)
        end if
    end for
    shouted: String = loud
    return shouted
end shout
```

Range tests on `CodePoint` (`glyph in "0".."9"`) and `case` choices
over runs (R-02-GLYPH-4) need no library function.

<!-- R-03-OPS_REPLACE-1, normal -->
`replace` replaces **all** non-overlapping occurrences of `old`
with `new`, left-to-right.

<!-- R-03-OPS_REPLACE-2, robust, E_UNPROVEN -->
`replace` requires a non-empty `old` (an empty one would produce an
infinite replacement chain), a logic obligation: unproven,
`E_UNPROVEN`.

<!-- R-03-OPS_LR-1, normal -->
`left` / `right` with `length` greater than `count(s)` return the
whole list (no panic). With `length` zero, they return the empty list
(`""` for a `String`).

<!-- R-03-OPS_BUILDER-1, normal -->
**Building text is building a list.** There is no builder type. A
`String` is built by `append` and `&` on a `mutable` binding, as every
list is: the binding is updated in place (R-00-MUTABLE-18) and a list
grows geometrically (R-17-LIST-14), so appending `n` elements one at a
time costs O(n) in total, amortised. `join` and `repeat` are written this
way.

<!-- R-03-OPS_PAD-1, normal -->
`pad_left` / `pad_right` measure `width` in elements, as `count`
does; on a `String` the elements are code points, so column alignment
works in code points. They return `s` unchanged when
`count(s) >= width`. Otherwise the result has exactly `width`
elements: `pad_left` prepends `width - count(s)` elements drawn from
`fill`, cycling through it from its first element; `pad_right`
appends them after `s`. The functions require a non-empty `fill` when `count(s) < width`
(an unbounded fill cycle has no defined result), a logic obligation:
unproven, `E_UNPROVEN`; an empty `fill` with `count(s) >= width` is
harmless since no padding is required.

<!-- R-03-OPS_BOUND-1, normal -->
**The cost follows the result.** `pad_left`, `pad_right`, `join` and
`repeat` take time and space proportional to the number of elements
of the list they return plus the sizes of their arguments, whatever
the size of a number argument: `repeat` of an empty list, or with `n`
of zero or less, returns the empty list at once, and `pad_left` /
`pad_right` of a list already `width` long return it unchanged. A
`width` or `n` is the caller's request, bounded by the Collections
constant `MAX_PRODUCED_COUNT = 2 ** 26` elements for the result of one
call (R-00-INPUT-3): a `repeat`, `pad_left` or `pad_right` whose result
would have more elements raises the resource panic `AllocationFailure`
at once, before anything is allocated (as an over-long range does,
R-09-RANGE-2), and a result of exactly `MAX_PRODUCED_COUNT` elements is
built. These three are the only operations of the library that produce
a list from a count or width the caller supplies; a program that wants a
larger result appends in a loop, within `MAX_LENGTH` (R-07-COLL-6), and
a program whose `width` or `n` comes from input validates it first
(R-00-INPUT-1).

*Planned (not yet specified):* `StringOps.normalise(s: String, form:
NormalForm) return String` with `type NormalForm is (Nfc, Nfd, Nfkc,
Nfkd)`, and a collation function taking an explicit locale. Both name
the Unicode version they implement.

<!-- R-03-OPS_PREDICATE-1, normal -->
`includes`, `starts_with`, `ends_with` with an empty probe
argument all return `TRUE` (the empty list is a sublist, prefix and
suffix of every list).
