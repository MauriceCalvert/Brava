## 17.34 Ascii

`Ascii` is a Core package, imported with `use Ascii`. It provides text whose
every character is one of the 128 ASCII code points. It is pure and
deterministic. Design reasoning: [`rationale/28_ascii.md`](../../rationale/28_ascii.md).

<!-- R-17-ASCII-1, normal -->
**`Ascii` is nothing special.** `AsciiChar` is a subset of `CodePoint`
(R-02-SUBSET-1, R-02-SUBSET-4) and `Ascii` is the package's name for
`List(AsciiChar)`, as `String` is `Core`'s name for `List(CodePoint)`
(R-03-STRING-1, R-03-STRING-4). Every rule that applies to an `Ascii`
is a rule of `List(T)` with `T` = `AsciiChar`: `count`, indexing
(1-based, yielding an `AsciiChar`), `slice`, `&` (two `Ascii` give an
`Ascii`), equality, ordering (code-point order, which is byte order on
this range), search, `for` iteration (each element an `AsciiChar`),
formatting, sendability, representation, cost and diagnostics. No
compiler type, value layout or operation is specific to `Ascii`.

```brava
package Ascii is
public
    type AsciiChar is CodePoint'code(0)..CodePoint'code(127)
    type Ascii is List(AsciiChar)

    type NotAsciiFailure is (NonAsciiCodePoint)
    type Position is 1..MAX_LENGTH
    group NotAscii is Equatable, Formattable
        index:  Position        # 1-based position of the first code point above 127
        reason: NotAsciiFailure
    end NotAscii

    function parse(s: String) return Result(Ascii, NotAscii)
        require none
        ensure  none
    function from_bytes(bytes: List(Byte)) return Result(Ascii, NotAscii)
        require none
        ensure  none
    function to_bytes(text: Ascii) return List(Byte)
        require none
        ensure  none
    function upper(text: Ascii) return Ascii
    function lower(text: Ascii) return Ascii
end Ascii
```

<!-- R-17-ASCII-2, normal -->
**Widening is the subset-list widening.** An `Ascii` is accepted where a
`String` is expected, at a declaration, an argument and an interpolation,
by R-02-SUBSET-3 (a `List` of a subset widens to a `List` of its parent).
It is the one exception to invariance that the language already states,
not a new implicit conversion, and the compiler converts the
representation where the two differ. A `String` is not an `Ascii`: the
narrowing is `Ascii.parse` (R-17-ASCII-3), and `word: Ascii = text` for a
`String` `text` is rejected with `E_TYPE` (R-02-CONV-1). An `Ascii` is stored
one byte per character and a `String` four (R-17-LIST-15), so the widening
is one copy of the characters, never an alias of the `Ascii`'s storage.

<!-- R-17-ASCII-3, normal -->
**`parse` narrows a `String` once.** `Ascii.parse(s)` is `Ok` with the
characters of `s` when every code point of `s` is below 128, and `Err`
with a `NotAscii` whose `index` is the 1-based position of the first
code point above 127 and whose `reason` is `NonAsciiCodePoint`
otherwise. It scans once and has no other failure.

<!-- R-17-ASCII-4, normal -->
**Case mapping closes over the alphabet.** `upper` replaces each small
letter `a` to `z` by its capital, `lower` each capital `A` to `Z` by its
small letter; every other character, the controls and digits included,
is kept. The mapping is locale-free and has one definition on every
platform.

<!-- R-17-ASCII-5, robust, E_GLYPH_NOT_MEMBER -->
**A literal takes the type its slot asks for.** This is R-02-GLYPH-4
with `T` = `AsciiChar`, a subset of `CodePoint`: a quoted literal where an
`Ascii` (a `List(AsciiChar)`) is expected is the list of its code
points, at a declaration, an argument, a return, or beside `&` or a
comparison; a literal of exactly one glyph where an `AsciiChar` is
expected is that member. A code point that is not a member of
`AsciiChar` (above 127) is rejected with `E_GLYPH_NOT_MEMBER`, naming it.
Where nothing fixes the type the literal is a `String`. Control
characters have no glyph: an `Ascii` holding one is built from
`AsciiChar` members with `append`, as a `String` is built from `CodePoint`
members (R-02-GLYPH-7); a member is `AsciiChar(Tab)`, narrowed by proof
(R-02-SUBSET-2).

<!-- R-17-ASCII-6, normal -->
**The bounded form is `BoundedList(AsciiChar, N)`.** As `BoundedString(N)` is
`Core`'s name for `BoundedList(CodePoint, N)` (R-17-BOUNDED-1), the bounded
form of an `Ascii` is the bounded list of its element type, named by a
declaration (R-02-NO_ANON-1): `type Keyword is BoundedList(AsciiChar, 16)`.
It has the operations, storage and proof obligations of every bounded list
(R-17-BOUNDED-2, R-17-BOUNDED-3), and `to_list` gives the `Ascii`
counterpart. It is a bounded text type for R-13-SEND-6: a message type
whose element `AsciiChar` is a scalar, and wire-encodable by R-13-SEND-7
with the default layout of R-17-ASCII-7. The package declares no
`BoundedAscii` and no `to_bounded`: a bounded value is built by literal,
growth or collect, each proven to fit (R-17-BOUNDED-3).

<!-- R-17-ASCII-7, normal -->
**The default layout is element-wise.** A `List(AsciiChar)` has the layout
of every `List` (R-16-LAYOUT-7): its element count, then its elements. An
`AsciiChar` is a subset of the `code` enumeration `CodePoint`; it takes the
minimal width holding its largest code and writes the member's number, seven
bits. The count is a varint, or for a bounded form the minimal width for
its capacity. `String` (`List(CodePoint)`) is the one `List` whose default is
UTF-8, because its elements are the whole of Unicode; a `List` of a subset of
`CodePoint` is not a `String`, and its default is derived element-wise. An
explicit layout may place each character in eight bits (`8 bits each`); a
stored byte above 127 is then `OutOfRange` on decoding, so the layout is a
bijection (R-16-LAYOUT-6).

<!-- R-17-ASCII-8, normal -->
**Bytes in and out, one byte per character.** An `Ascii` of `n`
characters is `n` consecutive bytes in memory (R-17-LIST-15). `to_bytes(text)`
is the `List(Byte)` of its code points, in order, one byte each; it is
total. `from_bytes(bytes)` is `Ok` with the characters when every byte is
below 128, and `Err` with a `NotAscii` whose `index` is the 1-based position
of the first byte above 127 and whose `reason` is `NonAsciiCodePoint`
(a byte is the code point of its number); it scans once, builds no
`String`, and has no other failure. `from_bytes(to_bytes(t))` is `Ok(t)`
for every `Ascii` `t`. The conversions are for byte streams (§17.35) and
for gateways; the wire layout of an `Ascii` is R-17-ASCII-7, seven bits per
character unless an explicit layout says `8 bits each`.
