# 28. Ascii

Text for the places where the alphabet is known in advance: protocol tokens,
identifiers, keys, file-format fields and hardware strings. This chapter is
design discussion, **not** specification. The normative text is §17.34 of
[spec chapter 17](../spec/17_library.md) (R-17-ASCII-1 to R-17-ASCII-7) with R-02-SUBSET-4.

The question arose with channels: message types need bounded text, and
the bounded text most programs want is ASCII. The design settled after
a first draft proved to contradict three rules the language already has.

## The problem

`String` is the right type for human text: any code point. Boundary code
wants a closed alphabet:

- **An alphabet in the type.** An identifier or a protocol keyword that
  arrives as ASCII stays ASCII. Normalisation forms and look-alike code
  points have no way in, which closes a whole family of spoofing questions
  by construction.
- **A canonical encoding with no further rules.** A seven-bit alphabet maps
  to bits in one way, so the layout of §16.11 stays a bijection.
- **A bounded form.** A message field needs a static size (R-17-BOUNDED-1).

## What the first draft proposed, and why it was replaced

The first draft made `Ascii` a compiler-known type with its own runtime
object, a byte-length header and one byte per character, so that widening to
`String` could share the buffer and the layout could be `String`'s. Four
rules the language already has decide against it.

1. **`String` is nothing special (R-03-STRING-4).** The language states that
   no type, layout or operation of a compiler is specific to text: `String`
   is `List(CodePoint)`, and everything text-specific is a name, a literal
   form, or an encoding. A byte-stored `Ascii` would add a second text type
   with its own runtime object, kernels and representation rule. The same
   principle gives `Ascii` as `List(AsciiChar)`, with `AsciiChar` a subset
   of `CodePoint` and `BoundedList(AsciiChar, N)` as its bounded form, as
   `BoundedString(N)` is `BoundedList(CodePoint, N)`.
2. **Widening is already stated (R-02-SUBSET-3, R-02-VAR-1).** "A `List` of
   a subset widens to a `List` of its parent" is the language's one stated
   exception to invariance, and a `List(Digit)` is already a `String` by it.
   `Ascii` to `String` is that rule. The draft's "implicit widening that
   shares a buffer" was a second, different widening, against
   R-02-CONV-1. Nothing is shared: the compiler converts the representation
   where the two differ, as for every subset list. A `String` to an `Ascii`
   is never implicit, only `Ascii.parse`.
3. **Literals take their slot's type (R-02-GLYPH-4).** A quoted literal where
   a `List(T)` is expected, for a `T` with glyphs, is the list of the members
   with those glyphs, and a code point that is no member is
   `E_GLYPH_NOT_MEMBER`. `"café"` in an `Ascii` slot is that rule with `T` =
   `AsciiChar`; no new diagnostic and no new rule of literal typing are
   needed. The one gap was the implementation: it handled glyph
   enumerations at declarations only, and subsets of `CodePoint` not at all.
4. **A layout is derived from the declared type (R-16-LAYOUT-7).** The rule
   names the exception narrowly, "`String` (a `List(CodePoint)`) encodes as
   UTF-8", and derives everything else element-wise. An `Ascii` is a
   `List(AsciiChar)`, not a `List(CodePoint)`, so it takes the derived
   layout: a count, then each `AsciiChar` in the width of its largest code,
   seven bits. This is also what the first draft's own "Layout" paragraph
   said; the contradiction was its "Representation" paragraph, which gave
   the type `String`'s layout. The two layouts decode the same text to the
   same value; they differ in bytes, and a type's layout is a property of the
   type, never of a representation that another type happens to share.
   Eight bits per character is an explicit layout, `8 bits each`, with a
   byte above 127 `OutOfRange` on decoding.

The cost of the decision is stated, not hidden: widening copies. An `Ascii` is
stored as every `List` is, in slots of the width its element type gives
(`Runtime/sequences.brava`), and that width
holds for a glyph subset of `CodePoint` as it does for every other range: the
narrowest of 1, 2 or 4 bytes that holds the subset's largest code
(R-17-LIST-15). An `AsciiChar` is one byte, so an `Ascii` of `n` characters
is `n` consecutive bytes, with no rule of its own: `List(Byte)` is the same.
A `String` is four bytes per code point, so widening an `Ascii` to a `String`
is one copy, made where the widening is recorded (`CodePointText`,
`SubsetWidens`) and decided by the slot width the value carries, never by its
static type: a store of a code point above 255 into a `List` of one-byte slots
would silently drop its high bits, so a one-byte `List` is never held under a
`String`. The byte-per-element store was first thought a separate design; it
was the general slot-width rule applied to the one element kind it had skipped.

## Why memory is not the wire

The memory width is not the wire width. The default layout of an `Ascii` is
seven bits per character (R-17-ASCII-7), so `Layout.encode` of an `Ascii` is
not its byte string. Code that wants the bytes (a stream, a gateway, a
protocol that is ASCII) uses `to_bytes` and `from_bytes` (R-17-ASCII-8), whose
one-byte-per-character memory form makes both a straight pass, or an explicit
`8 bits each` layout. No terminator is stored; a handoff that needs one adds
it in the gateway's own buffer.

## The element type

`AsciiChar` is `CodePoint'code(0)..CodePoint'code(127)`. The control
characters have neither glyph nor name (only `Tab`, `LineFeed`,
`CarriageReturn` and `Nul` do), so the subset is bounded by members reached
through `'code` (R-02-CODE-3). R-02-SUBSET-4 states this: a subset bound
may be `CodePoint'code(n)` for a static `n`, which must be a member
(`E_GLYPH_NOT_MEMBER` otherwise). The alternative, naming 127 as a member of
`CodePoint`, would put a new name in every program's namespace for one
package's benefit. A subset of `CodePoint` is laid out as a code
enumeration is: the width of its largest code, the member's number written
(R-16-LAYOUT-7).

## The package

`use Ascii` provides `AsciiChar`, `Ascii`, `NotAscii`, `parse`, `upper` and
`lower`. Nothing else is `Ascii`'s: count, indexing, slicing, `&`,
comparison, search and `for` are `List`'s. The package does not export
`to_bounded`, `to_ascii` or `BoundedAscii`: a bounded value is built from a
literal, by growth or by a collect, each proven to fit (R-17-BOUNDED-3), and
`to_list` gives the unbounded counterpart. A `to_bounded(a, capacity)` would
be a second way to fill a bounded list, with a capacity that is a static
expression but not a type argument of a function.

`parse` returns `Result(Ascii, NotAscii)` and not `@Ascii` (`'try`): a
boundary reader needs the position of the first offending code point.

## Message type and wire

`BoundedList(AsciiChar, N)` needs no entry of its own in the sendable
predicate or in `WireEncodableReason`: its element is a scalar (a subset of
an enumeration), so R-13-SEND-1, R-13-SEND-4 and R-13-SEND-6 already make it
sendable, a message type and wire-encodable, with the minimal-width count of
R-17-BOUNDED-4. A plain `Ascii` is unbounded and is, like a `String`,
sendable as a task argument and not a message type.

## Open points

- **A text contract.** `String`, `Ascii` and the bounded forms share
  operation names because they are `List`s; generic code over `List(T)`
  accepts them. A structural contract for "text" (§6) remains a question
  for generic code that wants any text but not any list.
- **Literals as generic arguments.** `append(keyword, "/")` and
  `includes(word, "ell")` pass a literal where the parameter is a generic
  `T` or `List(T)`: the slot's type is known only after `T` is bound from
  another argument, and the checker does not yet retype the literal then.
  Bind it first (`slash: AsciiChar = "/"`). This is a known open gap.
- **Escape characters.** Brava strings have no backslash escapes; an
  `Ascii` holding a control character is built with `append` from
  `AsciiChar` members (`AsciiChar(Tab)`), as a `String` is built from
  `CodePoint` members. `word & member` (a list and one element) type-checks
  but the proof layer does not model it for a subset element.
