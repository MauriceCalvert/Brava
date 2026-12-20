# 02. Types and ranges

Brava's type system has one governing idea: types describe the values a
program actually handles, not the registers a CPU happens to have. A
temperature is not a 32-bit integer; it is a reading between -40 and 150. A
Swiss VAT rate is not a double-precision float; it is an exact decimal with
two fractional digits. By making the constraint the type, whole categories
of bugs move from "found during testing if you are lucky" to "rejected at
compile time".


## 1. Range types as the primary integer mechanism

**The problem.** In the C family, the programmer picks an integer type
from a fixed menu — `int8`, `int16`, `int32`, `int64`, signed or unsigned
— and the choice is driven by two questions that have nothing to do with
the problem: "how big could this value get?" and "how many bytes will
that cost me?" A temperature sensor reading 0..4095 ends up as `uint16`,
which also accepts 65535 — a value that means "sensor broken" and should
never inhabit a temperature variable.

**Alternatives considered.** C-style fixed-width primitives with runtime
bounds checks (the programmer's responsibility). Python-style
arbitrary-precision integers with no overflow and no compile-time
guarantees. Ada-style range-constrained subtypes with compile-time range
analysis.

**The chosen solution.** A range type is declared with two bounds:

```brava
type Score is 0..100
type Temperature is -40..150
type PortNumber is 1..65535
type VoltageMv is 0..5000
```

There is no `range` keyword — the `..` operator alone carries the
meaning (§2.1). The compiler picks the representation. A `0..100` type may be stored in
a byte; the compiler may widen for alignment. The programmer never names a
bit width. Range types are contiguous and inclusive at both ends (§2.1);
multi-interval validation and predicate-constrained values use ordinary
`Boolean`-returning functions and wrapping classes (chapter 15 §2.3, §2.4
record the design space).

**Why contiguous only.** Disjoint ranges are coherent but every real
non-contiguous domain turns out to be better served by existing tools. HTTP
status codes are handled by predicate functions. Even-only integers are
handled by a wrapping class. Character classes are handled by Parse atoms
(§17.22). Allowing disjoint ranges would double the
surface area of every range concept — iteration, attributes, case dispatch,
subtype intersection, arithmetic — and invite refinement types (a separate,
vastly more complex design space that Brava is not trying to occupy).

**Why.** The range is the only thing the programmer actually knows. They
know a sensor cannot read below 0 or above 4095. They do not know (and
should not decide) whether this is stored in 8, 16, or 32 bits. By
capturing the actual constraint, we get three things for free: the
compiler rejects out-of-range literals at compile time; it picks the
most efficient representation; every assignment and conversion is guarded
by the type's contract without the programmer writing a bounds check.

See §2.1.


## 2. Conversions are explicit

**The problem.** C's integer promotion rules silently convert signed to
unsigned, narrow to wide, and integer to float, each conversion potentially
changing the value's meaning. JavaScript's `==` coerces types in ways that
surprise experienced programmers. Even "safe" widenings (int32 to int64)
can mask logic errors: passing a pixel coordinate where a world coordinate
was expected, a widening conversion silently lets it through.

**Alternatives considered.** Allow "safe" widenings (subrange into super-
range) implicitly — Ada's rule. Allow implicit conversion between types of
the same underlying kind (Go's rule). Require explicit conversion
everywhere (Rust's rule).

**The chosen solution.** Conversions are explicit except where safety is
provable by construction. Within a named subtype chain,
narrower→wider assignment is implicit — every `PositiveIndex` value is
a valid `Index` value by construction (§2.3.1) — and an `Integral` produced
by `count()` commits to a bounded subtype with an implicit
range check, because the assignment *is* the commitment to a domain
(§2.3.1). Every other crossing — wider→narrower, sibling subtypes,
unrelated domains — uses the target type name as a function:

```brava
type VoltageMv  is 0..5000
type RawReading is 0..4095

battery: VoltageMv  = 3300
reading: RawReading = 2048
scaled:  VoltageMv  = VoltageMv(reading)    # explicit: unrelated domains
```

A conversion must be proven to fit its target range; one that could
violate it is rejected (`E_UNPROVEN`, spec R-02-CONV-2), and the
checked form for unproven values is `Temperature'try(x)`:

```brava
too_hot: Temperature = Temperature(10_000)    # E_UNPROVEN: 10 000 outside -40..150
```

**Why.** When types carry semantic meaning through range constraints, an
implicit conversion is not just a bit-width change — it is a claim that a
value from one domain is valid in another. That claim must be explicit.
The minor inconvenience of writing `VoltageMv(reading)` is a feature: it
forces acknowledgement of the domain crossing and makes every such
crossing visible in code review. Subtype-to-ancestor widening is the one
implicit case kept: it cannot fail and cannot change meaning — the
narrower type's values are the wider type's values by declaration — so
an explicit form there would document nothing.

**Conversions never round.** `T(x)` is legal only where no precision
can be lost — widening a decimal, integer to decimal, integer to float
within the mantissa's exact range. Every loss of precision is a call to
`round` with a mode the programmer names; there is no default
(§2.10, §17.4). Three reasons. *Undefined behaviour:* float-to-decimal
was lowered through an unchecked `fptosi`, so `Currency(1e38)` was
LLVM poison, not a panic. *Wrong answers:* `0.29 × 100` as a double is
28.999999999999996, so truncation made `Currency(0.29)` 0.28, and a
double's ~16 digits silently lost precision on wide decimal types.
*Implicit rounding hides a decision:* half-to-even suits statistics
but is legally wrong elsewhere — euro conversion (Regulation 1103/97)
rounds ties up, Swiss cash rounds to 0.05, a pixel index wants `Floor`
and a page count `Ceiling`. The mode set is Java `BigDecimal`'s and the
IEEE 754-2008 decimal rounding attributes. Decimal and float never
convert directly: exact money and approximate measurement are
different promises, and the crossing goes through a named integer type
that states the unit (`cents`). The earlier implicit half-to-even
conversions are recorded in [chapter 15](15_what_was_rejected.md) §9.5.

See §2.3.1, §2.10.


## 3. Declaration form: annotation types the literal

**The problem.** With user-defined range types, the same literal inhabits
many types. `42` is a valid `Score`, a valid `PortNumber`, and a valid
`Temperature`. Some way is needed to tell the compiler which.

**The chosen solution.** The type annotation on the left
types the literal on the right. There is no constructor-call wrapping of
literals:

```brava
score: Score = 42                              # scalar + literal
rate: VatRate = 7.7                       # decimal literal
home: Location = Location(lat = 51.5, lng = -0.1)   # constructor; still annotated
converted: Temperature = Temperature(reading)      # conversion from another type
```

`Currency(50.0)` is reserved for conversion — wrapping `50.0` in its own
type is redundant ceremony and does not appear in idiomatic code.

**Why.** The annotation already identifies the type; requiring `Score(42)`
as well is noise. Constructor calls remain the way to convert between
types (`Temperature(reading)` where `reading` has some other type) and the
way to build composite values (groups, classes, union variants). Scalar
construction from a literal is just assignment with the type taken from
the annotation.


## 4. Integral: the courier, not a type you store

**The problem.** Every collection needs to report a size. Every length,
cardinality, and ordinal query needs a return type. The question is
which — and whether programmers should be allowed to store values of it.

**Alternatives considered.** Unbounded abstract integer categories
backed by tagged-word representations with silent heap promotion on
overflow — the approach trades a predictable arithmetic regime for
hidden allocation work that the programmer cannot price or bound,
unsuitable for the avionics and medical-device target domains. A
storable platform-sized integer (the C `size_t` route) — every "how
many" would then live in a type whose bounds say nothing about the
problem, and the language's own default integer would undercut the
range-type discipline of §1. A storable `Natural` — it needs an upper
bound, and the obvious one is pointer width, which brings target
dependence back.

**The chosen solution.** `Integral` is the implicit supertype of every
integer range subtype (§2.2): all the integers, exactly, one flavour, no
storage of its own. It is the type of exact intermediates, of the
producers `count()`, `'count` and `Discrete.ordinal`, and of
integer named numbers (§2.12). Any code may write it as a parameter or
return type, and nowhere else: a variable, field or collection element
of type `Integral` is told that integer results must be bound to a named
range type. The consumer site commits the value to a named bounded
subtype, which performs the range check (the assignment is the
commitment — §2.3.1). The standard library may also spell the type
`UniversalInteger`, and only there store it.

```brava
type InventorySize is 0..100_000

size: InventorySize = count(items)    # commit the courier to a domain
```

When a specific bound matters — serialisation fields, protocol widths,
storage layouts — the programmer declares the range type that says so
(`type PortNumber is 0..65535`). Signed quantities likewise get their
own declared range type.

**Why users may write it in signatures**. With the name visible only to the standard library,
`count()` and `"[]"` could accept or return any integer, while a
user's `nth` had to pick one range type and force conversions on every
caller using another. Allowing `Integral` in parameters and returns
gives user code the same power without allowing it to be stored, so
every stored integer still has a named bounded range. The storage
prohibition (`E_INTEGRAL_STORAGE`) is the price of a nameable courier;
the error message says what to do. `Integral` says "any integer"
without the non-negative suggestion of the old `Count`, and the integer
half of the named-number model (§2.12) was already this concept —
exact, unbounded in meaning, never stored, converting at the use site —
so one concept replaces two. The stdlib-only name of 2026-10-24 is
recorded in [chapter 15](15_what_was_rejected.md) §9.23. The
two flavours of the former `Count`, its word-width storage and the
prohibition on arithmetic are recorded in [chapter 15](15_what_was_rejected.md)
§9.4.

**Exact arithmetic, checks at binding.** Integer arithmetic is exact:
every intermediate holds its true mathematical value and is not
range-checked. Only a value *bound* to a range subtype — by assignment,
return, or explicit conversion — must lie within the declared bounds,
and the compiler proves that it does or rejects the program (§2.8,
§0.1.1; chapter 11 §15). The compiler evaluates each
sub-expression at the narrowest width its worst case needs (16, 32, 64
or 128 bits), computed from the operands' declared ranges; an
expression whose worst case needs more than 128 bits is a compile error
(§2.1). Because every operand has a named bounded range, the worst case
is always known statically: small ranges still compile to narrow
instructions on a microcontroller, and `Math.quotient(a * 3, 4)` gives
the true answer whenever that answer fits the bound type, on every
target. GNAT's "minimized" overflow mode uses the same technique; Brava
makes it the only mode and enforces the ceiling at compile time. The
formal semantics uses plain integers, and the implementation proof is
interval arithmetic — each chosen width contains its computed range.
Word-width evaluation, the earlier rule, is recorded in
[chapter 15](15_what_was_rejected.md) §9.3.

**Why.** Storage must commit to a bounded domain because the range is
the program's model of the value: every quantity in the target domains
has a known range derived from the problem (a sensor reading is 0..4095,
a port number is 0..65535, a percentage is 0..100), and a value outside
it means the model is wrong. If the courier were storable it would become
the path of least resistance — the `int` of Brava — and that knowledge
would never be written down. Making it an unstorable courier keeps the
convenience of `size: Size = count(items)` (one implicit, range-checked
commitment) without giving up the discipline. Range panics carry the
offending value and the violated bound to the handler.


## 5. Integer literal polymorphism

A bare integer literal has no inherent type; it is typed from context —
the declared type of the binding, the expected parameter type, the type
of the other operand (§1.3.5).

```brava
score: Score   = 42           # types as Score (0..100)
port: PortNumber = 8080  # types as PortNumber
items[42]                 # types from the [] signature
total: Score = 40 + 2     # both literals type as Score
```

With no context at all, an integer literal is a static `Integral` —
which user code cannot store (§2.2) — and a bare `answer = 42` is in any
case an assignment, not a declaration (§4.7: every declaration is
annotated). A real literal with no
context is a compile error. Literal polymorphism does not introduce any
new ambiguity; an overload ambiguity on a literal (`process(0)` against
both `Index` and `Score` overloads) is a compile error, disambiguated
with `process(Index(0))`.


## 6. Exact decimal by default, approximate is opt-in

**The problem.** IEEE 754 binary floating point cannot represent 0.1
exactly. `0.1 + 0.2 != 0.3` is a bug factory in every language that uses
binary float as the default real type. Financial calculations, tax
computations, display formatting, and any domain where humans expect
base-10 arithmetic all break in subtle ways.

**Alternatives considered.** Default to binary float and provide a decimal
library. Provide only decimal (safe but slow for scientific computing).

**The chosen solution.** Every real type declares its flavour, and
exact decimal (`delta`) is the one the language positions as the normal
choice. The programmer specifies the smallest representable difference
— a clean power of ten — and the range:

```brava
type Currency is delta 0.01 0.0..999_999_999.99
type VatRate is delta 0.000_1 0.0..1.0
type Voltage is delta 0.000_1 0.0..5.0
```

`Currency(0.10) + Currency(0.20) == Currency(0.30)` is guaranteed. The
`digits` form opts into IEEE binary float when performance matters more
than decimal exactness; its range clause is mandatory, so even float
types declare a finite domain:

```brava
type Coordinate is digits 6 -1e38..1e38
type AudioSample is digits 6 -1.0..1.0
```

`==` and `<>` are compile errors on `digits` types — there is no
bit-exact float equality to misuse. Ordering (`<`) remains available,
and comparison is by tolerance through a named function the programmer
writes:

```brava
function near(a: Coordinate, b: Coordinate,
              tolerance: Coordinate) return Boolean
    require tolerance >= Coordinate(0.0)
    ensure none
is
    return Math.abs(a - b) < tolerance
end near
```

No sentinel values flow: an operation that could produce NaN, or an
intermediate that could reach ±∞, is rejected at compile time, and every
float binding is proven inside its finite range (§2.4.2; chapter 21 §4).

**Why.** Most programs deal with money, quantities, scores, measurements,
and display values — domains where decimal exactness is the correct
default. The programmer who needs IEEE-float performance for game physics
or signal processing knows they need it and opts in. The programmer
writing a payroll system should not have to remember to opt in to
correctness.

Tolerance-based comparison is the right tool for approximate values:
the programmer states the precision their problem needs in one named
function, and the forbidden `==` ensures no comparison site silently
falls back to bit equality.

See §2.4.


## 7. Byte is pure; fixed-width integers are not

**The problem.** Every program needs to handle raw binary data: I/O
buffers, network protocols, file formats, hashing. But most languages
also provide a zoo of fixed-width integers (`int8`, `uint16`, `int32`,
`float64`) that exist for hardware interop, not for domain modelling.

**The chosen solution.** `Byte` is an ordinary range type,
`type Byte is 0..255`, declared in the `Core` prelude and available
everywhere in pure Brava. It is the universal serialisation unit; a
`List(Byte)` is stored as contiguous octets so gateways pass buffers
without copying. Structured data in bytes is decoded with a layout,
in ordinary code (`Layout.decode`, spec §16.11.6), so `List(Byte)` at
an interface means opaque content or a byte algorithm, not a format
left for the caller to dissect.

```brava
buffer: List(Byte) = read_file(path)           # I/O buffer
digest: List(Byte) = sha_256(message)          # hash output
frame:  List(Byte) = encode_modbus(request)    # protocol payload
```

Fixed-width integers (`Int8`, `Int16`, `Int32`, `Int64`, `Uint8` through
`Uint64`), IEEE binary floats (`Float32`, `Float64`), SIMD vector types
(`Vec4F32`, `Vec8F32`), `Pointer`, and `Size` all live in the
`Hardware` package (§17.21). Using `Hardware` outside a gateway is a
compile error (§16).

**Why.** A byte is 0..255 by ISO definition, not by CPU dictate. It is
the universal data quantum that every I/O operation, every network
protocol, every file format speaks. Forcing programmers to `use Hardware`
to read a file would be absurd. It needs no built-in status, only one
shared name: integer types are nominal, so if each library declared its
own `0..255`, every hand-off between encoding, I/O, hashing and
cryptography would need a conversion. Its arithmetic is the exact range
arithmetic of every integer type (§1).

Fixed-width integers, by contrast, are a hardware concern. A `Uint16`
exists because some register is 16 bits wide or some protocol field is 16
bits long. Making them gateway-only sends the right message: use
constraint-based range types for domain logic; reach for `Hardware.Int32`
only when talking to hardware or a foreign API that demands a specific
width. Their arithmetic wraps (chapter 12 §12), which is one more reason
they must not reach ordinary code. The gateway's public interface
converts to pure types at the boundary (§16); `Hardware.Uint8` ↔ `Byte`
is free.


## 8. Text is a list of code points

**The problem.** Text was the last special type. A `String` class had
its own indexing, iteration and UTF-8 representation, specified apart
from `List`; a character was a one-character `String`; DNA, playing
cards or Morse code, which are also sequences of symbols, got none of
text's literals or operations; and an invalid-UTF-8 value had to be
kept out by a checked constructor and an invariant stated separately
from the type.

**The chosen solution**. `CodePoint` is an ordinary
enumeration of every Unicode scalar value, declared in `Core` as a
`code` enumeration (spec §2.5.2), and `String` is `Core`'s name for
`List(CodePoint)` (§3.6). Any enumeration may carry glyphs, so
`List(Base)` for DNA and `List(Suit)` for cards get the same literals,
operations and conversions as text. Positional operations — `[]`,
`slice`, `count` — come from `List`.

```brava
type Base is ("A", "C", "G", "T")
dna: List(Base) = "GATTACA"
name: String = "Alice"
first: CodePoint = name[1]          # "A"
for c in name                        # c is a CodePoint
    case c is
        when "a".."z" | "A".."Z"
            letter()
        when others
            other()
    end case
end for
```

**Why.**

*One mechanism, not two.* Making `CodePoint` an ordinary enumeration
lets text, DNA, cards and Morse share literals, positional operations
and conversions, with nothing added for text alone.

*Validity by construction.* The enumeration has no surrogate members,
so no `List(CodePoint)` can be invalid. The checked constructor, the
UTF-8 invariant and the O(N) indexing note all became unnecessary.

*The surface matches the core.* Featherweight Brava (chapter 27)
already defined a string as a list of code points; the surface
language now says the same, so the proofs cover text without a
translation rule.

*Proof stops at gateways.* Parsers are pure, deterministic and among
the most bug-prone code written. Keeping them on the pure side of the
line keeps them verifiable, and gateways stay thin. The line is
dependence on the outside world, not whether a human reads the
result: decoding bytes already in hand is pure; reading them, the
operating system's names (`OsName`) and locale collation are not.

*Storage is premature optimisation.* A plain four-byte store gives
O(1) indexing now. If memory ever matters, a per-string width of one,
two or four bytes keeps O(1) and changes nothing visible. A UTF-8 store
with O(n) indexing is ruled out by the O(1) promise — the C++
`vector<bool>` trap of a container whose cost model differs from its
siblings'.

*Literals by context, names by lookup.* A bare glyph is a literal, so
it takes its type from context like a number, and an
ambiguous one is qualified with a type-name call, `Base("A")`, a
static literal conversion. Glyph attributes use the
existing names: position is `'ordinal` and the next member
`Discrete.succ`; `'code` is new because the number of a
`CodePoint` is not its position above U+D7FF.

The 24 Oct 2026 rules on exact code-point sequences now hold by
construction: equality is `List` equality, ordering is `List`'s
lexicographic order over code points, and every value is valid.

**Precedent.**

| Source | What Brava takes | What Brava does differently |
| --- | --- | --- |
| Ada `Character` and `String` | A character type is an enumeration; character literals are enumeration literals; string literals for arrays of such types | Runs in declarations; name and glyph separate; derived conversions; one name, no array/string split; no character literals, one quoted form typed by context |
| Swift `String` | Text as a sequence under a shared positional contract | Code points, not grapheme clusters; O(1) indexing |
| Rust `OsString` | Operating-system names as their own type, not text | Equality only; both conversions fallible |
| Python PEP 393 | Adaptive-width storage as the later optimisation | Not adopted now |

Chapter 15 §9.30 records the superseded position (text is one type; a
character is a one-character `String`).


## 9. Bytes are an encoding

**The problem.** A text has two lengths: the number of code points and
the number of bytes in some encoding of it. Confusing the two causes
buffer overflows, truncation bugs and protocol errors.

**The chosen solution.** A `String` has one length, `count(s)`, the
number of code points, like any `List`. Bytes exist only as an
encoding, made explicitly by the `Utf8` codec (spec §17.30):

```brava
type Width is 0..1_000_000

characters: Width = count(name)                                     # code points
bytes: Width = Utf8.byte_length(name)                          # bytes in UTF-8
bytes: List(Byte) = Utf8.encode(name)
text: Result(String, Utf8.DecodeError) = Utf8.decode(bytes)
shown: String = Utf8.decode_replacing(untrusted)           # lossy, named
```

**Why.** Text processing needs code-point semantics ("the fifth
character", "the width for padding"); wire protocols need byte
semantics. Putting the bytes behind a named encoding keeps both
available and impossible to confuse, and it removes the panicking
`from_bytes`: a decode that panics on bad data is a run-time failure
no proof can rule out, so the one decode returns a
`Result`, and lossy decoding is a separate function whose name says
so. A source that does not promise UTF-8 at all — an operating-system
name — gets its own type, `OsName`, rather than a `String` that might
not be one. Chapter 15 §9.31 records the superseded position.


## 10. Type attributes

Every type exposes compile-time attributes. A selection:

```brava
Score'first          # 0
Score'last           # 100
Score'range          # 0..100    (a Range value, usable as an iterable)
Score'count          # 101       (cardinality)

Day'first            # Monday
Day'last             # Sunday
Day'count            # 7

Coordinate'digits    # 7
Monday'name          # "Monday"  (literal variants only)
Monday'ordinal       # 1         (literal variants only)
```

`'name` and `'ordinal` are literal-only; runtime conversion of an
enumeration variable goes through `Discrete.image` and
`Discrete.ordinal` (§17.6). On `Integral` the attributes
`'first`, `'last`, `'range`, and `'count` are compile errors: it has no
bounds.
Code that cares about a specific bound declares its own range type;
gateway code that needs the machine word reads the
`Hardware.WORD_MAX_*` constants (§17.21).

See §2.9.


## 11. Compile-time rejection, not runtime surprise

Range constraints are part of the type, so the compiler performs static
range analysis wherever possible:

```brava
type Sensor is 0..4095
type DisplayValue is 0..255

raw: Sensor = read_sensor()
shown: DisplayValue = DisplayValue(raw)    # compiler sees raw may exceed 255
```

The explicit conversion makes the narrowing visible. When the conversion
is provably safe (source range ⊆ target range) the compiler elides the
runtime check; when it provably fails (source ∩ target = ∅) the compiler
may warn about the guaranteed panic (§0.1); when it merely narrows, the
runtime check stays. Subtypes narrow further and the compiler tracks the
narrowed range:

```brava
type SafeSensor is Sensor 0..255
sr: SafeSensor = ...
shown: DisplayValue = DisplayValue(sr)   # provably safe, no runtime check
```

**Why.** Static range analysis sits in a sweet spot between "no checking"
and dependent types. It catches the common numeric bugs — overflow,
truncation, out-of-range assignment — without requiring the programmer to
write proofs. The cost is zero at runtime for operations the compiler
verifies statically, and a bounds check for the rest.

See §2.1, §2.3, §2.8.


## 12. The Numeric constraint

**The problem.** Generic numeric functions (abs, sum, scaled
accumulation) need a way to accept any type that supports arithmetic.

**The chosen solution.** `Numeric` is the constraint the standard
library names for "any arithmetic type" — the integer range types and
both real families (§17.4). It appears as an ordinary contract
constraint on a type parameter:

```brava
function abs(x: T: Numeric) return T                # Math (§17.4)
    require none
    ensure  none
function sum(s: List(T),
             field: function(T) return N: Numeric)
    return N                                        # Query (§17.2)
    require none
    ensure  none
```

`Numeric` does not promise `/`. Division splits by family: `/` is
defined on real operands only — a `delta` quotient additionally names
its destination precision and mode, `round(a / b, to = T, mode = m)`
(§2.4.1) — and integer quotient
and remainder are the named functions `Math.quotient` /
`Math.remainder` (§13 below). A generic function that divides therefore
commits to a real family; one that only adds, subtracts, multiplies,
and compares runs across the whole numeric tower.

`Numeric` does *not* require `Equatable`. Approximate reals are
`Numeric` (arithmetic is defined) but not `Equatable` (`==` is a
compile error on them, §2.4.2). Generic numeric code that needs
equality must say so separately — which is exactly the point: most of
it does not.

`sum` of an empty sequence is `0`, the additive identity (§17.2): every `Numeric` type — integer ranges, `digits`, `delta` —
has one, so the empty fold has a natural answer and needs no proof of
non-emptiness. `average` of an empty sequence has none (it would divide
by zero) and still requires a non-empty sequence. The superseded
"empty sum panics" position is in [chapter 15](15_what_was_rejected.md) §9.39.

**Approximate and Exact**. `Numeric` is joined by two built-in contracts,
`Approximate` (every `digits` type) and `Exact` (every `delta` type),
satisfied by definition and usable only as placeholder constraints
(spec R-06-STD-3). Real types have no supertype, so a maths library
written against one type — `Coordinate`, `digits 6` — silently cut a
`digits 15` argument to single precision and back. Generic signatures
(`sqrt(x: T: Approximate) return T`) give each instance its argument's
own width, which is also what correct rounding needs: each instance
rounds once to its own format. Reals cannot use the `Integral` approach:
an integer in transit loses nothing, but no run-time representation
holds every real exactly. Decimals get `abs`, `min`, `max`, `sign` and
the named roundings; transcendental results are irrational and have no
place on a decimal grid. Real literals and real named numbers are
nameless *static reals*, committed to a type where used; nobody writes
the real universal, so it needs no name.

See §17.4, §17.2.

## 13. Integer division is a function, and it is Euclidean

**The problem.** `/` on integers silently discards the remainder, and
the sign of the remainder on negative operands differs by language (C
truncates toward zero, Python floors). Sign-handling bugs cluster
around integer division more than around any other operator.

**The chosen solution.** `/` is not defined on integer operands at all
— it is a compile error directing the programmer to `Math`. Integer
quotient and remainder are named functions with Euclidean semantics:
`Math.remainder(a, b)` is always in `0..|b|-1`, and `Math.quotient(a,
b)` is the unique integer satisfying `a = quotient*b + remainder`. Both
panic `DivisionByZero` on a zero divisor. Real `/` (on `delta` and
`digits` operands) is unaffected (§9.7).

**Why.** First, the operator's absence forces a choice the operator
would hide: writing `Math.quotient` acknowledges that information is
being discarded. Second, the Euclidean convention — a non-negative
remainder regardless of operand signs — matches cyclic indexing,
hash-bucket placement, and periodic arithmetic without the sign
correction every truncating language forces, and it is the convention
with the cleanest algebraic statement.

See §9.7, §17.4. Chapter 26 gives the full comparative rationale —
the three division conventions, why Euclidean, why named functions
rather than an operator, and the rejected alternatives.


## 14. Unions carry one tag per value

**The problem.** A union value is "exactly one of the listed types, and
the compiler knows which" (§5), but three gaps made the claim false.
Overlapping members made tags ambiguous: with `Index | PositiveIndex`,
implicit narrower→wider assignment lets a `PositiveIndex` value — or
the literal `5` — fit both members, and `case` dispatch depends on the
answer. Nested injection (`Circle` into `Drawable` via `Shape`) was
never specified. And equality contradicted itself: direct `==` on a
union of Equatable members compiled, yet such a union was "not
Equatable", so it could not be a `Set` element.

**The chosen solution.** Members are disjoint (no ancestor/descendant
pair; sibling nominal types are fine); a value enters through the one
member its type is assignable to, and a bare literal into a union with
several integer members names its member (`Tally(5)`); nested injection
follows a unique path that the tag records; a union whose members are
all Equatable is Equatable, derived as for groups (same member, equal
payload). `Comparable` is never derived (§5).

**Why.** Each union value then has one statically determined tag — the
standard tagged-sum model the formal core needs — and direct `==`,
`Map` keys and `Set` elements agree by construction.


## 15. Enumerations: order is structural, `<` is chosen

**The problem.** An enumeration has a declaration order whether or not
its values are meaningfully ordered. `Day` and `TrafficLight` need
`'first`, `'range` and iteration; only some enumerations (`Rank`,
`Severity`) mean something by `<`. The spec called every enumeration
"ordered" and `Comparable`, although the 2026-04-22 decision had made
`Comparable` opt-in. And a literal shared by two enumerations
(`TrafficLight.Red`, `Colour.Red`) was neither defined nor forbidden.

**The chosen solution.** Declaration order is structural and drives
`'first`, `'last`, `'range`, `for`, `Monday..Friday` and
`succ`/`pred` for every enumeration. The comparison operators exist
only on an enumeration declared `Comparable`, written before the
variant list as the April amendment chose: `type Rank is Comparable
(Six, ..., As)`. Literals are scoped to their type: the qualified
`Colour.Red` is always legal, and a bare literal resolves by lookup —
unique among visible enumerations, or the choice of a `case` on its
type — never by guessing from an expected type (§2.5).

**Why.** Separating order from comparison lets a traffic light be
iterated without claiming `Red < Green` means anything, while a card
rank can be compared. An enumeration is then a union of data-free
variants plus declaration order; giving both the same scoping rule
keeps that door open.

**Names by lookup, literals by context**. Union variants now follow the same
rule: R-05-BARE-1 used to resolve a bare variant against the expected
type of an annotation, a return or a parameter, so `cmd: Command = Quit`
was legal while the same `Quit` elsewhere needed qualifying. A reader
should know what a bare name means from the name and what is visible,
without working out the expected type; the `case` exception costs
nothing, since the scrutinee fixes the type outright. Literals — numbers,
strings — still take their type from context, because a literal names
no declaration. A type-name call `X(...)` likewise has one meaning per
kind of `X`, found by lookup: the old claim that types and values are
told apart by spelling was false for literals and variants, which are
spelled like types ([chapter 15](15_what_was_rejected.md) §9.24).

**Enumerations are variant lists**. An
enumeration is no longer a separate construct: `(...)` declares new
variants, with or without data, and `A | B` only combines types that
already exist. An enumeration is the discrete case — a variant list
whose variants carry no data — and its order, `'range` and `Discrete`
follow from that alone. Every rule about variants is then stated once.
Mixing new variants and existing types in one declaration was removed:
a data-free name in a union block could be a new variant or an existing
type depending on what happened to be visible, so declaring an unrelated
type elsewhere could change a union's meaning silently. With two forms
the syntax decides; the cost is one line, naming the variant list first.


## 16. Number formatting is exact

**The problem.** The `:.N` specifier rounded without naming a mode,
contradicting the rule that every rounding is named (§2). Its
description treated `digits` as a scaled decimal integer, the model
from before `delta` became the decimal type. Default float output was
unspecified, and platform `printf`-style conversion differs between C
libraries, which would break the bit-identical promise at the very
point where a program's results become visible.

**The chosen solution.** Default formatting is exact or
shortest-round-trip and identical on every platform (§17.5): floats
print the shortest decimal that reads back to the same value, computed
with Ryū, under a fixed rule for when an exponent appears, always with
a decimal point (`3.0`, so a real never reads as an integer, chapter 15 §9.41), and never `-0`; decimals print exactly at their
own scale (`Currency` always two places), with at least one place;
integers, enumerations and Booleans print exactly; a derived
group prints `Name(field = value, …)`. `:.N` is deleted; fewer digits
are a named rounding, `fixed(x, places, mode)`.

**Why.** Shortest round-trip is the established standard — Steele and
White's problem, solved efficiently by Ryū — and it is a pure function
of the value, so output is as reproducible as the arithmetic behind it.


## 17. Positions are typed by their list

**The problem.** Every subscript is a proof obligation (spec §0.1.1),
and the proof is fixed to path-sensitive interval analysis
(R-00-VERIFY-7) so that every compiler accepts the same
programs. Intervals cannot relate two variables. The spec's own idiom —
`for i in 1..count(list)` with `list[i]` in the body (R-09-RANGE-5), and
R-17-LIST-1's "index proven in `1..count(s)`" — needs the fact `i <=
count(list)`, which no interval holds: `i` lies in `1..MAX_LENGTH` and so
does `count(list)`, and nothing says which is larger. The idiom the
language taught was one it could not prove.

**The chosen solution.** Put the relation in a type (spec §2.13). `Position(xs)` is the type of the valid positions of the
list bound to `xs`: `1..count(xs)` of that value. `xs'range`,
`first_position`, `last_position`, `index_of` and `Position(xs)'try(n)`
produce positions; comparison, `min`, `max`, `midpoint`, `next` and
`previous` keep them (the midpoint of two valid positions is valid, so
binary search needs no proof); other arithmetic widens to `Integral`. A
subscript, element update, `remove`, `insert` or `slice` by a position
needs no proof at all — it is discharged by type checking, and the
analysis stays interval-based with no exception to R-00-VERIFY-7.
Because Brava values are immutable, a position can go stale only by
rebinding `xs`: any assignment other than an element update, a loan or
a move kills the positions in scope, by the same dead-binding tracking
already used for loans and moves (R-00-MUTABLE-20). A parameter can be a
position of an earlier parameter (`swap(mutable xs: List(T), i:
Position(xs), j: Position(xs))`), and a result can be one, so index
algorithms compose. Positions are confined to locals, parameters,
results and `for` variables, where the binding they depend on is in
scope; a stored index is an `Integral`, narrowed back with `'try`.
`indexed`, `pairs` and `windows` cover most loops that would otherwise
need an index at all.

**Why.** It is the canonical solution — the `Fin n` of dependent type
theory, Ada's `A'Range` loops, Scala's path-dependent types — in the
smallest form that does the job: the dependence is only on a list
binding, never on an arbitrary expression, and it ends at reassignment,
which fits immutable values, `'try`, `@T` and dead-binding tracking
without a dependent type system. The alternatives (chapter 15 §9.48)
either made the analysis relational by exception or left index
algorithms with `NONE` branches that cannot happen.


## Summary

| Concept | Mechanism | Spec |
|---|---|---|
| Integer constraint | `type X is low..high` (contiguous) | §2.1 |
| Size courier | `Integral` (implicit supertype, written only in parameter and return types) | §2.2 |
| Exact real | `delta D low..high` (D a power of ten) | §2.4 |
| Approximate real | `digits N low..high` (range mandatory) | §2.4.2 |
| Raw byte | `Byte` (`type Byte is 0..255` in `Core`) | §2.6 |
| Text | `String` = `List(CodePoint)`; `CodePoint` a `code` enumeration | §3, §2.5.2 |
| Explicit conversion | `TargetType(value)` | §2.10 |
| Integer overflow | exact intermediates; binding proven in range at compile time (`E_UNPROVEN`); 128-bit compile-time ceiling | §2.1, §2.8, §0.1.1 |
| Integer quotient / remainder | `Math.quotient` / `Math.remainder` (Euclidean) | §9.7 |
| Generic arithmetic | `Numeric` constraint | §17.4 |
| Union tags | Disjoint members, unique injection, derived `==` | §5 |
| Number formatting | Exact / shortest round-trip; `fixed(x, places, mode)` | §17.5 |
| Enumeration order | Structural for all; `<` only if `Comparable` | §2.5 |
| List positions | `Position(xs)`: proof-free subscripts, killed on reassignment | §2.13 |
