## 17.6 Discrete

<!-- R-17-DISC-1, normal -->
The Discrete package provides operations on discrete types
(integer ranges and enumerations).

```brava
package Discrete is
public
    # On a `Cyclic` type (R-02-MOD-8) `succ` and `pred` wrap and carry no
    # requirement (R-17-DISC-2).
    function succ(v: T: Discrete) return T
        require v <> T'last
        ensure  none
    function pred(v: T: Discrete) return T
        require v <> T'first
        ensure  none
    function ordinal(v: T: Discrete) return Integral
        require none
        ensure  none
    function val(of: type T, n: Integral) return T
        require n >= 1 and n <= count(of)
        ensure  none
    function count(of: type T) return Integral
        require none
        ensure  none
    function image(v: T: Discrete) return String
        require none
        ensure  none
    function parse(of: type T, s: String) return T
        require none
        ensure  none
    function try_parse(of: type T, s: String) return Result(T, String)
        require none
        ensure  none

    # `Cyclic` types: enumerations declared `Cyclic` and integer types on a
    # modular scale (R-17-DISC-5)
    function advance(v: T: Cyclic, steps: Integral) return T
        require none
        ensure  none
    function arc(start: T: Cyclic, to: T) yield T
        require none
        ensure  none

    # `code` enumerations (R-02-CODE-3)
    function code(v: T: Discrete) return Integral
        require none
        ensure  none
    # glyph enumerations, element-wise (R-02-GLYPH-6)
    function to_text(xs: List(T: Discrete)) return String
        require none
        ensure  none
    function from_text(s: String, to: type T) return @List(T)
        require none
        ensure  none
end Discrete
```

```brava
use Discrete

tomorrow: Day = succ(today)
yesterday: Day = pred(today)
first_ordinal: Quantity = ordinal(Hearts)          # 1 (1-based; Hearts is the first variant of Suit)
card: Suit = val(Suit, 2)             # Diamonds
suit_count: Quantity = count(Suit)              # 4
name: String = image(Monday)          # "Monday"
day: Day = parse(Day, "Friday")       # Friday (proven: a literal image)

# Result form, for text from outside the program:
parsed: Result(Day, String) = try_parse(Day, user_input)
case parsed is
    when Ok
        process(parsed.value)
    when Err
        log(f"invalid day: {parsed.error}")
end case
```

<!-- R-17-DISC-2, robust, E_UNPROVEN -->
`succ` requires a value other than the last, `pred` a value other
than the first, `val` a position in `1..count(of)`, and `parse` a
string that is the image of a value. A violation would be a
`RangeOverflow` (for `parse`, an `AssertError`), a logic panic, so an
unproven call is rejected with `E_UNPROVEN` (R-00-VERIFY-4). `parse`
therefore serves strings the compiler can see (literals, constants);
`try_parse` returns `Err` for an unrecognised string — use it for
input. On a `Cyclic` type (R-02-MOD-8) `succ` of the last value is the
first and `pred` of the first is the last, so neither carries a
requirement; a subset of a cyclic enumeration is an arc and not a
circle, so on it both keep theirs. `parse` and `try_parse` of an integer
type on a modular scale read one of its residues and no other: `"23"` on
`0..23`, `"-179"` and `"180"` on a centred `-179..180`; `"24"` is no image
of a value and is not reduced to `0` (R-02-MOD-7), and of a `Cyclic`
enumeration they read a member's name.

<!-- R-17-DISC-3, normal -->
`try_val(T, n)` is the panic-free counterpart of `val`: it returns the
value at 1-based ordinal `n` (so `try_val` is present and equal to
`val(T, n)`) when `n` is in `1..count(T)`, and `NONE` otherwise. The
result is the optional `@T`, guarded with `?` before use.

<!-- R-17-DISC-4, normal -->
`code(v)` is the number of a member of a `code` enumeration — for a
`CodePoint`, its Unicode scalar value — the run-time form of `'code`
(R-02-CODE-3). For a glyph enumeration `T` (R-02-GLYPH-6), `to_text(xs)`
is the `String` of the members' glyphs, which always succeeds, and
`from_text(s, to = T)` is the list of the members whose glyphs `s`
holds, or `NONE` when some code point of `s` is no glyph of `T`:
`from_text("GATTACA", to = Base)` is present, `from_text("GATTXCA",
to = Base)` is `NONE`.

<!-- R-17-DISC-5, normal -->
`advance(v, steps)` on a `Cyclic` type is the value `steps` steps after
`v`, wrapping past the last value to the first, and `steps` before `v`
when `steps` is negative; it is `succ` applied `steps` times, and for an
integer type on a modular scale it is `v + steps` in the unit of its scale.
`arc(start, to = stop)` yields `start`, each successor and `stop`, both
ends included, across the last-to-first boundary where the arc crosses it;
with `start == stop` it yields that one value. The arc is the one that
`within(x, start, to = stop)` tests (R-02-MOD-5). A subset of a cyclic
enumeration satisfies `Modular` and not `Cyclic`: a walk across its edge
would yield values outside it, so `advance` and `arc` are not offered on it
(`E_CONTRACT_MISSING`).

```brava
use Discrete

fifth: Pitch = advance(C, 7)                       # G
for d in arc(Saturday, to = Tuesday)               # Saturday, Sunday, Monday, Tuesday
    Io.print_line(image(d))
end for
```

### 17.6.1 Safe alternatives

<!-- R-17-SAFE-1, normal -->
As a general principle, every standard library function whose precondition
the caller must prove (a logic obligation, R-00-VERIFY-4) has a companion that
returns `Result` or `@T` for data no proof covers. No data is trusted
(R-00-INPUT-1): the proven version is for the case where the program has
established, by proof, that the precondition holds; the `Result` or `@T` version
is for data the program has not established, and so for all external data:

| Precondition proven by the caller | Result form (data no proof covers) |
|--------------------------|----------------------|
| `items[i]` | `get(items, i) return @T` |
| `items[p]`, `p: Position(items)` (no proof, R-02-POS-5) | `Position(items)'try(n) return @Position(items)` |
| `collection[key]` | `get(collection, key) return @T` |
| `parse(T, s)` | `try_parse(T, s) return Result(T, String)` |
| — (no panicking decode) | `Utf8.decode(b) return Result(String, Utf8.DecodeError)` |
| `val(T, n)` | `try_val(T, n) return @T` |
| `T(value)` (conversion) | `T'try(value) return @T` (R-02-ATTR-12) |

See rationale chapter 8 for guidance on choosing between panicking and safe versions.
