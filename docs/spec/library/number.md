## 17.56 Number

*Non-normative status note.* `Number` is implemented:
`standard_source/Number/number.brava`, pure Brava, in Core. Its exact
reading is the one `Json` uses for typed numbers (R-17-JSON-9): `Json`
takes `read_decimal`, `scaled_value` and `decimal_real` from this package. The fixtures are
`R-17-NUMBER-*`. `parse(text, to = Speed)` returns the quantity itself for a
`digits` type (R-17-NUMBER-9, finding #2951). For a `delta` type the program
attaches the unit where it names it (R-17-NUMBER-8): a generic body cannot yet
round a reading onto a `delta` grid.

<!-- R-17-NUMBER-1, normal -->
**The text of a number.** `read(text)` returns the exact reading of
`text`, which is the whole of a number: an optional sign (`-` or `+`),
one or more digits, an optional point followed by one or more digits, an
optional exponent (`e` or `E`, an optional sign, one or more digits), and
nothing else. There is no `.5`, no `5.`, no space, no underscore, no
`inf` and no `NaN`. The text has at most `MAX_NUMBER_LENGTH` (4096)
characters. The result is `Result(Reading, NumberError)`: `Empty` for the
empty text, `TooLong` past the limit, `Malformed` otherwise, with the
position of the first character that is not part of a number (R-17-NUMBER-5).

```brava
read("-12.50")       # Ok: -12.5
read("1.5E-7")       # Ok
read("5.")           # Err: Malformed at 2
read(" 1")           # Err: Malformed at 1
```

<!-- R-17-NUMBER-2, normal -->
**The reading is exact.** A `Reading` holds the sign, the significant
digits without leading or trailing zeros (the empty list is zero), and a
power of ten: `(-1)^negative · digits · 10^exponent`. Up to
`MAX_DIGITS` (800) significant digits are kept; a set `sticky` flag says
that non-zero digits followed, and an exponent past `MAX_EXPONENT`
(100 000) in magnitude is held at it. `places(r)` is the number of
digits after the point the reading needs: 0 for a whole number, for zero
and for `1.0e3`, 2 for `12.25`.

<!-- R-17-NUMBER-3, normal -->
**An exact decimal.** `decimal(r, grid)` is the value of the reading as
a `Decimal`, the type `delta 1.0e-18 -1.0e20..1.0e20`. It
never rounds: a reading that needs more than `grid` places (`grid` at
most 18), or has a sticky tail, is `OffGrid`; a magnitude of `1.0e20` or
more is `OutOfRange`. A program that reads a `delta` value with `p`
places passes `grid = p`, and gets the value or the fault, never a
neighbour of it (R-02-CONV-7).

<!-- R-17-NUMBER-4, normal -->
**A correctly rounded real.** `real(r, width)` is the `digits` value
nearest the reading, rounded once, ties to even, in the significand of
`width`: `Binary64` (53 bits, the `digits 7..15` types) or `Binary32`
(24 bits, `digits 1..6`), the latter rounded from the exact reading and
not from a double. A reading below the smallest non-zero value of the
width is rounded to zero or to that value by the same rule; one that
rounds to 2^1024 (2^128) or beyond is `OutOfRange`. The value is wrapped
as a `Real`, the type `digits 15` over the finite binary64 values. `-0` reads as `0.0` (R-02-FLOAT-ZERO-2).

<!-- R-17-NUMBER-5, normal -->
**Faults are values.** Every function of the package returns a `Result`
with a `NumberError` and never panics on its text. `NumberError` has the
`fault`, a `position` (the 1-based character where the text stops being
what was asked for, one past the end when it ends too soon, 1 for a
fault of the whole) and a `message` naming both what was found and what
was expected. The faults:

| `NumberFault` | when |
|---|---|
| `Empty` | the text is empty |
| `TooLong` | the text has more than 4096 characters |
| `Malformed` | the text is not a number (R-17-NUMBER-1), or has text after it where none is allowed |
| `BadSample` | the sample of R-17-NUMBER-6 does not start with a number |
| `UnitMissing` | a quantity's text ends after the number |
| `UnitMismatch` | the text after the number is not the symbol |
| `OffGrid` | a decimal needs more places than the grid |
| `OutOfRange` | a value is outside `Decimal`, or past the largest finite value of the width |

<!-- R-17-NUMBER-6, normal -->
**A quantity.** `read_quantity(text, like)` reads `text` as a number
followed by exactly the text that follows the number in `like`, a
printed value of the expected type. A quantity prints as its number,
then a space and its unit's symbol (`2400.5 m`), the symbols `°`, `′`
and `″` directly after the number (`84.5°`), a point with its scale's
symbol (`21.5 °C`), a compound unit as it was declared (`35.5 N·m`,
`9.8 m/s²`) and a plain number alone (R-17-FORMAT-6): so the sample is
`f"{value}"` of a value of the type, whose symbol is the compiler's own,
and the reading accepts what printing gives. The symbol is compared
character for character, the space included.

A symbol of another unit is `UnitMismatch` even where the units are
commensurable (`2400.5 ft` for a type in metres, `2.4005 km`): the text
states which unit its producer used, a conversion would be a choice the
program did not write (R-02-UNIT-6, R-02-UNIT-9), and a program that
accepts several units reads each into the type of that unit and converts
with `to`. A text without the symbol is `UnitMissing`; a sample of the
unit one has no symbol, so `7.25 m` for it is `Malformed`. The sample
is the program's only statement of the expected type: it is read, never
checked, so a sample of one type with a unit operand of another is the
program's mistake, which R-02-UNIT-8 catches at the binding.

`parse_decimal_quantity(text, like, grid)` and
`parse_real_quantity(text, like, width)` are `read_quantity` followed by
`decimal` and `real`; `parse_decimal(text, grid)` and
`parse_real(text, width)` are `read` followed by them.

```brava
altitude: Altitude = 0.0 * Metre                  # a sample: the type's own symbol
read_quantity("2400.5 m", f"{altitude}")          # Ok
read_quantity("2400.5 ft", f"{altitude}")         # Err: UnitMismatch at 7
read_quantity("2400.5m", f"{altitude}")           # Err: UnitMismatch at 7 (the space is part of the symbol)
read_quantity("84.5°", f"{bearing}")              # Ok: no space before °
```

<!-- R-17-NUMBER-7, normal -->
**Reading takes back what printing gives.** For a value of a `delta`
type, `f"{value}"` is accepted by `parse_decimal_quantity` at the
type's own places and gives the value; for a `digits` type, the shortest
form printing writes (R-17-FORMAT-2: `0.1`, `1.5e-7`) is accepted by
`parse_real_quantity` and gives the value that was printed.

<!-- R-17-NUMBER-8, normal -->
**The boundary.** A quantity enters the program where the program names
its unit (R-02-UNIT-5, design §7.17). After a reading, the program
multiplies the plain number by the unit operand, which the checker holds
to the type's unit (R-02-UNIT-8), checks the range, and for a `delta`
type places the value on the type's grid with `round`, which for a
number read with `grid` equal to the type's places changes nothing. A
`digits` value is narrowed with `T'try`, which is `NONE` outside the
range:

```brava
sample: Altitude = 0.0 * Metre
parsed: Result(Decimal, NumberError) = parse_decimal_quantity(text, f"{sample}", 1)
case parsed is
    when Ok
        exact: Decimal = parsed.value
        if exact >= -500.0 and exact <= 20_000.0
            fine: Fine = exact * Metre          # type Fine is delta 1.0e-18 ... unit Metre
            altitude: Altitude = round(fine, to = Altitude, mode = HalfEven)
        end if
    when Err
        ...
end case
```

<!-- R-17-NUMBER-9, normal -->
**A quantity of the type the caller names.** For a `digits` type `U`
(contract `Approximate`), `parse(text, to = U)` is
`Result(U, NumberError)`: the number and the symbol of `U`'s unit read as
`parse_real_quantity` reads them (R-17-NUMBER-6), the value placed in `U`
by its unit operand (`U'unit`, R-02-UNIT-12) and checked against `U'first`
and `U'last`. The reading is rounded once, in the width of `U` (`Binary32` for
`digits 1..6`, `Binary64` for `digits 7..15`, R-17-NUMBER-4), never at 64 bits
and then narrowed. A value outside `U` is `OutOfRange` (it never panics); the
other faults are those of R-17-NUMBER-5. The program writes the type once:
no sample, no unit operand, no narrowing of its own. The symbol the reading
expects is `U'symbol`, the text a formatted quantity of `U` ends with
(R-17-FORMAT-6: a space and the unit's symbol, the symbol alone for `°`, `′`
and `″`, nothing for a plain number); `U'symbol` is defined on a type
parameter in the body of its function and is bound at each instance.

```brava
type Speed  is digits 15 0.0..400.0 unit Metre / Second
type Ratio  is digits 15 0.0..1.0                 # no unit: the text is the number alone

parse("35.5 m/s", to = Speed)       # Ok: 35.5 m/s
parse("500 m/s", to = Speed)        # Err: OutOfRange
parse("35.5 ft/s", to = Speed)      # Err: UnitMismatch (R-17-NUMBER-6)
parse("0.25", to = Ratio)           # Ok
```
