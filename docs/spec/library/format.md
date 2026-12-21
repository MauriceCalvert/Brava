## 17.5 Format

The Formattable contract and format utilities.

**Future work:** locale-aware formatting. Dates (`15.06.2025` vs
`06/15/2025`), numbers (`1'234.56` vs `1,234.56`), and currency vary
by locale. This requires a Locale type, locale-sensitive overloads, and
access to the system locale — essentially an ICU integration. Outside
the scope of this specification, but needed for any user-facing
international application.

```brava
package Format is
public

    contract Formattable is
        function to_string(value: Formattable) return String
            require none
            ensure  none
    end Formattable

    # Convert any Formattable value to its default string representation.
    function to_string(value: T: Formattable) return String
        require none
        ensure  none
    # Note: `String(x)` is NOT a type conversion — `String(...)` is a
    # collection literal of code points (R-02-CONV-6). Use `to_string(x)`
    # or an f-string (`f"{x}"`) to produce a textual representation.

    # Format a real (delta or digits) value with exactly `places`
    # decimal places, rounded with the named mode (no default).
    function fixed(value: T: Numeric, places: DecimalPlaces,
                   mode: Math.Rounding) return String
        require none
        ensure  none

    type DecimalPlaces is 0..18

end Format
```

<!-- R-17-FORMAT-1, normal -->
The `fixed` function provides explicit control over decimal formatting:
fewer digits are a rounding, so `fixed(rate, 5, HalfEven)` names its
mode (`Math.Rounding`, §17.4; R-02-CONV-8). For padding and alignment,
use the `List` operations `pad_left` and `pad_right` (§3.7, §17.1.1).

Default formatting — `to_string`, and every f-string interpolation —
is **exact or shortest-round-trip, identical on every platform, and
never rounds implicitly**. It never calls a platform `printf`.

<!-- R-17-FORMAT-2, normal -->
**Floats (`digits`)** print as the shortest decimal string that reads
back to the same value (the Steele–White problem, computed with Ryū).
With `d` the shortest digit string and `n` the decimal exponent such
that the value is `0.d × 10^n`, the value prints in plain notation when
`-6 < n <= 21` (`0.1`, `1500.0`, `0.000001`) and otherwise in scientific
notation `d.ddd` + `e` + signed exponent (`1.0e+22`, `1.5e-7`). A real
value always shows a decimal point: when the digits leave no
fractional part, `.0` is written (`3.0`, never `3`; the mantissa
`1.0e+22`), so a printed real never reads as an integer. `-0` never
appears (R-02-FLOAT-ZERO-2).

<!-- R-17-FORMAT-3, normal -->
**Decimals (`delta`)** print exactly, with exactly the type's own
number of decimal places, and at least one: a `delta 0.01` type such
as `Currency` always shows two places (`5.00`), a `delta 1.0` type one
(`5.0`, the decimal point rule of R-17-FORMAT-2).

<!-- R-17-FORMAT-4, normal -->
**Integers, enumerations and Booleans** print exactly: integers in
decimal with a leading `-` when negative, enumerations as the literal's
name (`Monday`), Booleans as `TRUE` / `FALSE`.

<!-- R-17-FORMAT-5, normal -->
**Groups** that derive `Formattable` (R-04-CONTRACT-8) print
`Name(field = value, …)`, the fields in declaration order, each value
in its own default form (`Point(east = 1.5, north = 2.0)`).

A `List`, `Set` or `Map` field prints as the constructor does, its entries in their own default form: `List(1, 2)`, `Set(7)`, `Map(3 = 4)`; an empty one prints `List()`, `Set()`, `Map()`.

```brava
coordinate: Coordinate = 0.1
f"{coordinate}"                # "0.1" (double or single precision alike)
whole: Coordinate = 3.0
f"{whole}"                     # "3.0", never "3"
price: Currency = 5.00
f"{price}"                     # "5.00"
f"{fixed(coordinate, 3, HalfEven)}"    # "0.100"
```

<!-- R-17-FORMAT-6, normal -->
**Quantities and points (§2.14)** print as the number, in the default
form of its type (R-17-FORMAT-2 to R-17-FORMAT-4), then a space, then
the symbol of the unit; a point prints its reading, a space, and the
symbol of its scale. The symbols `°`, `′` and `″` follow the number
with no space. `fixed` formats the number as R-17-FORMAT-1 states and
adds the symbol in the same way. A plain number prints as the number
alone.

The symbol printed is that of the value's unit as the program wrote
it: the unit expression of the type's `unit` clause for a value of a
named type, the unit expression after `to` for a conversion, and for
any other intermediate the units of its operands combined. It is
formed from the symbols of the units named: each name appears once,
with its exponents added; the names with a positive exponent are joined
by `·` in order of first appearance, or are `1` where there is none;
the names with a negative exponent follow a single `/`, in parentheses
when there are several; an integer exponent other than one is written
in superscript digits and a fractional one as `^(p/q)`. The symbol is a
string the compiler supplies at the call (R-02-UNIT-11).

A point of a modular scale (R-02-MOD-1) prints its residue, which is the
reading it holds: in `[0, P)`, or in `(-P/2, P/2]` on a `centred` scale,
whatever sum or `n * S` produced it (R-02-MOD-3). A cyclic enumeration
(R-02-CYCLIC-1) prints its member's name (R-17-FORMAT-4), and the amount
`ahead` or `nearest` returns prints in the unit of the scale. `fixed`
rounds the residue as R-17-FORMAT-1 states, and a rounding that reaches the
period prints the period (`359.96` at one place is `360.0°`): the text is
a rounded reading and not a value of the type, and it is never reduced.

To print the bare number, divide by the unit (R-02-UNIT-5); to print in
another unit, convert (R-02-UNIT-9).

```brava
f"{runway}"                           # "2400.0 m"      a delta 0.1 type in metres
f"{fixed(pace, 1, HalfEven)}"         # "12.5 m/s"
f"{pace to Kilometre / Hour}"         # "45.0 km/h"
f"{cruise / Knot}"                    # "450.0"         cruise is in knots; the bare number
f"{torque}"                           # "35.0 N·m/rad"  a type prints the way it was declared
f"{force * arm}"                      # "35.0 N·m"      an intermediate prints what it was made of
f"{noon}"                             # "21.5 °C"       a point, with its scale's symbol
f"{heading}"                          # "270.0°"        no space before a degree sign
f"{350.0 * Compass + 30.0 * Degree}"  # "20.0°"         a point of a circle prints its residue
f"{west}"                             # "-90 °E"        a centred scale: the signed residue
f"{fixed(bearing, 1, HalfEven)}"      # "360.0°"        bearing is 359.96: a rounded reading, not reduced
```

*Non-normative status note.* Implemented for `to_string`, `fixed` and
f-string interpolation, a compile-time constant's text included; a point
prints its scale's symbol, though a point other than zero is written
only once scales are implemented (§2.14). A quantity whose unit comes
from a generic function's type parameter prints no symbol yet.
