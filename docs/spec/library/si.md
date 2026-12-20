## 17.51 Si

*Non-normative status note.* `Si` is implemented:
`standard_source/Si/si.brava`, generated from two tables by
a generator script (whose `--check` evaluates every
definition exactly and compares the derived factors with the published
ones). The fixtures are `R-17-SI-*`. A package with no function is read
from its source by each program that uses it, not from its `.bravai`
interface; loading it costs about a tenth of a second.

<!-- R-17-SI-1, structural -->
`Si` is the catalogue of the International System of Units: its base
units, the units with special names, every prefixed form of both, the
other units accepted for use with the SI, and the constants the SI
fixes by definition. It is pure and in Core, and it declares units,
scales and named numbers only: it has no function and no type. Spelling
follows the English text of the SI Brochure (`Metre`, `Litre`,
`Tonne`). Every definition is exact (R-02-UNIT-2). The names of `Si`
exist in a program after `use Si` (§12); the rules of §2.14 apply to
every program, whether it uses `Si` or declares its own units.

<!-- R-17-SI-2, normal -->
**Base units.** The seven base units of the SI, and three units that
`Si` declares as base units so that the quantities they measure stay
apart in arithmetic (R-02-UNIT-6):

| Unit | Symbol | Note |
|---|---|---|
| `Second` | s | |
| `Metre` | m | |
| `Kilogram` | kg | the base unit carries a prefix; prefixed masses are formed on `Gram`, `Kilogram / 1000` |
| `Ampere` | A | |
| `Kelvin` | K | |
| `Mole` | mol | |
| `Candela` | cd | |
| `Radian` | rad | a base unit here: an angle is not a plain number, and a frequency is not an angular rate |
| `Sievert` | Sv | a base unit here: dose equivalent is not absorbed dose |
| `Decibel` | dB | gains |

The SI writes the radian as the number one and the sievert as the joule
per kilogram, and then asks that hertz never be confused with radians
per second, nor grays with sieverts; the second of these requests comes
with a health warning. `Si` grants both requests by declaration. A
weighting factor carries the unit `Sievert / Gray`, so grays become
sieverts only by passing through it; arc length is
`radius * angle / Radian`.

<!-- R-17-SI-3, normal -->
**Units with special names.** With the radian and the sievert these are
the twenty-two of the SI:

| Unit | Symbol | Definition |
|---|---|---|
| `Steradian` | sr | `Radian ** 2` |
| `Hertz` | Hz | `1 / Second` |
| `Newton` | N | `Kilogram * Metre / Second ** 2` |
| `Pascal` | Pa | `Newton / Metre ** 2` |
| `Joule` | J | `Newton * Metre` |
| `Watt` | W | `Joule / Second` |
| `Coulomb` | C | `Ampere * Second` |
| `Volt` | V | `Watt / Ampere` |
| `Farad` | F | `Coulomb / Volt` |
| `Ohm` | Ω | `Volt / Ampere` |
| `Siemens` | S | `Ampere / Volt` |
| `Weber` | Wb | `Volt * Second` |
| `Tesla` | T | `Weber / Metre ** 2` |
| `Henry` | H | `Weber / Ampere` |
| `Lumen` | lm | `Candela * Steradian` |
| `Lux` | lx | `Lumen / Metre ** 2` |
| `Becquerel` | Bq | `1 / Second` |
| `Gray` | Gy | `Joule / Kilogram` |
| `Katal` | kat | `Mole / Second` |

The degree Celsius is a scale and not a unit (R-02-SCALE-1):
`scale Celsius as "°C" unit Kelvin`. A difference of two Celsius
temperatures is in kelvins, which is what the SI says it equals.
`Hertz` and `Becquerel` are the same unit (R-02-UNIT-3); a frequency
and an activity are kept apart by their types (R-02-UNIT-8).

<!-- R-17-SI-4, normal -->
**Prefixes.** The twenty-four SI prefixes are named numbers, exact, and
usable in unit definitions and in arithmetic: `QUETTA` (10³⁰), `RONNA`,
`YOTTA`, `ZETTA`, `EXA`, `PETA`, `TERA`, `GIGA`, `MEGA`, `KILO`,
`HECTO`, `DECA`, `DECI`, `CENTI`, `MILLI`, `MICRO`, `NANO`, `PICO`,
`FEMTO`, `ATTO`, `ZEPTO`, `YOCTO`, `RONTO`, `QUECTO` (10⁻³⁰). `Si`
declares every prefixed form of every base unit and of every unit with
a special name, by name and with its symbol: `Kilometre` ("km"),
`Millisecond` ("ms"), `Microgray` ("µGy"), `Megahertz` ("MHz"), and for
mass `Gram` ("g") and its prefixed forms. A name is the prefix followed
by the unit's name, unaltered: `Kiloohm`, `Megaohm`.

<!-- R-17-SI-5, normal -->
**Other units accepted for use with the SI.**

| Unit | Symbol | Definition |
|---|---|---|
| `Minute`, `Hour`, `Day` | min, h, d | `60 * Second`, `60 * Minute`, `24 * Hour` |
| `Revolution` | rev | `2 * pi * Radian` |
| `Degree`, `Arcminute`, `Arcsecond` | °, ′, ″ | `Revolution / 360`, `Degree / 60`, `Arcminute / 60` |
| `Hectare` | ha | `10_000 * Metre ** 2` |
| `Litre`, and its prefixed forms | L | `Metre ** 3 / 1000` |
| `Tonne` | t | `1000 * Kilogram` |
| `Electronvolt` | eV | `ELEMENTARY_CHARGE * Volt` |
| `AstronomicalUnit` | au | `149_597_870_700 * Metre` |
| `NauticalMile`, `Knot` | M, kn | `1852 * Metre`, `NauticalMile / Hour` |
| `Bar` | bar | `100_000 * Pascal` |
| `Atmosphere` | atm | `101_325 * Pascal` |
| `Angstrom`, `Barn`, `Are`, `Gal` | Å, b, a, Gal | 10⁻¹⁰ m, 10⁻²⁸ m², 100 m², 0.01 m/s² |
| `Percent`, `Permille`, `PartPerMillion` | %, ‰, ppm | `1 / 100`, `1 / 1000`, `1 / 1_000_000` |

*Non-normative note.* `Time` (§17.14) names its civil field types
`DayOfMonth`, `HourOfDay`, `MinuteOfHour`, `SecondOfMinute` and
`MicrosecondOfSecond`, so that `Day`, `Hour`, `Minute`, `Second` and
`Microsecond` are the units in a program that uses both packages. How
a quantity of time crosses into a `Time.Duration` and back is shown in
§17.14.1.

<!-- R-17-SI-6, normal -->
**Constants.** `Si` declares as named quantities (R-02-NAMEDNUM-6) the
constants whose values are exact by definition. A constant whose value
is a whole number is an integer named number and the others are static
reals; each is committed where it is used under the rules of every
named number (R-02-NAMEDNUM-3, R-02-NAMEDNUM-4): exactly, or through a
conversion or a rounding that the program names.

| Name | Value | Unit |
|---|---|---|
| `CAESIUM_FREQUENCY` | 9 192 631 770 | Hz |
| `SPEED_OF_LIGHT` | 299 792 458 | m/s |
| `PLANCK` | 6.626 070 15 × 10⁻³⁴ | J·s |
| `ELEMENTARY_CHARGE` | 1.602 176 634 × 10⁻¹⁹ | C |
| `BOLTZMANN` | 1.380 649 × 10⁻²³ | J/K |
| `AVOGADRO` | 6.022 140 76 × 10²³ | 1/mol |
| `LUMINOUS_EFFICACY` | 683 | lm/W |
| `STANDARD_GRAVITY` | 9.806 65 | m/s² |
| `MOLAR_GAS_CONSTANT` | `AVOGADRO * BOLTZMANN` | J/(mol·K) |
| `FARADAY` | `AVOGADRO * ELEMENTARY_CHARGE` | C/mol |
| `ABSOLUTE_ZERO` | −273.15 | °C, a point (R-02-SCALE-2) |

A constant that contains π (the reduced Planck constant, the
Stefan–Boltzmann constant) is irrational and is computed in a `digits`
type from the exact ones. A measured constant (the gravitational
constant, a particle mass, the dalton) has an uncertainty and a CODATA
edition, and belongs to a package named for that edition; `Si` holds
exact values only.

```brava
use Si

type Seconds      is 0..86_400 unit Second
type Metres       is 0..10 ** 14 unit Metre
type Acceleration is digits 15 0.0..100.0 unit Metre / Second ** 2

# An integer constant in integer arithmetic: exact, and no factor in sight.
path: Metres = delay * SPEED_OF_LIGHT            # s · m/s is m; a day's worth of light fits the range

# 9.806 65 has no exact binary64 form, so the rounding is named, once
# (R-02-NAMEDNUM-4). Gravity is standard; its 53 bits are a local arrangement.
G0: Acceleration = round(STANDARD_GRAVITY, to = Acceleration, mode = HalfEven)
```
