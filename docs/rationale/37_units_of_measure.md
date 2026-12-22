# 37. Units of measure

Why a Brava number can say what it counts, why the unit is a clause of
the type declaration, and why the conversion factor is the compiler's
business and nobody else's. The rules are §2.14, with R-11-TYPEPARAM-5,
R-17-MATH-16, R-17-FORMAT-6 and the catalogue pages §17.51 to §17.53.
This chapter is the reasoning in short; the full design study, with its
sources, is the units design study, and its executable
model of every rule is the units model script. The checker,
the lowerer and the Core packages `Si`, `Level`, `Number` and
`Codata2022` implement the facility; the open pieces are the findings
#2361, #2420, #2492, #2720 and #2730.

## The problem

Brava's numeric types are nominal, and that stops half of the error. A
`Width` is not passed where a `Height` is expected. But arithmetic
produces an intermediate, which has a range and no type name
(R-02-ARITH-5), and an intermediate binds to any slot whose range holds
it. So a length in metres plus a length in feet is accepted wherever the
sum fits, and `Metres(feet)` is a conversion of representation that
relabels the number and leaves it as it was. The type system knows the
names of the boxes and nothing about what is in them.

What that costs is on record, and none of it was caused by anyone not
knowing what a newton is:

| Evidence | What happened |
|---|---|
| Mars Climate Orbiter, 1999 | Thruster impulse written in lbf·s to an interface specified in N·s: a factor of 4.45, and one spacecraft |
| Air Canada 143, 1983 | Fuel volume multiplied by 1.77, a density in pounds per litre quoted without its unit and read as kilograms |
| Laufenburg bridge, 2003 | Two national height datums 27 cm apart, the correction applied with the wrong sign: 54 cm of disagreement in place of none |
| Patriot, Dhahran, 1991 | Time in integer tenths of a second converted in a 24-bit register; the lost precision grew to 0.34 s |
| Osprey, 2006 | Real C code with a mile written as 1682 m, the mile being apparently negotiable |
| Ore et al., 2017, 5.9 M lines of robot code | 357 inconsistencies, three quarters of them one variable holding two units; a unit library in use in 0.5 % of repositories |
| SA4U, 2022; Xiang et al., 2017 | Wrong datum or frame of reference in the majority of the faults found |

Five requirements follow, and they shaped everything below.

1. **The scale is in the type, and the dimension is not enough.** Every
   physical incident above is the right dimension in the wrong unit. A
   checker for which a kilometre is a number times a metre sees none of
   them.
2. **A conversion factor is derived, never typed.** The Osprey mile and
   the Laufenburg sign were both entered by hand.
3. **An origin has an identity.** A datum and a temperature scale are
   places, and two of them differ.
4. **A bare number takes no unit from its surroundings.** The unit is
   lost at interfaces; each number states its unit where it enters.
5. **The notation is worth using.** Half a percent adoption is what
   awkwardness costs. A unit system nobody uses catches no errors,
   however sound its metatheory.

## What others did

| Work | What it does | What Brava keeps | What Brava does differently |
|---|---|---|---|
| Kennedy's dimension types; F# units of measure | Units form an abelian group; checking compares normal forms; units are erased; non-zero literals have no unit and zero fits all | All of that | F# joins feet to metres with a constant the programmer writes; here the factor is derived |
| GNAT dimension aspects | Rational exponents as aspects on an ordinary numeric type; a kilometre is the value 1000 | The annotation on an ordinary type | Checking the dimension only: metres and feet are one type there |
| mp-units | Kinds of quantity, points with origins, exact symbolic magnitudes with π | Exact magnitudes; points with named origins | Implicit conversion, and the kind hierarchy its authors report as the hardest part to use |
| Au | Refuses a conversion into an integer type when the factor is not an integer | The refusal | A heuristic overflow threshold; the prover proves the converted range |
| Boost.Units | Plane angle is a base dimension | The radian as a base unit | The template encoding |
| Rust `uom` | Storage normalised to the base unit | The split between a point and a difference | Normalised storage: an integer here holds centimetres exactly |
| Fortress | An `in` operator converts; scales for temperature | The conversion operator; scales | Run-time measurements |
| Swift `Measurement`, Frink, Unitful.jl | Units as run-time values | — | Run-time tagging and implicit promotion |

## What Brava chose

A unit is declared, exactly, in terms of other units. A numeric type
states its unit in one clause. Everything else is checking.

```brava
unit Metre as "m"
unit Foot  as "ft" is 0.3048 * Metre

type Metres is digits 15 0.0..20_000.0 unit Metre
type Feet   is digits 15 0.0..60_000.0 unit Foot

cruise: Feet   = 37_000.0 * Foot          # a number takes a unit by naming it
height: Metres = cruise to Metre          # the only construct that changes a unit
wrong:  Metres = height + cruise          # compile error: E_UNIT_MISMATCH
```

Six rules carry the design: `unit` declares a unit; a `unit` clause
measures a type; a number becomes a quantity by `n * Unit` and a number
again by `q / Unit`; `+`, `-` and comparison need one unit while `*`
and `/` multiply and divide them; `x to U` converts by a ratio the
compiler derives; and a `scale` gives a position its unit and its zero.

## Why this, and why not that

**Why a clause on the type, and not quantity classes.** The obvious
library design gives each quantity a class and each legal product an
operator function. The set of products is quadratic and never closed
(29 named SI units give up to 841 ordered pairs per operator, and
physics is under no obligation to stop there), and a class is a counted
heap object, so a length would cost an allocation. A generic
`Quantity(D)` fares no better: a type parameter is a type, there is no
arithmetic on it, and `Quantity(L) * Quantity(T)` has no way to name its
result. Unit equality is an equational theory (commutative, associative,
with inverses), which is exactly what a nominal type system cannot
state and what a checker implements once. The representation stays the
plain numeric type.

**Why the unit, and not the kind.** Addition and comparison need the
same unit, and a `Torque` is still not an `Energy` wherever one is
passed, returned or stored, because type names govern direct flow.
Brava's declaration of kind is the type name. Where two kinds must stay apart inside arithmetic as well,
they get different units, and a base unit is one line; the catalogue
does this for the three cases with a record of harm, the radian, the
sievert and the bit. The SI defines the hertz and the becquerel as the
same unit and asks everyone to behave as though they were not; `Si`
takes it at its word on the first point.

**Why a literal takes no unit from its slot.** `timeout: Timeout = 30`
does not say seconds or milliseconds, and the answer is traditionally
discovered in production. `30 * Second` says it, at the one place where
the number is written, and the same rule holds in a declaration, an
assignment, an argument and a comparison. Zero is the exception because
zero is the same amount in every unit, which is also what lets a generic
sum begin.

**Why the magnitudes are exact.** A unit's magnitude is a product of
rational powers of primes and of π, so every unit in the catalogue is
represented exactly and π cancels where it should. Exactness is what
lets integer and decimal types carry quantities at all: whether whole
feet land on a grid of tenths of a millimetre is decided at compile
time, and where they do not, the program names its rounding
(R-02-UNIT-10). The Patriot's conversion, which lost precision without
saying so, cannot be written: a conversion is exact, or it has a
rounding mode on the page.

**Why `to` is an operator.** Conversion is the most frequent unit
operation, and `speed to Kilometre / Hour` reads as the sentence it is.
It is the only construct that changes a unit, so each construct does one
thing: `to` the unit, `T(x)` the representation, `round` the precision.

**Why Celsius is a scale and not a unit.** Positions subtract and do
not add: two afternoons do not make a temperature. A scale has a unit
for its steps and a zero of its own, a difference of two points is an
amount, and an offset never appears in a conversion between units. The
error one library shipped, 28 °C taken as 28 K, a warm room recorded as
colder than Pluto, has no spelling here. Datums are scales in the same
way, which is where the field evidence is strongest.

**Why the radian is a base unit.** The SI calls the radian the number
one and then asks that hertz and radians per second never be confused.
As a base unit the radian keeps degrees from being passed as radians,
frequency from angular rate, and torque from energy. The price is a
`/ Radian` in formulas that mix an angle with a length, and it is paid
in sight of the reader.

**Why a value is stored in its own unit.** An integer type in
millimetres holds whole millimetres. Nothing is normalised to metres,
so no value is disturbed on the way into storage and a quantity is
represented exactly as the same type without the clause (R-02-UNIT-11).
A unit costs nothing at run time because by then there is no unit.

## What stays awkward

Recorded, since a rationale that admits nothing is advertising.

- Formulas that mix an angle with a length carry `/ Radian`, and the
  inverse trigonometric functions return a plain number of radians.
- A difference of Celsius temperatures prints in kelvins, which is what
  it is.
- A product launders a kind: `frequency * 1.0` binds to an `Activity`.
- A rounded conversion says "to" twice with two meanings,
  `round(x to Foot, to = Feet, mode = HalfEven)`. English got there
  first.
- An exact constant meets a `digits` type through a named rounding,
  once (R-02-NAMEDNUM-4): 9.806 65 has no exact binary form, and
  gravity gets no exemption.
- `use Si` brings several hundred names into scope; a program that minds
  writes `Si.Metre`.
