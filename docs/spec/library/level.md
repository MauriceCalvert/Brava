## 17.54 Level

*Non-normative status note.* `Level` is implemented:
`standard_source/Level/level.brava`, written by hand (it has functions, so
the units generator does not make it). The fixtures are `R-17-LEVEL-*`.
The run fixtures prove with the layer on. A program that proves its calls
meets two limits of the layer: the quantity of a level function must be
bounded away from zero in its type (`1.0e-6..1.0e9 unit Watt`, not
`0.0..1.0e9`), and the type `to` of an inverse must hold every quantity the
level range can stand for (R-17-LEVEL-4), since the layer cannot relate the
level to the result's range; a narrower type makes the call unproven.

<!-- R-17-LEVEL-1, structural -->
`Level` is the package of levels in decibels. It is pure and in Core, uses
`Si` (for `Decibel`, `Watt`, `Volt` and `Pascal`), and declares scales,
types and functions. A level is the logarithm of a ratio to a reference:
a point on a scale (R-02-SCALE-2), whose differences are gains, amounts in
`Decibel`. Levels of one reference subtract to a gain, a level plus a gain
is a level, and two levels do not add (two 90 dB sources make 93 dB,
never 180).

<!-- R-17-LEVEL-2, normal -->
**Scales.** Each scale has the unit `Decibel`; the reference is the
quantity at the level 0.

| Scale | Symbol | Reference | Relation |
|---|---|---|---|
| `DecibelWatt` | dBW | 1 W | root |
| `DecibelMilliwatt` | dBm | 1 mW | `from DecibelWatt - 30 * Decibel` |
| `DecibelVolt` | dBV | 1 V | root |
| `DecibelMillivolt` | dBmV | 1 mV | `from DecibelVolt - 60 * Decibel` |
| `DecibelMicrovolt` | dBµV | 1 µV | `from DecibelVolt - 120 * Decibel` |
| `DecibelUnloaded` | dBu | √0.6 V (0.7746 V) | root |
| `DecibelSoundPressure` | dB SPL | 20 µPa | root |

Scales related by an exact offset convert with `to` (R-02-SCALE-4): 0 dBW
is 30 dBm. A reference with no exact ratio to another is a root of its own,
and a conversion between two roots is `E_SCALE_MISMATCH`; dBV and dBu are
two, because √0.6 is irrational, and no level in dBV and none in dBm meet,
since a voltage and a power are related only through an impedance. The sum
of two levels is `E_POINT_ARITHMETIC` (R-02-SCALE-3). The neper is left
out: its relation to the decibel involves ln 10.

<!-- R-17-LEVEL-3, normal -->
**Types.** `Gain` is an amount in `Decibel`; `Dbw`, `Dbm`, `Dbv`, `Dbmv`,
`Dbuv`, `Dbu` and `DbSpl` are points on the scale of the same name, each
`digits 15` over -22 000.0..22 000.0 (it holds the level of any
quantity within 10⁻³⁰⁰ and 10³⁰⁰ of the reference, and a gain of two). `Ratio` is
`digits 15` over 0.0 to the largest binary64. A program that knows its levels declares narrower
types of its own over the same scales.

<!-- R-17-LEVEL-4, normal -->
**Level from a quantity, and back.** One pair of functions per scale:

| Level | Quantity | Factor | Functions |
|---|---|---|---|
| `Dbw`, `Dbm` | power, `unit Watt` | 10 | `level_dbw`, `level_dbm`; `power_of_dbw`, `power_of_dbm` |
| `Dbv`, `Dbmv`, `Dbuv`, `Dbu` | voltage, `unit Volt` | 20 | `level_dbv`, `level_dbmv`, `level_dbuv`, `level_dbu`; `voltage_of_dbv`, `voltage_of_dbmv`, `voltage_of_dbuv`, `voltage_of_dbu` |
| `DbSpl` | sound pressure, `unit Pascal` | 20 | `level_spl`; `pressure_of_spl` |

`level_X(quantity: Q: Approximate unit U) return L` is the level of the
quantity: `factor * log10(quantity / reference)`. The quantity is in the
unit named, through a type parameter with that unit clause
(R-11-TYPEPARAM-5): any type in watts, volts or pascals is accepted, and
a quantity in another dimension is `E_DIMENSION_MISMATCH`. It requires
the ratio of the quantity to the unit to lie between 10⁻³⁰⁰ and 10³⁰⁰.
`X_of_Y(level: L, to: type Q: Approximate unit U) return Q` is the
inverse, the quantity the level stands for, in the type the caller names;
it requires the level's reading in -2000.0..2000.0 (a quantity of 10²⁰⁰
at most). The factor is 10 where the quantity is a power and 20 where it
is a root-power quantity (a voltage, a current, a sound pressure, whose
square is a power); the function's name states which. A level passed
where another scale is expected is `E_SCALE_MISMATCH`, and a gain, an
amount, `E_POINT_MISMATCH`.

**Accuracy.** An inverse computes `exp` of the level times a binary64
constant, scales it, and rounds the result once to `Q` with
`round(x, to = Q, mode = HalfEven)` (R-02-CONV-8). For a `digits 15` type
that is the binary64 value of the computation, within a few units in the
last place of the exact quantity; for a `digits 1..6` type it is that
binary64 value rounded once to binary32, which is not always the binary32
nearest the exact quantity. R-02-FLOAT-REPRO-2 binds each elementary
function of §17.4 alone, not a composition of them, and `Level` promises
no more than this.

<!-- R-17-LEVEL-5, normal -->
**Gains.** `power_gain(output, input)` is `10 * log10(output / input)` and
`amplitude_gain(output, input)` is `20 * log10(output / input)`, both in
`Gain`, for two quantities of one type parameter `Q` (both positive and
within 10³⁰⁰ of each other). Doubling the power is 3.010 dB and doubling
the voltage 6.021 dB. `power_ratio(gain)` and `amplitude_ratio(gain)` are
their inverses, in `Ratio`, for a gain in -2000.0..2000.0 dB. A gain is an
amount: where a level is expected it is `E_POINT_MISMATCH`, and it moves a
level by `+` and `-` (R-02-SCALE-3).

```brava
use Si
use Level

type Watts is digits 15 1.0e-6..1.0e3 unit Watt

tx:       Watts = 2.0 * Watt
sent:     Dbm   = level_dbm(tx)                      # 33.010 dBm
loss:     Gain  = 3.0 * Decibel
received: Dbm   = sent - loss                        # 30.010 dBm: a level less a gain
carrier:  Dbw   = received to DecibelWatt            # 0.010 dBW, exactly 30 dB lower
both:     Dbm   = sent + received                    # compile error: E_POINT_ARITHMETIC (two levels do not add)
```
