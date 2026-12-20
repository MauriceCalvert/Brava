# rocket.brava: units of measure in a program with many quantities

A sounding rocket flown from the launch rail to impact: thrust and fuel burn,
drag on the airspeed in a wind that grows with height, moist air from the
standard atmosphere, gravity from the mass of whatever body it stands on, the
pull of Mars. The second half is a log book of readings that steer nothing and
are measured in units all the same (a flare dose in micrograys, the magnetic
field at the apex, the cloud cover in oktas).

It is the worked example for units of measure ([§2.14](../../docs/spec/02_types.md#214-units-of-measure))
and the test of the notation: every quantity type states its unit once (`type Metres is digits 15
... unit Metre`), the Customary data sheet is converted once on the way in
(`LAUNCH_WEIGHT to Kilogram`), points and differences are kept apart
(`air - ABSOLUTE_ZERO`), a root restores a unit (`sqrt(squares)`), functions of
plain numbers take a plain number (`exp(height)`), and the program declares its
own unit (`Okta`).

## Reading the code

- The two exact named numbers it uses, `STANDARD_GRAVITY` and
  `MOLAR_GAS_CONSTANT`, meet a float once each, through
  `round(..., to = T, mode = HalfEven)` (R-02-NAMEDNUM-4);
  the rest of the data sheet is named quantities converted by `to`.
- `Math.sqrt`, `exp`, `power` and `min` are bound through locals whose types
  carry the unit of the intermediate (`squares: SquareSpeed`), so no argument is
  range-checked against a type of another unit. This works around a current
  compiler limitation with unit-carrying arguments to `Math` functions.
- The prover does not yet prove the program; it checks, builds and runs.
- The manifest binds `ClockMocked`: the launch instant is 2025-06-15 12:00:00
  UTC, so the last line is deterministic.

## How the output was checked

The numbers were checked against an independent model of the same flight,
written in Python in exact arithmetic with a final rounding to binary64. All 16
lines agree; only the program prints `touchdown`, which is rebuilt from the
model's flight time of 197.4 s. The example checker in CI
compares the compiled program's stdout with the block below.

## Expected output

```
launch mass   499.0 kg
thrust        26.69 kN
burn time     24.3 s
top airspeed  1300 m/s
max q         302.7 kPa
apex          39.2 km
range         123.1 km
flight time   3.29 min
on the Moon   2906 km up, 1993 km downrange, 2.48 h aloft
site speed    174.8 m/s eastward
solar time    84.4 min ahead of Greenwich
Mars pulls    0.000000007077 m/s²
flare dose    2.47 µGy absorbed, 4.94 µSv equivalent
field at apex 52.23 µT
cloud cover   37.5 %
touchdown     2025-06-15T12:03:17.400000Z
```
