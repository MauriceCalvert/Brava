## 17.52 Customary

*Non-normative status note.* `Customary` is implemented:
`standard_source/Customary/customary.brava`, generated with `Si` by
the units generator script. The fixtures are `R-17-CUSTOMARY-*`.

<!-- R-17-CUSTOMARY-1, structural -->
`Customary` is the catalogue of the imperial and United States customary
units. It is pure and in Core, uses `Si`, and declares units and one
scale only. Each unit is declared from its legal definition in terms of
the SI, so every unit of this package is derived from the SI's and
converts to it exactly (R-02-UNIT-9).

<!-- R-17-CUSTOMARY-2, normal -->
**Units.** The last column gives the factor the definitions determine,
for reference; the compiler derives it, and no program writes it.

| Unit | Symbol | Definition | Derived factor |
|---|---|---|---|
| `Inch` | in | `0.0254 * Metre` | |
| `Foot`, `Yard`, `Mile` | ft, yd, mi | `12 * Inch`, `3 * Foot`, `5280 * Foot` | 1609.344 m |
| `UsSurveyFoot` | ftUS | `1200 / 3937 * Metre` | for data older than 2023 |
| `Acre` | ac | `43_560 * Foot ** 2` | 4046.856 422 4 m² |
| `Pound` | lb | `0.453_592_37 * Kilogram` | |
| `Ounce`, `Grain`, `Stone` | oz, gr, st | `Pound / 16`, `Pound / 7000`, `14 * Pound` | 28.349 523 125 g; 64.798 91 mg |
| `ShortTon`, `LongTon` | tn, LT | `2000 * Pound`, `2240 * Pound` | 907.184 74 kg; 1016.046 908 8 kg |
| `PoundForce` | lbf | `Pound * STANDARD_GRAVITY` | 4.448 221 615 260 5 N |
| `KilogramForce` | kgf | `Kilogram * STANDARD_GRAVITY` | 9.806 65 N |
| `Poundal` | pdl | `Pound * Foot / Second ** 2` | 0.138 254 954 376 N |
| `Slug` | slug | `PoundForce * Second ** 2 / Foot` | 8 896 443 230 521 / 609 600 000 000 kg |
| `Psi` | psi | `PoundForce / Inch ** 2` | 8 896 443 230 521 / 1 290 320 000 Pa |
| `Torr` | Torr | `Atmosphere / 760` | 20 265 / 152 Pa |
| `Horsepower` | hp | `550 * Foot * PoundForce / Second` | 745.699 871 582 270 22 W |
| `MetricHorsepower` | PS | `75 * KilogramForce * Metre / Second` | 735.498 75 W |
| `CalorieTh`, `CalorieIt`, `Kilocalorie` | cal, cal_IT, kcal | `4.184 * Joule`, `4.186_8 * Joule`, `1000 * CalorieTh` | |
| `BtuIt` | Btu | `2326 * Joule / Kilogram * Pound` | 1055.055 852 62 J |
| `UsGallon`, `UsFluidOunce` | gal, fl oz | `231 * Inch ** 3`, `UsGallon / 128` | 3.785 411 784 L; 29.573 529 562 5 mL |
| `ImperialGallon`, `ImperialFluidOunce` | imp gal, imp fl oz | `4.546_09 * Litre`, `ImperialGallon / 160` | 28.413 062 5 mL |
| `Rankine` | °R | `5 / 9 * Kelvin` | |

<!-- R-17-CUSTOMARY-3, normal -->
**The Fahrenheit scale** is
`scale Fahrenheit as "°F" unit Rankine from Celsius - 32 * Rankine`
(R-02-SCALE-1): a point on it converts to and from `Si.Celsius` by `to`
(R-02-SCALE-4), and a difference of two Fahrenheit temperatures is in
`Rankine`.

<!-- R-17-CUSTOMARY-4, normal -->
**Names are unambiguous.** A name that ordinary speech uses for more
than one unit is declared only with its qualifier: the package has
`UsGallon` and `ImperialGallon`, `ShortTon` and `LongTon`, `CalorieTh`
and `CalorieIt`, `BtuIt`, `UsFluidOunce` and `ImperialFluidOunce`, and
no `Gallon`, `Ton`, `Calorie`, `Btu` or `FluidOunce`. `Pound` and
`Ounce` are avoirdupois. The gallon comes in two sizes, the ton in three
and the calorie in at least two, a state of affairs the catalogue
records without endorsing.

The factors of `Slug`, `Psi`, `Torr` and `Rankine` do not terminate in
decimal, so a conversion through one of them into an integer or `delta`
type states its rounding (R-02-UNIT-10).

```brava
use Si
use Customary

type Feet      is 0..60_000 unit Foot
type Metres    is delta 0.0001 0.0..20_000.0 unit Metre
type Kilograms is digits 15 0.0..100_000.0 unit Kilogram
type Pounds    is digits 15 0.0..250_000.0 unit Pound

cruise: Feet   = 37_000 * Foot
height: Metres = cruise to Metre                     # 11277.6000 m, exactly

needed: Kilograms = 22_300.0 * Kilogram
loaded: Pounds    = 22_300.0 * Pound
short:  Kilograms = needed - loaded                  # compile error: E_UNIT_MISMATCH
short:  Kilograms = needed - (loaded to Kilogram)    # some 12 185 kg short: the Gimli Glider, in one line
```
