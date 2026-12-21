## 17.55 Codata2022

*Non-normative status note.* `Codata2022` is implemented:
`standard_source/Codata2022/codata2022.brava`, generated from the NIST
listing of the 2022 CODATA adjustment
(<https://physics.nist.gov/cuu/Constants/Table/allascii.txt>); the generator's
`--check` compares every literal and every dimension with the listing. The
fixtures are `R-17-CODATA2022-*`. A package with no function is read from
its source by each program that uses it (as `Si`, §17.51).

<!-- R-17-CODATA2022-1, structural -->
`Codata2022` is the catalogue of the measured physical constants of the 2022
CODATA adjustment of the fundamental physical constants. It is pure and in
Core, `use`s `Si` for its units, and declares named quantities and named
numbers only (R-02-NAMEDNUM-6): no function and no type. Its names exist in a
program after `use Codata2022` (§12). The constants whose values the SI fixes
by definition are `Si`'s (R-17-SI-6, R-17-CODATA2022-6); a measured constant has
an uncertainty and an edition, and an edition is a package of its own: a later
adjustment is a package beside this one, so that a revision never changes the
result of a program that names this edition.

<!-- R-17-CODATA2022-2, normal -->
**Value and uncertainty.** A constant is a named quantity (R-02-NAMEDNUM-6)
holding the recommended value exactly as the adjustment publishes it, in the
unit of its dimension; a constant without a dimension is a named number. Its
**standard uncertainty**, the absolute one the adjustment publishes (the
number in parentheses of the printed value, expanded to the digits of the
value), is a second named quantity of the same unit, named by the constant's
name and the suffix `_UNCERTAINTY`. Value and uncertainty are in one unit, so
they bind to slots of one type, and the interval `value - uncertainty` ..
`value + uncertainty` is an interval of that unit; a constant bound to a slot
of another dimension is `E_DIMENSION_MISMATCH`. The standard uncertainty is
one standard deviation: a coverage factor is the program's.

<!-- R-17-CODATA2022-3, normal -->
**Names.** A name is `UPPER_SNAKE` (§1.1) spelling the adjustment's name of
the quantity (`ELECTRON_MASS` for "electron mass", `GRAVITATIONAL_CONSTANT` for
"Newtonian constant of gravitation"), with a full stop dropped and an
abbreviation spelled out (`VACUUM_MAGNETIC_PERMEABILITY` for "vacuum mag.
permeability"). No name is one of `Si`'s, so a program uses both packages
unqualified. The dalton is a measured mass and not a unit (a unit is exact,
R-02-UNIT-2); it is the constant `ATOMIC_MASS_CONSTANT`, and there is no
`Dalton`.

<!-- R-17-CODATA2022-4, normal -->
**Catalogue.** `Codata2022` declares these constants, each with its
`_UNCERTAINTY`. The values are those of the adjustment, digit for digit.

| Name | Quantity | Value | Standard uncertainty | Unit |
|---|---|---|---|---|
| `GRAVITATIONAL_CONSTANT` | Newtonian constant of gravitation | 6.674 30 × 10⁻¹¹ | 0.000 15 × 10⁻¹¹ | m³/(kg·s²) |
| `PLANCK_MASS` | Planck mass | 2.176 434 × 10⁻⁸ | 0.000 024 × 10⁻⁸ | kg |
| `PLANCK_LENGTH` | Planck length | 1.616 255 × 10⁻³⁵ | 0.000 018 × 10⁻³⁵ | m |
| `PLANCK_TIME` | Planck time | 5.391 247 × 10⁻⁴⁴ | 0.000 060 × 10⁻⁴⁴ | s |
| `PLANCK_TEMPERATURE` | Planck temperature | 1.416 784 × 10³² | 0.000 016 × 10³² | K |
| `ELECTRON_MASS` | electron mass | 9.109 383 713 9 × 10⁻³¹ | 0.000 000 002 8 × 10⁻³¹ | kg |
| `MUON_MASS` | muon mass | 1.883 531 627 × 10⁻²⁸ | 0.000 000 042 × 10⁻²⁸ | kg |
| `TAU_MASS` | tau mass | 3.167 54 × 10⁻²⁷ | 0.000 21 × 10⁻²⁷ | kg |
| `PROTON_MASS` | proton mass | 1.672 621 925 95 × 10⁻²⁷ | 0.000 000 000 52 × 10⁻²⁷ | kg |
| `NEUTRON_MASS` | neutron mass | 1.674 927 500 56 × 10⁻²⁷ | 0.000 000 000 85 × 10⁻²⁷ | kg |
| `DEUTERON_MASS` | deuteron mass | 3.343 583 776 8 × 10⁻²⁷ | 0.000 000 001 0 × 10⁻²⁷ | kg |
| `TRITON_MASS` | triton mass | 5.007 356 751 2 × 10⁻²⁷ | 0.000 000 001 6 × 10⁻²⁷ | kg |
| `HELION_MASS` | helion mass | 5.006 412 786 2 × 10⁻²⁷ | 0.000 000 001 6 × 10⁻²⁷ | kg |
| `ALPHA_PARTICLE_MASS` | alpha particle mass | 6.644 657 345 0 × 10⁻²⁷ | 0.000 000 002 1 × 10⁻²⁷ | kg |
| `ATOMIC_MASS_CONSTANT` | atomic mass constant | 1.660 539 068 92 × 10⁻²⁷ | 0.000 000 000 52 × 10⁻²⁷ | kg |
| `MOLAR_MASS_CONSTANT` | molar mass constant | 1.000 000 001 05 × 10⁻³ | 0.000 000 000 31 × 10⁻³ | kg/mol |
| `FINE_STRUCTURE_CONSTANT` | fine-structure constant | 7.297 352 564 3 × 10⁻³ | 0.000 000 001 1 × 10⁻³ | 1 |
| `INVERSE_FINE_STRUCTURE_CONSTANT` | inverse fine-structure constant | 137.035 999 177 | 0.000 000 021 | 1 |
| `PROTON_ELECTRON_MASS_RATIO` | proton-electron mass ratio | 1836.152 673 426 | 0.000 000 032 | 1 |
| `ELECTRON_G_FACTOR` | electron g factor | −2.002 319 304 360 92 | 0.000 000 000 000 36 | 1 |
| `WEAK_MIXING_ANGLE` | weak mixing angle | 0.223 05 | 0.000 23 | 1 |
| `RYDBERG_CONSTANT` | Rydberg constant | 10 973 731.568 157 | 0.000 012 | m⁻¹ |
| `BOHR_RADIUS` | Bohr radius | 5.291 772 105 44 × 10⁻¹¹ | 0.000 000 000 82 × 10⁻¹¹ | m |
| `CLASSICAL_ELECTRON_RADIUS` | classical electron radius | 2.817 940 320 5 × 10⁻¹⁵ | 0.000 000 001 3 × 10⁻¹⁵ | m |
| `COMPTON_WAVELENGTH` | Compton wavelength | 2.426 310 235 38 × 10⁻¹² | 0.000 000 000 76 × 10⁻¹² | m |
| `THOMSON_CROSS_SECTION` | Thomson cross section | 6.652 458 705 1 × 10⁻²⁹ | 0.000 000 006 2 × 10⁻²⁹ | m² |
| `HARTREE_ENERGY` | Hartree energy | 4.359 744 722 206 0 × 10⁻¹⁸ | 0.000 000 000 004 8 × 10⁻¹⁸ | J |
| `BOHR_MAGNETON` | Bohr magneton | 9.274 010 065 7 × 10⁻²⁴ | 0.000 000 002 9 × 10⁻²⁴ | J/T |
| `NUCLEAR_MAGNETON` | nuclear magneton | 5.050 783 739 3 × 10⁻²⁷ | 0.000 000 001 6 × 10⁻²⁷ | J/T |
| `VACUUM_ELECTRIC_PERMITTIVITY` | vacuum electric permittivity | 8.854 187 818 8 × 10⁻¹² | 0.000 000 001 4 × 10⁻¹² | F/m |
| `VACUUM_MAGNETIC_PERMEABILITY` | vacuum mag. permeability | 1.256 637 061 27 × 10⁻⁶ | 0.000 000 000 20 × 10⁻⁶ | N/A² |

The adjustment publishes more quantities (energy equivalents, masses in other
units, the Fermi coupling constant in GeV⁻², whose unit is a natural one, and
the Sackur–Tetrode constants). `Codata2022` declares the quantities above, the
ones a program computes with in the SI; a quantity published in another unit
is the conversion of one of them by the exact factors of `Si`.

<!-- R-17-CODATA2022-5, robust, E_NAMED_NUMBER_INEXACT -->
**Commitment.** Every published value is a finite decimal, so an exact
rational whatever its digits: a constant is committed where it is used under
the rules of every named number (R-02-NAMEDNUM-3, R-02-NAMEDNUM-4), exactly or
through a rounding the program names. A `digits` slot holds almost none of
them exactly (9.109 383 7139 × 10⁻³¹ is no binary fraction), so the program
writes `round(ELECTRON_MASS, to = Mass, mode = HalfEven)`; a `delta` slot fine
enough holds the value as published (`FINE_STRUCTURE_CONSTANT` in `delta
0.000 000 000 000 1`). An unrounded `digits` slot, or a `delta` slot too coarse,
is `E_NAMED_NUMBER_INEXACT`. The edition never rounds for the program: the
digits it publishes are the digits it declares.

<!-- R-17-CODATA2022-6, normal -->
**What is not declared.** A quantity the adjustment prints with an ellipsis or
marks "(exact)" is not measured: the SI fixes it, or it follows from the fixed
ones, and `Si` holds each of those that is rational (R-17-SI-6); the others
contain π (the reduced Planck constant, the Stefan–Boltzmann constant, the
radiation constants) and are computed in a `digits` type from the exact ones
(`PLANCK / (TAU * Radian)`). `Codata2022` declares none of them, and a name
that belongs to `Si` is `E_UNRESOLVED_IDENTIFIER` when only `Codata2022` is
used: one name has one home. The Planck units are declared, because the
adjustment publishes them with an uncertainty of their own, which is not any
single input's.

```brava
use Io
use Si
use Math
use Codata2022

type Kilograms is digits 15 0.0..1.0e-20 unit Kilogram

function main() require none ensure none is
    mass: Kilograms = round(ELECTRON_MASS, to = Kilograms, mode = HalfEven)
    spread: Kilograms = round(ELECTRON_MASS_UNCERTAINTY, to = Kilograms, mode = HalfEven)
    Io.print_line(f"{mass} +- {spread}")
end main
```
