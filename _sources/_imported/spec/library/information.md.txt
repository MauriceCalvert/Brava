## 17.53 Information

*Non-normative status note.* `Information` is implemented:
`standard_source/Information/information.brava`, generated with `Si` by
the units generator script. It does not `use Si`: its decimal
factors are written as numbers. The decimal prefixes are declared on the
bit and the octet as multiples only (`Kilobit`, `Megaoctet`, no
`Millibit`). The fixtures are `R-17-INFORMATION-*`.

<!-- R-17-INFORMATION-1, structural -->
`Information` is the catalogue of the units of information. It is pure
and in Core, and declares units and named numbers only.

<!-- R-17-INFORMATION-2, normal -->
**Units.** `Bit` ("bit") is a base unit and `Octet` ("B") is
`8 * Bit`. The unit of eight bits is named `Octet` because `Byte` is
Core's type of the values 0 to 255 (§2.6), and a type and a unit share
one namespace (R-02-UNIT-1). A bit rate, `Bit / Second`, is not
commensurable with a frequency, and bits against octets, a factor of
eight in one dimension, are `E_UNIT_MISMATCH` like any other scale
error (R-02-UNIT-6).

<!-- R-17-INFORMATION-3, normal -->
**Prefixes.** `Information` declares the decimal prefixed forms of both
units (`Kilobit` "kbit", `Megaoctet` "MB"), formed as in `Si`
(R-17-SI-4). It declares the binary prefixes of IEC 80000-13 as named
numbers, `KIBI` (2¹⁰), `MEBI`, `GIBI`, `TEBI`, `PEBI`, `EXBI`, `ZEBI`,
`YOBI`, `ROBI`, `QUEBI` (2¹⁰⁰), and the binary prefixed forms of both
units (`Kibioctet` "KiB", `Mebioctet` "MiB", `Kibibit` "Kibit").

```brava
use Si
use Information

type Octets        is digits 15 0.0..1.0e12 unit Octet
type Seconds       is digits 15 0.0..86_400.0 unit Second
type BitsPerSecond is digits 15 0.0..1.0e12 unit Bit / Second

size: Octets        = 4.0 * Mebioctet to Octet        # a static operand: exactly 4 194 304
rate: BitsPerSecond = size / window                   # compile error: E_UNIT_MISMATCH (octets per second: a
                                                      #   factor of eight, the oldest misunderstanding
                                                      #   between a customer and a network)
rate: BitsPerSecond = size / window to Bit / Second   # times eight, and the compiler does the sum
```
