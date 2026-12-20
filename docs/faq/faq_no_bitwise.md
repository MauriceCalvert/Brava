# FAQ 22 — Why are bitwise operations functions, not operators?

Brava has no `&`, `|`, `^`, `~`, `<<`, `>>` operators on integers. The
`&` symbol is concatenation. Bitwise AND, OR, XOR, complement and
shifts are named functions in the `Bits` package. If you come from C,
C++, Rust, Java, or Go, and you work with flags, masks, or binary
protocols, this will surprise you. This FAQ explains what Brava
provides and why.


## What happens in other languages

### C, C++, Rust

Bitwise operators (`&`, `|`, `^`, `~`, `<<`, `>>`) work on all integer
types. They are essential for systems programming: setting and clearing
hardware register bits, constructing network packet headers, encoding
flags into bitmasks, and implementing hash functions. These are
legitimate and important uses, and the operators have been part of the
language from the beginning.

### Java

Bitwise operators work on `int` and `long`. They are used for flags,
permissions, and performance-sensitive code. Java's `EnumSet` provides
a higher-level alternative for flag sets, but the raw operators remain
available.

### Go

Bitwise operators work on all integer types. Go uses them for file
permissions (`os.O_RDONLY | os.O_CREATE`), flag fields, and low-level
I/O. The community uses them freely.

### Python

Bitwise operators work on `int`. Python also allows operator
overloading, so `|` is used in non-bitwise contexts (e.g., `dict1 |
dict2` for dictionary merging in Python 3.9+, and `int | str` for
type unions in 3.10+). The operators are available but used less
frequently in typical Python code than in C.


## What Brava does

### Bit operations are functions in `Bits`

The `Bits` package provides `bit_and`, `bit_or`, `bit_xor`, `bit_not`,
`shift_left` and `shift_right` for `Byte` and for bounded integer range
types. The result has the type of the operands:

```brava
use Bits

type Register is 0..65_535
STATUS_READY: Register = 0x0001
STATUS_ERROR: Register = 0x0080

status: Register = read_status()
ready: Boolean = bit_and(status, STATUS_READY) <> 0
status = bit_or(status, STATUS_ERROR)          # set a bit
status = bit_and(status, bit_not(STATUS_ERROR))   # clear it again
high_byte: Byte = Byte(shift_right(status, 8))
```

They are ordinary functions, not operators — clunkier than `&` and `|`,
but explicit about what they do, and rare enough in application code
that the extra characters are not a burden. There are no compound
forms: write `flags = bit_or(flags, MASK)`.

### Shifts are exact

Integer arithmetic in Brava is exact, and shifts follow the same rule.
`shift_left(value, n)` is exactly `value * 2 ** n`, and that value must
lie in the operand's type: a set bit shifted out of the type is an
overflow, never silently dropped. Like every possible panic of that
kind, it is a proof obligation — the compiler rejects a shift it cannot
prove in range. To keep only the low bits, mask first:

```brava
low: Word64 = shift_left(bit_and(word, 0x000F_FFFF_FFFF_FFFF), 12)
```

The width that counts is the one the declared bounds give
(`Register'bits` is 16, `Byte'bits` is 8), never the storage the
compiler picks, so the same program gives the same bits on every
target.

### Wrapping machine words stay in gateways

The `Hardware` package has the fixed-width machine types (`Uint8` ..
`Uint64`, `Int8` .. `Int64`), with modular arithmetic, wrapping shifts,
rotations and bit counts. These exist for talking to devices and
foreign code, and they are available only inside a gateway, the part of
a program that is declared to touch the platform. Ordinary code never
meets wrap-around arithmetic.

### `&` is always concatenation

`&` has one meaning in Brava: it joins two lists, a string being a list
of code points. It also joins a string and a single code point on
either side, and always returns the list type:

```brava
"Hello" & " World"            # "Hello World"
"Name:" & Tab & value         # Tab is a code point
readings & more_readings      # two lists joined
```

It is not defined on numbers and never means bitwise AND.


## Why bit operations are not operators

### 1. Bits are not meaningful for most domain values

A `Temperature` of 72 has no meaningful "bit 3." Setting bit 3 of a
temperature is not a temperature operation — it is a corruption of
the value. Bitwise operators treat integers as bags of bits, which is
appropriate for registers and protocol fields but rarely for domain
values. Keeping bit operations behind a named function and a
`use Bits` makes the rare place where a value is treated as bits easy
to find.

### 2. Operators would hide overflow

In C, `x << 8` on a narrow type silently discards high bits, and the
result depends on the width the compiler chose. Brava's integers are
exact everywhere, and an operator that quietly dropped bits would be
the one exception. As functions with contracts, the shifts state their
requirements (`shift_amount < T'bits`, the result in range), and the
prover checks each call like any other.

### 3. `&` is already taken

Concatenation is common in every kind of program; bitwise AND is
common in a few. Brava gives the short symbol to the frequent
operation, and one meaning per symbol keeps expressions readable
without precedence tables for bit operators.

### 4. Most application code does not need bit operations

In application-level code — business logic, data processing, UI,
networking at the protocol-library level — bitwise operations are
rare. The typical programmer encounters them in a few specific
contexts: flag sets, binary formats, and hardware registers. Brava
gives each of these a better tool, below.


## What changes in practice

### Flag sets use enumerations and sets

Where C might use `#define READ 1`, `#define WRITE 2`, `#define EXEC
4` and combine them with `|`, Brava uses an enumeration and a `Set`:

```brava
type Permission is (Read, Write, Execute)
granted: Set(Permission) = Set(Read, Write)

if contains(granted, Execute)
    ...
end if
```

This is more verbose but type-safe — you cannot accidentally combine
a permission flag with an unrelated integer.

### Binary formats use layouts or `Bits`

A binary message format is best declared once as a layout, and the
`Layout` package decodes a `List(Byte)` into a domain value and
encodes it back, with decoding failures returned as values. For
ad-hoc work, `Bits` assembles the fields by hand:

```brava
use Bits

type Word16 is 0..65_535

function header_flags(data: List(Byte)) return Word16
    require count(data) >= 2
is
    return bit_or(shift_left(Word16(data[1]), 8), Word16(data[2]))
end header_flags
```

The named functions make it clear that this code is operating at the
bit level. The surrounding application code uses range types and
never encounters bitwise operations.


## Summary

| Context | C/Rust/Go | Java | Brava |
|---------|----------|------|-----|
| Domain integers | bitwise operators | bitwise operators | `Bits` functions on range types |
| Fixed-width integers | same types | same types | `Hardware` package, gateways only |
| Flag sets | bitmask with `\|` | `EnumSet` or bitmask | `Set(Enum)` |
| Binary protocols | bitwise on any int | bitwise on any int | layouts, or `bit_or`, `shift_left`, etc. |
| Shift overflow | bits dropped (or undefined) | bits dropped | proven not to happen |
| String concatenation | `+` or separate | `+` | `&` |

Brava treats "operate on the bits of this value" as a deliberate act:
a `use Bits`, a named function, and a shift that is checked like any
other arithmetic. Machine words that wrap live in gateways, where the
platform is. When you are thinking about temperatures, scores, or
counts, there is nothing bit-shaped in the way.
