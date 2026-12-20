# bit_buffer.brava — Bit-Granularity Binary Data Access

## What this example is

A package for reading and writing values at arbitrary bit widths and offsets within a byte buffer. Every function is pure — give it the bytes and the coordinates, get back a value.

The package lives in `BitBuffer/bit_buffer.brava` (a package is a directory, §12.6); the program `bit_buffer.brava` builds a packed message, reads it back, and exercises the packed-text and raw-byte functions. Every function is implemented in pure Brava with the `Bits` package (`bit_and`, `bit_or`, `bit_not`, `shift_left`, `shift_right`) over ordinary named ranges — no Hardware types, no gateway.


## Why this example exists

Many real-world binary formats pack fields at arbitrary bit widths with no respect for byte boundaries:

| Protocol | Example fields |
|----------|---------------|
| GPS (UBX, RTCM) | 3-bit message type, 12-bit station ID |
| AIS (ITU-R M.1371) | 6-bit characters, 25-bit signed latitude |
| ARINC 429 | 8-bit label, 2-bit SDI, 19-bit data |
| CAN bus | Arbitrary bit layouts per signal |
| ASTERIX (radar) | Variable-length bit fields |
| Protocol buffers | Varint encoding |

These formats are documented as bit offsets and widths. This package mirrors that documentation directly: each read/write takes a byte buffer, a bit offset, and a bit width. No mutable cursor, no streaming state.


## API

### Reading

| Function | Returns | Purpose |
|----------|---------|---------|
| `read_unsigned` | `UnsignedField` | Extract unsigned integer of N bits at offset |
| `read_signed` | `SignedField` | Extract signed (two's complement) integer |
| `read_flag` | `Boolean` | Read a single bit |
| `read_char` | `CodePoint` | Read a character (6-bit AIS, 7-bit ASCII, 8-bit Latin-1) |
| `read_string` | `String` | Read N characters of M bits each |
| `read_bytes` | `List(Byte)` | Extract raw bytes (width must be multiple of 8) |

### Writing

| Function | Returns | Purpose |
|----------|---------|---------|
| `write_unsigned` | `List(Byte)` | Write unsigned integer of N bits at offset |
| `write_signed` | `List(Byte)` | Write signed integer (two's complement) |
| `write_flag` | `List(Byte)` | Write a single bit |
| `write_char` | `List(Byte)` | Write a character at N bits |
| `write_string` | `List(Byte)` | Write characters at M bits each |
| `write_bytes` | `List(Byte)` | Write raw bytes at byte-aligned offset |

### Utilities

| Function | Returns | Purpose |
|----------|---------|---------|
| `bit_length` | `BitOffset` | Total bits in a byte list |
| `make_buffer` | `List(Byte)` | Create zero-filled buffer for N bits |


## brava features demonstrated

### Named ranges for every quantity

`UnsignedField` (`0..2**64 - 1`), `SignedField` (`-2**63..2**63 - 1`), `BitOffset` (`0..MAX_LENGTH * 8`), `FieldWidth` (`1..64`) and `CharWidth` (`6..21`) are ordinary named ranges. A zero-width or 65-bit field is not a `FieldWidth` value, so it cannot be asked for.

### Pure functions returning new values

All write functions return a new `List(Byte)`. The compiler optimises to in-place mutation when the previous value is dead — the same guarantee used for mutable pixel buffers and string builders.

### Dead-value optimisation pattern

```
msg: List(Byte) = make_buffer(96)
msg = write_unsigned(msg, 0, 3, UnsignedField(msg_type))
msg = write_unsigned(msg, 3, 6, UnsignedField(sat_id))
msg = write_signed(msg, 11, 25, SignedField(latitude))
```

The compiler sees that `msg` is reassigned each time and the old value is never used, so it mutates in place. No copies.

### Preconditions for programmer error

Out-of-range access is a programming error, not a recoverable condition. Each function states it as a `require` clause (`offset + width <= count(data) * 8`), proven at every call site; field widths outside `1..64` are excluded by the `FieldWidth` type itself. A character that does not fit its width, or a decoded value that is not a Unicode scalar, panics.


## Bit numbering convention

Bit 0 is the most significant bit of the first byte. This matches the convention used by GPS, AIS, ARINC, and most aerospace/telecom standards. It is the opposite of the "LSB 0" convention used by some microprocessor manuals.


## Future language direction

If bit-level layouts prove common enough, the language could add a `packed` qualifier to groups:

```
group GpsPosition is packed
    msg_type: 3 unsigned
    sat_id: 6 unsigned
    status: 2 unsigned
    latitude: 25 signed
    longitude: 26 signed
end GpsPosition
```

The compiler would generate the bit extraction automatically. This package would become the implementation substrate for packed groups. The decision depends on whether enough real brava code uses `BitBuffer` to justify a language feature.

## Expected output

The example checker in CI links and runs the program and compares its
stdout with this block.

```
type=42
device=99
active=TRUE
temp=-175
checksum=16772215
bits=64
round-trip ok=TRUE
name=BRAVA 1@@@
raw bytes: 172 127
```
