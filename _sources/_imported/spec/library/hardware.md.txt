## 17.21 Hardware

<!-- R-17-HW-1, normal -->
Platform-specific fixed-width types and bitwise operations.
See also section 16.3.4 for the type-to-C mapping used in
gateway signatures.

```brava
package Hardware is
public

    # Fixed-width signed integers (modular arithmetic, R-17-HW-3).
    type Int8 is -128..127
    type Int16 is -32_768..32_767
    type Int32 is -2_147_483_648..2_147_483_647
    type Int64 is -9_223_372_036_854_775_808..9_223_372_036_854_775_807

    # Fixed-width unsigned integers (modular arithmetic, R-17-HW-3).
    type Uint8 is 0..255
    type Uint16 is 0..65_535
    type Uint32 is 0..4_294_967_295
    type Uint64 is 0..18_446_744_073_709_551_615

    # IEEE binary floating-point types (approximate).
    # Ranges are the maximum finite IEEE 754 values; NaN/±∞ are
    # not valid stored values (R-02-FLOAT-NAN, R-02-FLOAT-INF).
    type Float32 is digits 6
                    -3.40282347e38..3.40282347e38
    type Float64 is digits 15
                    -1.7976931348623157e308..1.7976931348623157e308

    # Platform-dependent types (compiler substitutes per target).
    type Pointer    # Uint32 on 32-bit, Uint64 on 64-bit
    type Size       # same as Pointer

    # Machine constants.
    WORD_SIZE: Uint8    # 32 or 64

    # Word extrema of the target, for gateway code. Concrete values
    # are substituted by the compiler at compile time from the build
    # manifest. They play no part in the integer types of ordinary
    # code, which are exact and target-independent (§2.1, §2.2).
    WORD_MAX_UNSIGNED: Uint64    # 2^32 - 1, 2^16 - 1, 2^8 - 1, etc.
    WORD_MAX_SIGNED:   Int64     # 2^31 - 1, 2^15 - 1, 2^7  - 1, etc.
    WORD_MIN_SIGNED:   Int64     # -2^31, -2^15, -2^7, etc.

    # Bitwise operations.
    # Available on all fixed-width integer types (Int8..Int64,
    # Uint8..Uint64). The compiler generates a specialised version
    # for each type.

    function bit_and(a: T, b: T) return T
        require none
        ensure  none
    function bit_or(a: T, b: T) return T
        require none
        ensure  none
    function bit_xor(a: T, b: T) return T
        require none
        ensure  none
    function bit_not(a: T) return T
        require none
        ensure  none
    function shift_left(a: T, count: Uint8) return T
        require none
        ensure  none
    function shift_right(a: T, count: Uint8) return T
        require none
        ensure  none

    # Rotation: bits shifted out re-enter at the other end.
    function rotate_left(a: T, count: Uint8) return T
        require none
        ensure  none
    function rotate_right(a: T, count: Uint8) return T
        require none
        ensure  none

    # Single-bit access. Bit 0 is the least significant.
    function bit(a: T, n: Uint8) return Boolean
        require none
        ensure  none
    function set_bit(a: T, n: Uint8) return T
        require none
        ensure  none
    function clear_bit(a: T, n: Uint8) return T
        require none
        ensure  none
    function toggle_bit(a: T, n: Uint8) return T
        require none
        ensure  none

    # Bit counting.
    function count_ones(a: T) return Uint8
        require none
        ensure  none
    function count_zeros(a: T) return Uint8
        require none
        ensure  none
    function count_leading_zeros(a: T) return Uint8
        require none
        ensure  none
    function count_trailing_zeros(a: T) return Uint8
        require none
        ensure  none

    # Layouts (§16.11). Raw bits of one message; gateway-only. The error
    # groups are Layout's (§17.32); the byte forms are Layout.decode/encode.
    use Layout
    type Raw    # a finite bit string (length in bits); opaque

    # Building a Raw from what a device delivers, and back (R-17-HW-14).
    function Raw(bytes: List(Byte)) return Raw
        require none
        ensure  none
    function Raw(bytes: List(Byte), bits: Count) return Raw
        require none
        ensure  none
    function Raw(address: Pointer, length: Size) return Raw
        require none
        ensure  none
    function to_bytes(raw: Raw) return List(Byte)
        require none
        ensure  none
    function bit_length(raw: Raw) return Count
        require none
        ensure  none

    function decode(of: type T, raw: Raw) return Result(T, LayoutDecodeError)
        require none
        ensure  none
    function encode(value: T) return Raw
        require none
        ensure  none
        # Result(Raw, LayoutEncodeError) unless total (R-16-LAYOUT-6)

end Hardware
```

<!-- R-17-HW-2, structural -->
- `Byte` (`type Byte is 0..255`) is declared in `Core` (§2.6), not in
  this package; `Hardware.Uint8` ↔ `Byte` is a total, free conversion
  (R-16-HWTYPE-3). The fixed-width types here exist for platform
  interop where the exact machine word size matters, and appear only
  inside gateways (R-16-HWTYPE-1).
- Importing `use Hardware` is a visible declaration that a unit is
  doing something platform-level. It is permitted only in a gateway
  (R-12-PRELUDE-5, `E_USE_HARDWARE_OUTSIDE_GATEWAY`).
<!-- R-17-HW-3, normal -->
- **Hardware integer arithmetic is modular.** On every fixed-width
  integer type (`Int8`..`Int64`, `Uint8`..`Uint64`), `+`, `-`, `*` and
  `**` are two's-complement arithmetic reduced modulo 2^width(T): for a
  signed type the result is the value whose two's-complement bit
  pattern equals the exact result mod 2^width(T). They are lowered
  without no-overflow flags, so they never produce an undefined (poison)
  value and never panic. Conversion between types stays explicit
  (§2.10). These types exist only inside gateways (R-12-PRELUDE-5), so
  wrapping arithmetic never reaches ordinary code, whose integers are
  exact (§2.1).
<!-- R-17-HW-4, normal -->
- Bitwise operations are named functions, not operators. `&` is
  reserved for string/char concatenation.
<!-- R-17-HW-5, normal -->
- Shift counts are taken modulo the type's bit width: on `Int32`, a
  shift by 32 equals a shift by 0. The same holds for rotation counts
  and single-bit positions. These operations never panic.
  `Hardware.shift_left` is modular like the arithmetic (R-17-HW-3): the
  bits shifted past the type's width are dropped. It is the explicit
  wrapping shift, distinct from `Bits.shift_left`, which panics on a
  lost bit (R-17-BITS-5).
<!-- R-17-HW-6, normal -->
- `shift_right` on signed types is an arithmetic shift (sign bit is
  replicated). On unsigned types, vacated bits are zero.
<!-- R-17-HW-7, normal -->
- Rotation wraps bits around: `rotate_left(0x80, 1)` on a Uint8 yields
  `0x01`.
<!-- R-17-HW-8, boundary -->
- `count_ones` is the population count (number of 1-bits). `count_zeros`
  is the complement. `count_leading_zeros` and `count_trailing_zeros`
  return the type's bit width when the value is zero.
<!-- R-17-HW-9, normal -->
- `Float32` and `Float64` do not support bitwise operations.
<!-- R-17-HW-10, normal -->
- Single-bit functions: `bit` tests, `set_bit` sets to 1, `clear_bit`
  sets to 0, `toggle_bit` flips. All count from bit 0 (least
  significant).
<!-- R-17-HW-13, normal -->
- `Raw` and the `decode` / `encode` functions over it serve layouts
  (§16.11). Being `Hardware` members they are gateway-only; `decode`
  and `encode` are defined for every type with an explicit or default
  layout (R-16-LAYOUT-7). The error groups and the forms over
  `List(Byte)` are in `Layout` (§17.32), usable anywhere. Decoding
  failures are values, never panics (R-16-LAYOUT-9).
<!-- R-17-HW-14, normal -->
- A gateway builds a `Raw` from the bytes a device delivers and turns
  one back into bytes; these are `Raw`'s operations, with `decode` and
  `encode`. The bits of a `Raw` are numbered as in a `Layout` byte
  message (R-16-LAYOUT-11): bit `p` lives in byte `p / 8`, most
  significant bit first, or least significant first under a layout's
  `lsb_first`. So `Hardware.decode(T, Hardware.Raw(bytes))` and
  `Layout.decode(T, bytes)` read the same bits; the Raw form ends at the
  Raw's exact bit length, with no whole-byte padding, and a bit left
  over after the message is `SizeMismatch`.
  - `Raw(bytes)` holds every bit of `bytes` (`8 * count(bytes)` bits).
  - `Raw(bytes, bits)` holds the first `bits` bits; `bits` above
    `8 * count(bytes)` panics `IndexOutOfRange`. The bits of the last
    byte past `bits` are carried along and are not part of the bit
    string.
  - `Raw(address, length)` copies `length` bytes of foreign memory
    starting at `address` (`8 * length` bits), as a gateway receives a
    buffer from C.
  - `to_bytes(raw)` is the bytes carrying the bits; `encode`'s Raw has
    zero padding up to the byte boundary, so `to_bytes(encode(v))` is
    `Layout.encode(v)`.
  - `bit_length(raw)` is the number of bits.

  A call of these with other argument types is `E_TYPE`, and so are
  `decode` / `encode` in a unit without `use Layout`, whose error groups
  they return.
<!-- R-17-HW-12, robust -->
- Division of a Hardware integer (`Math.quotient`, `Math.remainder`)
  whose divisor is not provably non-zero is a compile error in
  `panics none` code (every function reachable from an `is exported`
  function, R-16-CEXP-6), since a zero divisor could not panic there.
