## 17.32 Layout

<!-- R-17-LAYOUT-1, normal -->
Layouts (§16.11) over bytes, for ordinary code: a pure package, usable
outside gateways, that decodes a `List(Byte)` already in hand into a
domain value and encodes one back (R-16-LAYOUT-11). The gateway-only
forms over `Hardware.Raw` are in §17.21; both share these error
groups.

```brava
package Layout is
public
    type LayoutFailure is
        (ConstantMismatch, ReservedNotZero, OutOfRange,
         UnknownCode, UnknownTag, SizeMismatch, Truncated,
         NonMinimalVarint, CountTooLarge)

    group LayoutDecodeError is Equatable, Formattable
        bit_offset: UniversalInteger   # library-only spelling (R-02-COUNT-14)
        field_path: String              # e.g. "fix.carrier"
        reason:     LayoutFailure
    end LayoutDecodeError

    group LayoutEncodeError is Equatable, Formattable
        field_path: String
        reason:     LayoutFailure      # CountTooLarge or SizeMismatch
    end LayoutEncodeError

    function decode(of: type T, bytes: List(Byte))
        return Result(T, LayoutDecodeError)
        require none
        ensure  none
    function encode(value: T) return List(Byte)
        require none
        ensure  none
        # Result(List(Byte), LayoutEncodeError) unless total (R-16-LAYOUT-6)
    function encode_checked(value: T) return Result(List(Byte), LayoutEncodeError)
        require none
        ensure  none
end Layout
```

<!-- R-17-LAYOUT-2, normal -->
- `decode` and `encode` are defined for every type with an explicit or
  default layout (R-16-LAYOUT-7) and obey R-16-LAYOUT-6 with
  `List(Byte)` for `Raw`: the bit string is zero-padded to whole
  bytes, and `decode` rejects non-zero padding and trailing bytes.
- A type on a modular scale has the layout of the same type without the
  scale (R-02-UNIT-11), and a stored pattern that is not one of its
  residues is `OutOfRange` (a code past the last member of a cyclic
  enumeration, `UnknownCode`): `decode` never reduces a pattern
  (R-02-MOD-7).
- `encode_checked` uses the same encoding and always returns a
  `Result`, including for a total layout. Generic code can use it
  when the type argument determines whether encoding can fail.
- A `BoundedString(N)` writes its UTF-8 byte count in the minimal width for
  `4 * N`, not the width for `N` (R-16-LAYOUT-6).
- `Layout.encode(text)` of a `String` is its default layout (byte count,
  then UTF-8), not `Utf8.encode(text)` (the bare UTF-8 bytes); a unit
  using both packages qualifies the call (R-12-COLL-1).
