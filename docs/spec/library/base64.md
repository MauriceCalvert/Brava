## 17.43 Base64

<!-- R-17-BASE64-1, normal -->
`Base64` encodes and decodes RFC 4648 §4 (standard alphabet, `=`
padding). Decoding is strict: it accepts exactly the strings `encode`
produces. It is pure. The terminal host and the browser host's
WebSocket handshake use it.

```brava
package Base64 is
    use Collections
    use Math
public
    type Base64Glyph is ("A".."Z", "a".."z", "0".."9", "+", "/", "=")

    type DecodeErrorKind is (BadLength, BadGlyph, BadPadding, NonCanonical)

    # The longest input whose encoding fits MAX_LENGTH code points.
    MAX_ENCODABLE = 3 * 2 ** 30

    type TextPosition is 1..MAX_LENGTH

    group DecodeError is Equatable, Formattable
        kind:     DecodeErrorKind
        position: TextPosition   # code point where the error was found
    end DecodeError

    function encode(data: List(Byte)) return String
        require count(data) <= MAX_ENCODABLE
        ensure  count(encode'result) == 4 * Math.quotient(count(data) + 2, 3)

    function decode(text: String) return Result(List(Byte), DecodeError)
        require none
        ensure  none
end Base64
```

`encode` writes one group of four glyphs per three bytes, the last
group padded with `=` to four glyphs; `encode(List())` is `""`.

<!-- R-17-BASE64-2, normal -->
`decode` rejects: a length not a multiple of 4 (`BadLength`); any code
point outside the alphabet, including whitespace and line breaks
(`BadGlyph`); misplaced `=` (`BadPadding`, below); non-zero bits in the
last glyph's unused low bits (`NonCanonical`). Padding is a suffix of
the final group only: it is `xx==` or `xxx=`, and `=` anywhere else is
`BadPadding`. So `encode(decode(t))` equals `t` whenever `decode`
succeeds, and `decode("")` is `Ok(List())`.

Positions are 1-based code point positions, and exactly one error is
reported, found in this order:

1. The length. A `BadLength` error reports the position one past the
   last complete group of four, or 1 for a text shorter than four.
2. The code points, read from the first. The first one outside the
   alphabet is `BadGlyph` at its position; the first `=` that is
   neither the last code point nor the second-to-last followed by `=`
   is `BadPadding` at its position. Whichever comes first is reported.
3. The unused bits: with `xx==` the second glyph's low 4 bits, with
   `xxx=` the third glyph's low 2 bits must be zero; else
   `NonCanonical` at that glyph's position.
