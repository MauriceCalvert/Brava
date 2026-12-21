## 17.30 Utf8

<!-- R-17-UTF8-1, normal -->
The `Utf8` package is the pure codec between bytes and strings. A
`String` is a list of code points whose storage is not observable
(§3.6); UTF-8 is the encoding of the outside world's bytes. The
package decodes bytes into a `String` — strictly, `decode`, or
lossily, `decode_replacing` — encodes a `String` into bytes, and
serves callers working with raw buffers: validation, byte-level
parsers, single code-point encoders.

<!-- R-17-UTF8-10, normal -->
The package is byte-level only. Normalisation, case folding,
collation, and grapheme-cluster segmentation are not here.
UTF-16 transcoding is not here either; it lives at the gateway
boundary that wraps `MultiByteToWideChar` /
`WideCharToMultiByte` on Windows or the equivalent on other
platforms.

<!-- R-17-UTF8-11, structural -->
The validator is Bjoern Hoehrmann's flag-state DFA; the decoder reads
one sequence at a time and names the first fault; the encoder is a
four-arm branch on code-point magnitude. All are Brava bodies of the
`Utf8` package (R-17-UTF8-13): the package declares no `is external`.
The runtime keeps its own copy of the DFA for the boundary decoding of
the bytes it reads (R-16-STR-1), and exposes nothing of it to programs.

```brava
package Utf8 is

    use Collections

public

    type ByteOffset is 0..MAX_LENGTH

    # Types and constants (CodePoint is Core's, R-02-CODE-2)

    type ByteWidth          is 1 .. 4
    type ValidatorState     is 0 .. 15

    INITIAL_STATE:        ValidatorState  = 0
    ACCEPT:               ValidatorState  = 0
    REJECT:               ValidatorState  = 12

    group Decoded is Equatable, Formattable
        cp:    CodePoint
        width: ByteWidth
    end Decoded

    # Error types

    type DecodeErrorKind is (
        InvalidLeadByte,
        TruncatedSequence,
        InvalidContinuation,
        OverlongEncoding,
        SurrogateCodePoint,
        CodePointTooLarge)

    group DecodeError is Equatable, Formattable
        kind:        DecodeErrorKind
        byte_offset: ByteOffset
    end DecodeError

    # Strings
    function decode(bytes: List(Byte)) return Result(String, DecodeError)
        require none
        ensure  none
    function decode_replacing(bytes: List(Byte)) return String
        require none
        ensure  none
    function encode(s: String) return List(Byte)
        require none
        ensure  none
    function byte_length(s: String) return Integral
        require none
        ensure  none

    # Validation
    function validate(bytes: List(Byte)) return Boolean
        require none
        ensure  none
    function validate_streaming(state: ValidatorState,
                                bytes: List(Byte))
        return ValidatorState
        require none
        ensure  none

    # Counting
    function char_count(bytes: List(Byte)) return Integral
        require validate(bytes)
        ensure  none
    function try_char_count(bytes: List(Byte))
        return Result(ByteOffset, DecodeError)
        require none
        ensure  none

    # Decoding
    function decode_at(bytes: List(Byte), byte_offset: Integral)
        return CodePoint, ByteWidth
        require byte_offset >= 0 and byte_offset < count(bytes)
                and validate(bytes)
        ensure  none
    function try_decode_at(bytes: List(Byte), byte_offset: Integral)
        return Result(Decoded, DecodeError)
        require none
        ensure  none
    function iterate(bytes: List(Byte)) yield CodePoint
        require validate(bytes)
        ensure  none
    function iterate_lossy(bytes: List(Byte)) yield CodePoint
        require none
        ensure  none

    # Encoding one code point
    function encode_code_point(cp: CodePoint) return List(Byte)
        require none
        ensure  none
    function encoded_length(cp: CodePoint) return ByteWidth
        require none
        ensure  none

    # Predicates
    function is_noncharacter(cp: CodePoint) return Boolean
        require none
        ensure  none

end Utf8
```

<!-- R-17-UTF8-14, normal -->
`CodePoint` is `Core`'s `code` enumeration (R-02-CODE-2); `Utf8`
declares none of its own. It has no surrogate members, so encoding a
code point or a `String` always succeeds and there is no encode
error. `DecodeError` is the package's one error type and the one
`DecodeError` of the library: a byte sequence that encodes a
surrogate or a value above U+10FFFF is an `Err` of kind
`SurrogateCodePoint` or `CodePointTooLarge`, never a member.

<!-- R-17-UTF8-15, normal -->
`decode(bytes)` returns `Ok` with the `String` when `bytes` is
well-formed UTF-8 (R-17-UTF8-3), and otherwise `Err` with the kind and
byte offset of the first invalid sequence: the bytes `C3 28` give an
`Err` at offset 0. `decode_replacing(bytes)` never fails: it
substitutes `Replacement` (U+FFFD) by the rule of `iterate_lossy`
(R-17-UTF8-7), so `C3 28` gives `Replacement & "("`. `encode(s)` is
the UTF-8 bytes of `s`; `byte_length(s)` is their number, computed
without building them.

<!-- R-17-UTF8-3, normal -->
`validate` returns `TRUE` if and only if `bytes` is a
well-formed UTF-8 sequence: no overlong encodings, no
surrogates in scalar form, no code points above U+10FFFF, no
truncated multi-byte sequences. The implementation is
allocation-free and runs in time proportional to the byte
length, with no data-dependent branches beyond the DFA
transition itself.

<!-- R-17-UTF8-4, normal -->
`validate_streaming` accepts a `ValidatorState` from a prior
call (or `INITIAL_STATE`) and a fresh chunk of bytes, returning
the updated state. A multi-chunk stream is validated by folding
the chunks left-to-right threading the state; the stream is
valid iff the final state equals `ACCEPT`. A returned `REJECT`
is permanent: subsequent calls keep returning `REJECT` and do
not re-examine the bytes.

<!-- R-17-UTF8-5, robust, E_UNPROVEN -->
`char_count` requires valid UTF-8 input: an invalid sequence would be
an `AssertError` (precondition), a logic panic, so a call on bytes not
proven valid is rejected with `E_UNPROVEN` — use `try_char_count` for
untrusted byte data. Both return zero on an empty input.

<!-- R-17-UTF8-16, normal -->
Hostile input (R-00-INPUT-3, R-00-INPUT-6). `validate`, `validate_streaming`,
`decode`, `decode_replacing`, `try_char_count` and the iterators run in time
linear in the number of bytes, in space no more than the result. Validation
gives one result for every partition of the bytes into chunks: folding
`validate_streaming` over any partition ends in `ACCEPT` exactly when
`validate` is TRUE for the whole. An error value carries a kind and an
offset, never the offending bytes.

<!-- R-17-UTF8-6, robust, E_UNPROVEN -->
`decode_at` requires valid `bytes` and a `byte_offset` inside them that
points at a lead byte (i.e. the start of a code-point encoding). All
are preconditions (logic obligations, `E_UNPROVEN` when unproven);
use `try_decode_at` for bytes no proof covers (all external data). The
returned `ByteWidth` is the number of bytes the decoded code
point occupies in the buffer.

<!-- R-17-UTF8-7, normal -->
`iterate` and `iterate_lossy` are yield functions returning
`Iterable(CodePoint)`. Per §6.4.1, calling `.iterator()` on
the returned value produces a fresh iterator and re-walks the
byte buffer from the start. Pure: the same bytes always yield
the same code-point sequence. `iterate` requires valid UTF-8 (a
logic obligation like `char_count`'s, R-17-UTF8-5: unproven,
`E_UNPROVEN`); `iterate_lossy` substitutes
`Replacement` (U+FFFD) per the WHATWG rule (consume as much as
matches the prefix of a valid sequence, emit one U+FFFD, resume
at the next byte that could start a fresh sequence) and never
panics.

<!-- R-17-UTF8-9, normal -->
`is_noncharacter(cp)` is `TRUE` for the 66
Unicode-defined noncharacters: `0xFDD0..0xFDEF` and the last
two code points of every plane (`0xNFFFE` and `0xNFFFF` for
plane `N` in `0..0x10`). Noncharacters are valid scalar values
and pass through the codec unchanged; this predicate is for
callers who want to reject them at application level.

Notes:

<!-- R-17-UTF8-12, structural -->
- `decode` walks the bytes one sequence at a time; it is `Ok` exactly
  when `validate` is `TRUE`.
<!-- R-17-UTF8-13, structural -->
- This package has no gateways and no `is external`. The DFA tables,
  the decoder and the encoder branches are pure Brava code in the
  package; no platform-specific implementation exists.
- For code-point properties beyond the predicates listed here
  (category, bidi class, script, normalisation), a separate
  `Unicode` package (out of scope for v1) is the planned home;
  those properties require Unicode data tables of substantial
  size.
