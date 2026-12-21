## 17.42 Inflate

<!-- R-17-INFLATE-1, normal -->
`Inflate` decodes and encodes the DEFLATE format (RFC 1951) and its two
wrappers, zlib (RFC 1950) and gzip (RFC 1952), and computes their
checksums, CRC-32 and Adler-32. It is pure; every function is total
over its inputs and reports malformed or over-limit input as `Err`:
no input, however hostile, makes a call panic or produce more output
than the caller's limit. The PNG codec of the graphics stack uses it in
both directions.

```brava
package Inflate is
    use Collections
public

    # ---- Limits ------------------------------------------------------

    # The largest output any call may produce: the longest List. A
    # caller passes a smaller limit for the case at hand (a PNG passes
    # the exact size its header implies).
    MAX_OUTPUT = MAX_LENGTH

    type OutputLimit is 0..MAX_OUTPUT
    type ByteCount   is 0..MAX_LENGTH

    # ---- Errors ------------------------------------------------------

    type InflateErrorKind is
        (Truncated,              # input ended inside a block or trailer
         ReservedBlockType,      # BTYPE = 3
         StoredLengthMismatch,   # LEN is not the complement of NLEN
         BadCodeLengths,         # bad code-length sequence (R-17-INFLATE-4)
         BadSymbol,              # literal/length 286, 287, distance 30, 31, or an unused code
         DistanceTooFar,         # distance reaches before the output start
         LimitExceeded,          # output would pass the caller's limit
         BadHeader,              # zlib or gzip header invalid
         PresetDictionary,       # zlib FDICT set (not supported)
         ChecksumMismatch,       # Adler-32, CRC-32, ISIZE or header CRC mismatch
         TrailingData)           # bytes after the end of a wrapped stream

    group InflateError is Equatable, Formattable
        kind:     InflateErrorKind
        position: ByteCount        # input byte where the error was found
    end InflateError

    # ---- Decoding -----------------------------------------------------

    group Inflated is Equatable
        data:     List(Byte)
        consumed: ByteCount        # input bytes used, through the final block
    end Inflated

    # Raw DEFLATE. Bytes after the final block are not read and are
    # reported through `consumed`.
    function inflate(input: List(Byte), limit: OutputLimit)
        return Result(Inflated, InflateError)
        require none
        ensure  none

    # zlib and gzip: the whole input must be exactly one stream.
    function zlib_decode(input: List(Byte), limit: OutputLimit)
        return Result(List(Byte), InflateError)
        require none
        ensure  none

    function gzip_decode(input: List(Byte), limit: OutputLimit)
        return Result(List(Byte), InflateError)
        require none
        ensure  none

    # ---- Incremental decoding ----------------------------------------

    type StreamFormat is (Raw, Zlib, Gzip)

    type FeedStatus is (NeedMore, Finished)

    group Fed is
        output:   List(Byte)       # bytes produced by this piece
        status:   FeedStatus
        consumed: ByteCount        # bytes of this piece used; less than its
                                   # length only when status is Finished
    end Fed

    # A decoder fed in pieces, for data that arrives in chunks (a
    # channel of byte chunks, a PNG's IDAT chunks).
    class Inflater is
    public
        constructor Inflater(format: StreamFormat, limit: OutputLimit)
            require none

        function feed(mutable decoder: Inflater, piece: List(Byte))
            return Result(Fed, InflateError)
            require none
            ensure  none

        # Ends the input: Err(Truncated) unless the stream has finished.
        # The decoder is lent, so the Err it returns is remembered.
        function finish(mutable decoder: Inflater) return Result(Fed, InflateError)
            require none
            ensure  none
    private
        # (state of the block decoder; not specified)
    end Inflater

    # ---- Encoding -----------------------------------------------------

    type Effort is (Stored, Fast, Thorough)

    function deflate(input: List(Byte), effort: Effort) return List(Byte)
        require count(input) <= MAX_OUTPUT
        ensure  none

    function zlib_encode(input: List(Byte), effort: Effort) return List(Byte)
        require count(input) <= MAX_OUTPUT
        ensure  none

    function gzip_encode(input: List(Byte), effort: Effort) return List(Byte)
        require count(input) <= MAX_OUTPUT
        ensure  none

    # ---- Checksums ----------------------------------------------------

    type Checksum32 is 0..2 ** 32 - 1

    function crc_32(data: List(Byte)) return Checksum32
        require none
        ensure  none
    function crc_32(previous: Checksum32, data: List(Byte)) return Checksum32
        require none
        ensure  none

    function adler_32(data: List(Byte)) return Checksum32
        require none
        ensure  none
    function adler_32(previous: Checksum32, data: List(Byte)) return Checksum32
        require none
        ensure  none
end Inflate
```

**Error positions.** Every `InflateError` names one input byte, counted
from 0 over the whole input (for an `Inflater`, over the concatenation
of every piece fed). Unless a rule below says otherwise it is the byte
holding the last bit the decoder had read when it found the error: the
last bit of the field, code or extra bits that is wrong. A header or
trailer field is checked when its last byte is read, so a wrong field
reports its last byte. `Truncated` reports the length of the input (the
offset one past its last byte); `TrailingData` reports the offset of
the first byte after the stream. These positions are part of the
contract: the incremental decoder reports the same ones
(R-17-INFLATE-8).

### 17.42.1 Decoding rules

<!-- R-17-INFLATE-2, normal -->
`inflate` accepts exactly the streams RFC 1951 defines: stored, fixed
Huffman and dynamic Huffman blocks, ending with the block whose BFINAL
bit is set. Bits are read least significant first; Huffman codes most
significant bit first, as RFC 1951 §3.1.1 says. Unused bits of the last
byte of the final block are ignored; whatever their value, `consumed`
counts that byte. A block type of 3 is `Err(ReservedBlockType)` at the
byte holding the BTYPE bits; a stored block whose LEN is not the
one's complement of NLEN is `Err(StoredLengthMismatch)` at the last
byte of NLEN. A stream that ends before its final block ends is
`Err(Truncated)`.

<!-- R-17-INFLATE-3, normal -->
**Back-references.** A distance larger than the number of bytes produced
so far is `Err(DistanceTooFar)`. Distances reach only into this call's
output: there is no preset dictionary, and a zlib header with FDICT set
is `Err(PresetDictionary)`. A match whose distance is too far is
reported as `DistanceTooFar` even when its length would also pass the
limit: the distance is checked first.

<!-- R-17-INFLATE-4, normal -->
**Code completeness.** A code-length sequence that over-subscribes the
code space is `Err(BadCodeLengths)`. An incomplete code is also
`Err(BadCodeLengths)`, with one exception RFC 1951 permits: a distance
code with exactly one code of length 1 (and none other), or with no
codes at all if the block uses no distance. The code-length code must
be complete. A dynamic header declaring more than 286 literal/length
codes or more than 30 distance codes is `Err(BadCodeLengths)` at the
byte holding the last of its 14 count bits. A code-length repeat (16,
17, 18) that runs past the declared count of lengths, or a 16 with no
previous length, is `Err(BadCodeLengths)`; a 16 with no previous length
is reported before its repeat bits are read. The literal/length code
must contain symbol 256. Decoding a code that a table leaves unused
(the second code of a one-code distance table), a literal/length
symbol 286 or 287, a distance symbol 30 or 31, or any distance when the
block's distance code is empty, is `Err(BadSymbol)`.

<!-- R-17-INFLATE-5, normal -->
**Limits.** Before writing any byte that would make the output longer
than `limit`, the decoder stops with `Err(LimitExceeded)`. The limit is
the caller's word, never the stream's. A match that would pass the
limit is rejected whole, before any of its bytes is written, at the
byte holding the last bit of its distance; a literal at the byte
holding the last bit of its code; a stored block's bytes are checked
one by one, and the error names the stored byte that would pass the
limit. A stream whose output fits the limit exactly decodes.

**Bounded work.** Every decoded symbol either writes at least one byte
or ends a block, and every block, even an empty one, consumes at least
10 bits of input and at most a fixed amount of work. So the work of any
call is at most proportional to `limit + count(input)` without a
separate limit on empty blocks, and no allocation exceeds the limit
plus a constant (the code tables and, for an `Inflater`, a window of
the last 32 768 output bytes).

<!-- R-17-INFLATE-6, normal -->
**zlib.** The header's CM is 8, CINFO at most 7, `(CMF * 256 + FLG)` a
multiple of 31, FDICT clear; else `Err(BadHeader)` or
`Err(PresetDictionary)`. The header is checked byte by byte: CM and
CINFO at byte 0, then at byte 1 the multiple of 31 (`BadHeader`) before
FDICT (`PresetDictionary`). The 4-byte big-endian Adler-32 of the output
follows the final block, starting at the next byte boundary; a mismatch
is `Err(ChecksumMismatch)` at its last byte. Bytes after it are
`Err(TrailingData)`. The FLEVEL field is ignored.

<!-- R-17-INFLATE-7, normal -->
**gzip.** One member only: ID1 = 31, ID2 = 139, CM = 8, reserved FLG bits
(0xE0) zero, each checked when its byte is read; else `Err(BadHeader)`.
MTIME, XFL and OS are not checked. The optional FEXTRA, FNAME, FCOMMENT
and FHCRC fields are skipped; FHCRC is checked: the low 16 bits of the
CRC-32 of the header bytes before it, and a mismatch is
`Err(ChecksumMismatch)` at its last byte. The trailer's CRC-32 and then
ISIZE (output length mod 2^32), each 4 bytes little-endian, must match;
each is checked on its own, so a wrong CRC-32 is reported at its last
byte before ISIZE is read. A second member, or any byte after the
trailer, is `Err(TrailingData)`. Names and comments are not returned.

<!-- R-17-INFLATE-8, normal -->
**Incremental decoding** gives the same result as the whole-buffer
function for every partition of the input into pieces, including empty
pieces: the concatenation of every `output` equals the whole-buffer
result, and the error, if any, has the same kind and position. A
stream that is a prefix of a valid one is never an error until
`finish`: `feed` returns `NeedMore`, and `finish` returns
`Err(Truncated)` at the total length fed. After `Finished` or an `Err`,
a further `feed` of a non-empty piece is `Err(TrailingData)` for `Zlib`
and `Gzip`; for `Raw` the bytes are ignored, and `consumed` of the piece
that finished the stream says where it ended. After an `Err`, every
further `feed` or `finish` returns that same `Err`; `finish` takes its
decoder `mutable` so that its own `Err(Truncated)` is remembered too.
`feed` and `finish` after `Finished` with nothing more return
`Ok(Fed(output = List(), status = Finished, consumed = 0))`.

### 17.42.2 Encoding rules

<!-- R-17-INFLATE-9, normal -->
For every input, `inflate(deflate(input, e), count(input))` is
`Ok(Inflated(data = input, consumed = count(deflate(input, e))))`, and
likewise for the zlib and gzip pairs. The output is a function of the
input and the effort only: the same bytes on every target. A library
version may change the bytes an effort produces, never their decoded
meaning; the change is recorded in the library's change log. The zlib
header is `78 01`, `78 5E` or `78 9C` for `Stored`, `Fast` and
`Thorough`; the gzip header is `1F 8B 08 00`, MTIME 0, XFL 0, 4 or 2,
OS 255, with no optional field.

<!-- R-17-INFLATE-10, normal -->
`Stored` writes stored blocks of at most 65 535 bytes (one empty final
stored block for empty input). `Fast` and `Thorough` write, per block of
at most 65 536 input bytes, a fixed or a dynamic Huffman block, the
dynamic one only when it is strictly shorter, using a window of 32 768
bytes. Compression ratio is a quality of the implementation, not part
of the contract.

*Realisation.* `Fast`: hash chains of depth 4, greedy matching.
`Thorough`: depth 128, lazy matching by one byte. Dynamic codes are
length-limited Huffman codes (15 bits, 7 for the code-length code),
with ties broken by symbol so the output is deterministic. Both are
plain Brava over `List(Byte)`.

### 17.42.3 Checksums

<!-- R-17-INFLATE-11, normal -->
`crc_32` is the CRC of ISO 3309 / ITU-T V.42 as used by gzip and PNG
(reflected polynomial 0xEDB8_8320, initial value and final XOR
0xFFFF_FFFF). `adler_32` is RFC 1950's (modulus 65 521, initial value
1). The two-argument forms continue a checksum:
`crc_32(crc_32(a), b) == crc_32(a & b)`, and the same for Adler-32.
`crc_32(List())` is 0 and `adler_32(List())` is 1.
