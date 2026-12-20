## 17.45 ImageCodec

<!-- R-17-CODEC-1, normal -->
`ImageCodec` converts between bytes and `Raster` values. It is pure:
it takes and returns `List(Byte)` and never touches a file (the program
reads the file with `File` and passes the bytes). Every decoder treats
its input as hostile (R-00-INPUT-1..7): any byte sequence gives a
`Raster` or an `Err`, never a panic, and the memory and work of a call
are bounded by its limits, not by numbers in the file.

### 17.45.1 Surface

```brava
package ImageCodec is
    use Collections
    use Image
    use Inflate
    use Math
    use Memory
public

    # (Not `Format`: that name is the §17.5 package.)
    type ImageFormat is (Png, Qoi, Netpbm, Bmp, Jpeg)

    # ---- Limits ------------------------------------------------------

    type MetadataLimit is 0..MAX_LENGTH

    group DecodeLimits is Equatable, Formattable
        pixels:   Image.PixelTotal = Image.MAX_PIXELS
        metadata: MetadataLimit    = 1_048_576   # bytes of skipped chunks/segments, total
    end DecodeLimits

    # ---- Depth narrowing ------------------------------------

    # How a sample wider or narrower than 8 bits becomes a Byte.
    type DepthPolicy is (RejectOtherDepths, Scale(mode: Math.Rounding))

    group DecodeOptions is Equatable, Formattable
        limits: DecodeLimits = DecodeLimits()
        depth:  DepthPolicy  = RejectOtherDepths
    end DecodeOptions

    # ---- Errors -------------------------------------------------------

    type ByteOffset is 0..MAX_LENGTH

    type CodecErrorKind is
        (Unrecognised,          # no known signature
         Truncated,             # input ended early
         Malformed,             # violates the format's grammar
         Unsupported,           # valid file using a feature listed as unsupported
         TooLarge,              # over a limit (R-17-CODEC-3)
         DepthNotAllowed,       # other depth under RejectOtherDepths
         ChecksumMismatch,      # chunk CRC, zlib Adler-32
         TrailingData,          # bytes after the end of the image
         Compression)           # Inflate error inside the file

    group CodecError is Equatable, Formattable
        kind:     CodecErrorKind
        position: ByteOffset     # where the error was found
        detail:   String         # fixed English text naming the rule
    end CodecError

    # ---- Decoding -----------------------------------------------------

    function sniff(bytes: List(Byte)) return @ImageFormat
        require none
        ensure  none

    # (Not `decode`: Base64 and Utf8 export that name.)
    function decode_image(bytes: List(Byte), options: DecodeOptions) return Result(Raster, CodecError)
        require none
        ensure  none

    function decode_png(bytes: List(Byte), options: DecodeOptions) return Result(Raster, CodecError)
        require none
        ensure  none
    function decode_qoi(bytes: List(Byte), options: DecodeOptions) return Result(Raster, CodecError)
        require none
        ensure  none
    function decode_netpbm(bytes: List(Byte), options: DecodeOptions) return Result(Raster, CodecError)
        require none
        ensure  none
    function decode_bmp(bytes: List(Byte), options: DecodeOptions) return Result(Raster, CodecError)
        require none
        ensure  none
    function decode_jpeg(bytes: List(Byte), options: DecodeOptions) return Result(Raster, CodecError)
        require none
        ensure  none

    # ---- Encoding -----------------------------------------------------

    type PngColour is (AlwaysRgba, Smallest)

    group PngOptions is Equatable, Formattable
        colour: PngColour      = Smallest
        effort: Inflate.Effort = Inflate.Effort.Fast
    end PngOptions

    function encode_png(image: Raster, options: PngOptions) return List(Byte)
        require none
        ensure  none
    function encode_qoi(image: Raster) return List(Byte)
        require none
        ensure  none
    # PAM (P7) with TUPLTYPE RGB_ALPHA, or RGB when every pixel is opaque.
    function encode_pam(image: Raster) return List(Byte)
        require none
        ensure  none
    # 32-bit BMP with a BITMAPV4HEADER and an alpha mask.
    function encode_bmp(image: Raster) return List(Byte)
        require none
        ensure  none
end ImageCodec
```

### 17.45.2 Rules for every decoder

<!-- R-17-CODEC-2, normal -->
**Detection.** `sniff` looks only at the first bytes: PNG's 8-byte
signature; `qoif`; `P1`–`P7` followed by whitespace; `BM`; `FF D8 FF`.
`decode_image` dispatches on `sniff` and returns `Err(Unrecognised)` at
position 0 when it gives `NONE`. A file extension plays no part.

<!-- R-17-CODEC-3, normal -->
**Size before allocation.** A decoder reads the declared width and
height, checks them with `Image.checked_extent` and against
`limits.pixels`, and returns `Err(TooLarge)` before allocating pixel
storage or decompressing: a side past `MAX_SIDE`, a pixel count past
`MAX_PIXELS` or past `limits.pixels` is `TooLarge`, a side of 0 is
`Malformed`. The bytes of skipped metadata (ancillary PNG
chunks, JPEG APPn and COM segments, BMP colour profiles) count against
`limits.metadata`; passing it is `Err(TooLarge)`. Work is proportional
to the input length plus the pixel count.

<!-- R-17-CODEC-4, normal -->
**Exactly one image.** Bytes after the end of the image (after PNG's
IEND, QOI's end marker, JPEG's EOI, a Netpbm raster, the BMP pixel
array's last row) are `Err(TrailingData)`. Multi-image files (Netpbm
streams with several images, APNG animation frames) give their first
image only where the format defines a default image (APNG); otherwise
the trailing image is trailing data.

<!-- R-17-CODEC-5, normal -->
**Colour is taken as sRGB.** Colour-management data — PNG `gAMA`,
`cHRM`, `sRGB`, `iCCP`, `cICP`; JPEG ICC profiles in APP2; BMP V5
profiles and colour spaces — is skipped. Pixel values are stored as the
file gives them (after the format's own conversion, such as JPEG's
YCbCr to RGB). A program that needs colour management reads the
metadata itself; it is out of scope.

<!-- R-17-CODEC-6, normal -->
**Depth.** A sample of depth `d` bits other than 8 (maximum
`m = 2^d − 1`, or Netpbm's `maxval`) under `Scale(mode)` becomes
`round(v · 255 / m, mode)`; under `RejectOtherDepths` the file is
`Err(DepthNotAllowed)`. Depths 1, 2 and 4 of grey or palette PNGs and
BMP palette indices are not samples (they are exact indices or exact
greys) and are always accepted: a grey sample of depth `d < 8` scales
exactly, `v · 255 / m` being an integer for `d` in 1, 2, 4.

<!-- R-17-CODEC-7, normal -->
**Grey and palette.** A grey sample `g` gives `Pixel(red = g, green = g,
blue = g)`. Palette indices are looked up; an index past the palette is
`Err(Malformed)`.

<!-- R-17-CODEC-8, normal -->
**Error text.** `detail` is a fixed English sentence per check, chosen
from a table in the implementation (no file content is echoed), so error
values are deterministic and safe to log. `position` is the 0-based
offset of the byte where the check failed (the first byte past the end
for `Truncated`).

### 17.45.3 PNG

<!-- R-17-CODEC-PNG-1, normal -->
Accepted: PNG as specified by ISO/IEC 15948 (W3C PNG, second edition),
every colour type and bit depth combination of its table 11.1, both
interlace methods (none and Adam7), filter method 0 with filter types
0–4, compression method 0.

<!-- R-17-CODEC-PNG-2, normal -->
**Chunk grammar.** The signature; `IHDR` first, with length 13; at most
one `PLTE`, before the first `IDAT`, required for colour type 3,
forbidden for types 0 and 4; one or more `IDAT` chunks, consecutive;
`IEND` last, with length 0. Each chunk's CRC-32 over type and data must
match (`Err(ChecksumMismatch)`); a chunk length over 2^31 − 1 is
`Err(Malformed)`. An unknown chunk whose type's first letter is
upper-case (critical) is `Err(Unsupported)`; an unknown ancillary chunk
is skipped (counted against `limits.metadata`). `tRNS` is applied
(R-17-CODEC-PNG-4); every other known ancillary chunk is skipped and
counted the same way. `IHDR` holds a colour type and depth pair of
table 11.1 and compression, filter and interlace methods 0, 0 and 0 or
1, else `Err(Malformed)`. `PLTE` holds 1 to 256 entries of three bytes,
and for type 3 no more than 2^depth; at most one `tRNS`, after `PLTE`
for type 3 and before the first `IDAT`; any other arrangement is
`Err(Malformed)`. Nothing follows `IEND` (`Err(TrailingData)`).
Positions (R-17-CODEC-8): a chunk-level error is at the chunk's first
byte, a CRC mismatch at the CRC field, an `IHDR` field error at that
field, and an image-data error (R-17-CODEC-PNG-3) at the first `IDAT`
data byte.

<!-- R-17-CODEC-PNG-3, normal -->
**Image data.** The concatenated IDAT data is a zlib stream
(R-17-INFLATE-6) decoded with the exact output size the header implies
(sum over the non-empty passes of `rows · (1 + bytes per row)`; an
Adam7 pass with no columns or no rows contributes nothing, not even
filter bytes) as its limit. When that size exceeds
`Inflate.MAX_OUTPUT` the file is `Err(TooLarge)`. Errors map as
follows: an Adler-32 mismatch is `Err(ChecksumMismatch)`; every other
`InflateError`, including output that would pass the limit and bytes
after the zlib stream, is `Err(Compression)`; output shorter than the
size is `Err(Malformed)`. A filter-type byte over 4, and a palette
index past the palette, are `Err(Malformed)`. Filtering is reversed as the standard says (Paeth
with its tie order). Header dimensions that `checked_extent` rejects as
`BadDimensions` (zero) are `Err(Malformed)`; as `TooLarge`,
`Err(TooLarge)`.

<!-- R-17-CODEC-PNG-4, normal -->
**Transparency.** Without `tRNS`, alpha is 255 (types 0, 2, 3) or taken
from the data (types 4, 6). With `tRNS`: type 3 gives alpha per palette
entry (entries past its length are 255; a `tRNS` longer than the
palette is `Err(Malformed)`); types 0 and 2 make pixels equal to the
key fully transparent, compared at the file's depth before narrowing;
types 4 and 6 with `tRNS` are `Err(Malformed)`.

<!-- R-17-CODEC-PNG-5, normal -->
**Animation.** An APNG's `acTL`, `fcTL` and `fdAT` chunks are ancillary
and skipped: the result is the default image.

<!-- R-17-CODEC-PNG-6, normal -->
**Encoding.** `encode_png` writes the signature, `IHDR`, `PLTE` and `tRNS`
when used, one or more `IDAT` chunks of at most 65 536 data bytes, and
`IEND`, nothing else; no interlacing; bit depth 8. `AlwaysRgba` writes
colour type 6. `Smallest` picks, in this order, the first that holds
every pixel exactly: grey (type 0) when every pixel is opaque with
`red == green == blue`; grey with alpha (type 4) when `red == green ==
blue`; palette (type 3, with `tRNS` if any alpha is below 255) when at
most 256 distinct pixels occur, palette in order of first occurrence in
row-major order; RGB (type 2) when every pixel is opaque; else RGBA
(type 6). Each row's filter is the type 0–4 with the least sum of
absolute values of the filtered bytes taken as signed (−128..127), the
lowest type on a tie. So the bytes are a function of the raster and the
options. `decode_png(encode_png(r, o), DecodeOptions())` is `Ok(r)` for
every raster `r` within the default limits.

### 17.45.4 QOI

<!-- R-17-CODEC-QOI-1, normal -->
Accepted: the QOI specification version 1.0 (2022). The 14-byte header
(`qoif`, width and height big-endian, `channels` 3 or 4, `colorspace` 0
or 1), the chunk stream, the end marker of seven `0x00` bytes and one
`0x01`. `channels` and `colorspace` are informative: the stream always
carries RGBA. Decoding stops when width × height pixels have been
produced; a run (`QOI_OP_RUN`) past the last pixel is `Err(Malformed)`;
input that ends before the end marker is complete is `Err(Truncated)`;
end-marker bytes that differ from it are `Err(Malformed)`.

<!-- R-17-CODEC-QOI-2, normal -->
`encode_qoi` writes `channels` 4 if any pixel's alpha is below 255, else
3; `colorspace` 0. It follows the reference encoder's choice of
operations (index, then diff, then luma, then RGB or RGBA; runs of at
most 62), so its output equals the reference encoder's for every image.

### 17.45.5 Netpbm (PBM, PGM, PPM, PAM)

<!-- R-17-CODEC-NETPBM-1, normal -->
Accepted: `P1`–`P6` (Netpbm, plain and raw) and `P7` (PAM) with
`TUPLTYPE` `BLACKANDWHITE`, `GRAYSCALE`, `GRAYSCALE_ALPHA`, `RGB` or
`RGB_ALPHA` (and the `_ALPHA` forms of black and white). Header
whitespace is ASCII space, tab, CR, LF, VT, FF; a `#` comment runs to
the end of its line and counts as whitespace. `maxval` is in
`1..65_535`; samples above `maxval` are `Err(Malformed)`. In `P1` and
`P4`, 1 is black; in a PAM `BLACKANDWHITE` tuple type (with `maxval`
1), 0 is black and 1 white, as the PAM specification says. Samples
wider than one byte are big-endian. After the last sample of a plain raster
(`P1`–`P3`) only whitespace may follow; a raw raster (`P4`–`P7`) ends
the file (R-17-CODEC-4).

<!-- R-17-CODEC-NETPBM-2, normal -->
A `maxval` other than 255 is a depth other than 8 (R-17-CODEC-6), except
`maxval` 1 in a PBM, which is black and white.

### 17.45.6 BMP

<!-- R-17-CODEC-BMP-1, normal -->
Accepted: the 14-byte file header followed by a `BITMAPCOREHEADER` (12),
`BITMAPINFOHEADER` (40), `BITMAPV4HEADER` (108) or `BITMAPV5HEADER` (124);
bit counts 1, 4, 8 (with a palette), 16, 24, 32; compression `BI_RGB`
and `BI_BITFIELDS` (16 and 32 bits, masks contiguous and not
overlapping, each at most 8 bits wide, else `Err(Unsupported)`);
bottom-up and top-down (negative height) rows, each padded to 4 bytes.
`BI_RLE4`, `BI_RLE8`, `BI_JPEG`, `BI_PNG` and `BI_ALPHABITFIELDS` are
`Err(Unsupported)`. Planes must be 1.

<!-- R-17-CODEC-BMP-2, normal -->
**Alpha.** A 32-bit `BI_RGB` image is opaque (its fourth byte is
ignored), unless the header is V4 or V5 and its alpha mask is non-zero.
A bitfield channel of `n < 8` bits scales as a depth-`n` sample
(R-17-CODEC-6). The pixel array offset must lie inside the file and at or
after the headers and palette. A V5 header's profile data (its offset
and size, counted from the start of the info header) must lie inside
the file without overlapping the pixel array; it counts against
`limits.metadata`, and its bytes are not trailing data even when they
follow the pixel array. Other bytes after the last row are
`Err(TrailingData)`.

### 17.45.7 JPEG (baseline)

<!-- R-17-CODEC-JPEG-1, normal -->
Accepted: ITU-T T.81 sequential DCT with Huffman coding and 8-bit
samples (`SOF0`, and `SOF1` with 8-bit samples), with one component
(grey) or three (YCbCr, or RGB when an Adobe `APP14` segment says
transform 0); the luma component's sampling factors each 1 or 2 and
both chroma components' 1 × 1 (4:4:4, 4:2:2, 4:4:0, 4:2:0); interleaved
and non-interleaved scans; restart intervals; JFIF and Exif files.
`Err(Unsupported)`: progressive (`SOF2`), lossless, hierarchical and
arithmetic-coded frames, 12-bit samples, four components (CMYK, YCCK),
other sampling factors, and a frame height of 0 (height given later by
`DNL`).

*Sampling, the strict reading.* The first frame component is the luma
(or, in an RGB frame, R); its horizontal and vertical factors are each 1
or 2, and every other component is 1 × 1. A grey file's single component
may carry any of those four factor pairs: a one-component scan is
non-interleaved, one block per MCU, so the factors do not change its
pixels. An RGB frame (Adobe transform 0) has no luma to subsample around,
so all three of its components are 1 × 1; any other factors are
`Err(Unsupported)`. A frame with 2 or more than 3 components is
`Err(Unsupported)`; 0 components, or a factor outside `1..4` or a
quantisation-table number above 3, is `Err(Malformed)` (T.81 forbids
them). A `DQT` table with 16-bit values (`Pq = 1`) is accepted with
either frame type; `Pq` above 1 is `Err(Malformed)`.

<!-- R-17-CODEC-JPEG-2, normal -->
**Marker grammar.** `SOI` first; tables (`DQT`, `DHT`, `DRI`) before or
between scans; one frame header; scans until `EOI`. Fill bytes `FF`
before a marker are allowed. A Huffman table that over-subscribes its
code space, a quantisation value of 0, a component referring to a
missing table, a component that no scan covers or that two scans cover,
or a restart marker out of sequence is `Err(Malformed)`. Entropy-coded data
that ends before every block of the scan is decoded is
`Err(Truncated)`.

The rest of the grammar, each case `Err(Malformed)` unless named: a
second `SOI`, a second frame header, `RSTn` or `TEM` between segments,
`DNL`, a reserved or unknown marker, a byte other than `FF` where a
marker is expected, a segment length below 2 (a segment that runs past
the input is `Err(Truncated)`), a scan before the frame header, a scan
header whose length does not match its component count, whose `Ss`,
`Se`, `Ah`, `Al` are not 0, 63, 0, 0, whose components are not in frame
order or name a component the frame lacks, or that selects a Huffman
table holding a symbol baseline cannot use (a DC size above 11, an AC
size above 10, or an AC size of 0 other than `0x00` and `0xF0`); two
components with one identifier; an Adobe `APP14` segment with fewer
than 12 data bytes, a transform above 2, or transform 2 (YCCK) with
three components. In the entropy-coded data: a decoded DC value
outside −32 768..32 767, a zero run that passes coefficient 63, a code
no table holds, a whole byte left over after the last block of a
restart interval or of the scan, and a missing restart marker. Data
that runs out mid-block, including the zero bits the decoder supplies
past the end of the data decoding to garbage, is `Err(Truncated)`.
`FF` followed by any byte other than `00` ends the entropy-coded data.
The data bytes of every `APPn` and `COM` segment (`Adobe` included),
the length field minus 2, count against `limits.metadata`. Error
positions are 0-based byte offsets.

<!-- R-17-CODEC-JPEG-3, normal -->
**Exact arithmetic.** JPEG decoders differ by their inverse DCT; this
one is fixed so that its output is part of the contract:

1. **Inverse DCT:** the butterfly of the Independent JPEG Group's
   `jpeg_idct_islow` (`jidctint.c`), columns first, then rows, computed
   in **exact** integer arithmetic (no 32-bit wrap-around, so hostile
   coefficients cannot overflow; Brava's integers are exact). Its
   constants, normative here, are the cosine products scaled by 2^13:
   2 446, 3 196, 4 433, 6 270, 7 373, 9 633, 12 299, 15 137, 16 069,
   16 819, 20 995, 25 172 (`FIX(0.298 631 336)` … `FIX(3.072 711 026)`).
   `descale(x, n) = ⌊(x + 2^(n−1)) / 2^n⌋`; the column pass descales by
   13 − 2 = 11 bits, the row pass by 13 + 2 + 3 = 18 bits. A dequantised
   coefficient is the decoded value times the quantisation value, both
   exact. Each result plus 128 is clamped to `0..255` (no range-limit
   table, no masking). For every block whose IJG computation does not
   overflow 32 bits, the result equals IJG's; fixtures pin it.
2. **Upsampling:** each chroma sample is replicated over the 2 × 1,
   1 × 2 or 2 × 2 luma samples it covers (no interpolation).
3. **Colour:** with `Y`, `Cb`, `Cr` in `0..255`, exactly
   `R = round(Y + 1.402·(Cr − 128))`,
   `G = round(Y − 0.344 136·(Cb − 128) − 0.714 136·(Cr − 128))`,
   `B = round(Y + 1.772·(Cb − 128))`, each as an exact rational,
   rounded `HalfEven`, then clamped to `0..255` (ITU-T T.871).

*The 64-bit bound.* The exact computation never needs more than 64
bits, so the realisation keeps it in machine integers. A dequantised
coefficient is at most 32 767 × 65 535 < 2^31 in magnitude; the column
pass keeps its intermediates below 2^47 and its outputs below 2^36; the
row pass keeps its intermediates below 2^52. The colour sums are below
2^30 (the green numerator, scaled by 10^6, biased non-negative).

<!-- R-17-CODEC-JPEG-4, normal -->
**Orientation.** The Exif orientation tag is not applied. A program that
honours it reads the tag and calls `Image.rotate` and the flips.

JPEG encoding is not provided.

### 17.45.8 Realisation notes

*Realisation.* The decoders read every part of a file with plain Brava
loops over `List(Byte)`: fixed binary headers through small big- and
little-endian readers, the Netpbm and PAM headers through a hand-written
tokenizer (whitespace and `#` comments as R-17-CODEC-NETPBM-1 states),
and the chunk, run and bit streams directly. Hot loops write rows into a
`mutable List(Byte)` and build the raster once at the end; if per-byte
bounds checks dominate, a loop becomes a Runtime loop like the raster
operations (§17.44.9). Every decoder is meant to be fuzzed with a
coverage-guided fuzzer.
