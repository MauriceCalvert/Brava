## 17.44 Image

<!-- R-17-IMAGE-1, normal -->
`Image` defines the in-memory image, `Raster`, and the pure operations
on it. A `Raster` is an immutable value like a `List`: operations return
new rasters, and the compiler updates in place when the value has one
holder (value semantics). Every operation is pure, total over the inputs its
`require` admits, and gives the same bytes on every target.

### 17.44.1 Pixels and coordinates

```brava
package Image is
    use Collections
    use Math
    use Memory
public

    # ---- Limits --------------------------------------------

    MAX_SIDE   = 65_535
    MAX_PIXELS = 2 ** 28

    # The side of a raster's storage tiles (R-17-IMAGE-19).
    TILE_SIDE = 64

    type Side       is 1..MAX_SIDE          # a width or a height
    type PixelIndex is 1..MAX_SIDE          # a column or a row number
    type PixelTotal is 1..MAX_PIXELS

    # ---- Pixels ------------------------------------------------------

    # 8-bit sRGB-encoded colour with straight (not premultiplied)
    # alpha. Alpha 0 is fully transparent, 255 opaque.
    group Pixel is Equatable, Formattable
        red:   Byte
        green: Byte
        blue:  Byte
        alpha: Byte = 255
    end Pixel

    TRANSPARENT: Pixel = Pixel(red = 0, green = 0, blue = 0, alpha = 0)
    BLACK:       Pixel = Pixel(red = 0, green = 0, blue = 0)
    WHITE:       Pixel = Pixel(red = 255, green = 255, blue = 255)

    # ---- Places ------------------------------------------------------

    group Extent is Equatable, Formattable
        width:  Side
        height: Side
    end Extent

    # Pixel (column, row) covers [column - 1, column] x [row - 1, row]
    # of the plane whose origin is the top-left corner, y down.
    group PixelPoint is Equatable, Comparable(row, column), Formattable
        column: PixelIndex
        row:    PixelIndex
    end PixelPoint

    # A rectangle of whole pixels, inclusive of both corners.
    group Region is Equatable, Formattable
        first: PixelPoint                     # top-left pixel
        last:  PixelPoint                     # bottom-right pixel
    end Region
```

```brava
    function pixel_count(size: Extent) return Integral
        require none
        ensure  pixel_count'result == size.width * size.height

    function well_formed(area: Region) return Boolean is
        return area.first.column <= area.last.column and area.first.row <= area.last.row
    end well_formed
```

<!-- R-17-IMAGE-2, normal -->
Every function taking a `Region` requires it to be `well_formed` and to
lie inside the raster it applies to (`inside`, §17.44.2). `PixelPoint` orders
by row, then column: the order of `pixels(r)` (§17.44.2).

<!-- R-17-IMAGE-3, robust, E_UNPROVEN -->
Every function that creates a raster of extent `e` requires
`pixel_count(e) <= MAX_PIXELS`; decoders check it and return `Err`
instead (§17.45).

### 17.44.2 The Raster class

```brava
    class Raster is Equatable, Formattable
    public
        # (constructors are private; rasters come from the functions below)
    private
        # (storage: not specified; see Realisation in §17.44.9)
    end Raster

    function blank(size: Extent, fill: Pixel) return Raster
        require size.width * size.height <= MAX_PIXELS
        ensure  extent(blank'result) == size

    # Bytes are red, green, blue, alpha per pixel, rows top to bottom,
    # pixels left to right within a row.
    function from_rgba(size: Extent, bytes: List(Byte)) return Raster
        require size.width * size.height <= MAX_PIXELS
        require count(bytes) == 4 * size.width * size.height
        ensure  extent(from_rgba'result) == size

    function to_rgba(image: Raster) return List(Byte)
        require none
        ensure  count(to_rgba'result) == 4 * pixel_count(extent(image))

    # The RGBA bytes of one storage tile, counted from 1, and the
    # raster made of such tiles (R-17-IMAGE-19, R-17-IMAGE-20).
    function tile_rgba(image: Raster, tile_column: Integral, tile_row: Integral) return List(Byte)
        require none
        ensure  none
    function from_tiles(size: Extent, tiles: List(List(Byte))) return @Raster
        require none
        ensure  none

    function extent(image: Raster) return Extent
        require none
        ensure  none
    function width(image: Raster) return Side
        require none
        ensure  width'result == extent(image).width
    function height(image: Raster) return Side
        require none
        ensure  height'result == extent(image).height

    # (`holds` and `with_pixel` are named so as not to meet
    # Collections' `contains` and `put`, R-12-COLL-2.)
    function holds(image: Raster, at: PixelPoint) return Boolean
        require none
        ensure  none
    is
        return at.column <= width(image) and at.row <= height(image)
    end holds

    function inside(image: Raster, area: Region) return Boolean
        require none
        ensure  none
    is
        return holds(image, area.last)
    end inside

    function pixel(image: Raster, at: PixelPoint) return Pixel
        require holds(image, at)
        ensure  none

    # The pixel at the place inside the raster nearest to (column, row):
    # total, for filters and kernels.
    function pixel_clamped(image: Raster, column: PlacementCoordinate,
                           row: PlacementCoordinate) return Pixel
        require none
        ensure  none

    function with_pixel(image: Raster, at: PixelPoint, value: Pixel) return Raster
        require holds(image, at)
        ensure  extent(with_pixel'result) == extent(image)
        ensure  pixel(with_pixel'result, at) == value

    # The loan form of `with_pixel`: changes the raster in place.
    function set_pixel(mutable image: Raster, at: PixelPoint, value: Pixel)
        require holds(image, at)
        ensure  none

    # Every pixel in row-major order (§17.44.1), with its place.
    function pixels(image: Raster) yield PlacedPixel
        require none
        ensure  none

    group PlacedPixel is Equatable
        at:    PixelPoint
        value: Pixel
    end PlacedPixel
```

<!-- R-17-IMAGE-4, normal -->
**Value semantics.** Two rasters are equal when their extents are equal
and every pixel is equal. Changing a raster never changes another value
that shares storage with it. `set_pixel(mutable image, at, v)` changes
a `mutable` binding in place (a loan, R-00-MUTABLE-5); `with_pixel`
retains its argument (its result shares the tiles), so a `mutable`
binding cannot be passed to it (R-00-MUTABLE-21), and
`image = with_pixel(image, at, v)` on a plain binding is updated in
place only when the raster has one holder at run time. The realisation
keeps both cheap for large rasters (§17.44.9).

<!-- R-17-IMAGE-5, normal -->
**Formatting.** `to_string` of a raster is `Raster(width = W, height = H)`.
It never prints pixels.

<!-- R-17-IMAGE-6, normal -->
**`from_rgba` and `to_rgba`** are inverses:
`to_rgba(from_rgba(e, b)) == b` and `from_rgba(extent(r), to_rgba(r)) == r`.

<!-- R-17-IMAGE-19, normal -->
**Tiles.** A raster of extent `e` is divided into tiles of
`TILE_SIDE × TILE_SIDE` pixels, `⌈e.width / TILE_SIDE⌉` across and
`⌈e.height / TILE_SIDE⌉` down; the tiles of the last column and the last
row are narrower or shorter when the extent is not a multiple of
`TILE_SIDE`. `tile_rgba(r, c, n)` is the RGBA bytes of the tile in tile
column `c` and tile row `n`, counted from 1, row by row as `to_rgba`
orders them; the empty list when the raster has no such tile. It costs
O(1): it is the stored tile, shared.

<!-- R-17-IMAGE-20, normal -->
**Building from tiles.** `from_tiles(e, tiles)` is the raster of extent
`e` whose tiles, in row-major order of tile rows, are `tiles`, so that
`tile_rgba(from_tiles(e, t), c, n)` is the tile at that place in `t`. It
is `NONE` when `e` holds more than `MAX_PIXELS` pixels, when `tiles`
does not have one tile for each place, or when a tile's length is not
four times its pixels. It costs O(number of tiles): the tiles are
shared, not copied. `from_tiles(extent(r), every tile_rgba(r, c, n))`
equals `r`.

### 17.44.3 Per-pixel functions

```brava
    # f applied to every pixel.
    function map_pixels(image: Raster, change: function(Pixel) return Pixel) return Raster
        require none
        ensure  extent(map_pixels'result) == extent(image)

    # A new raster whose pixel at p is shade(p, input).
    function render(size: Extent, shade: function(PixelPoint, K) return Pixel, input: K)
        return Raster
        require size.width * size.height <= MAX_PIXELS
        ensure  none

    # ---- Neighbourhoods ------------------------------------------------

    MAX_RADIUS = 16

    type Radius is 1..MAX_RADIUS
    type Offset is -MAX_RADIUS..MAX_RADIUS

    type EdgePolicy is (Clamp, Mirror, Fill(outside: Pixel))

    class Neighbourhood is
    public
        # (built by filter; not constructible by programs)
    private
    end Neighbourhood

    function around_centre(around: Neighbourhood) return PixelPoint
        require none
        ensure  none
    function around_radius(around: Neighbourhood) return Radius
        require none
        ensure  none

    # The pixel at the centre + (dx, dy), resolved by the edge policy.
    # Whether (dx, dy) is within the reach: what `near` requires,
    # named so a shade function can test it before the call.
    function reaches(around: Neighbourhood, dx: Offset, dy: Offset) return Boolean
        require none
        ensure  none
    is
        reach: Radius = around_radius(around)
        return dx <= reach and 0 - dx <= reach and dy <= reach and 0 - dy <= reach
    end reaches

    function near(around: Neighbourhood, dx: Offset, dy: Offset) return Pixel
        require reaches(around, dx, dy)
        ensure  none

    function filter(image: Raster, reach: Radius, edges: EdgePolicy,
                    shade: function(Neighbourhood, K) return Pixel, input: K)
        return Raster
        require none
        ensure  none
```

<!-- R-17-IMAGE-7, normal -->
**Meaning.** `map_pixels`, `render` and `filter` mean exactly the
row-major loop over every pixel that calls the function once per pixel
and builds the result. The function types are pure and `panics none`
(their default, R-11-FNTYPE-1), so the order of calls is unobservable
and the implementation may compute pixels in any order or in parallel.
The only panics an operation can raise are resource panics
(`AllocationFailure`, `StackExhausted`), which are raised at
acquisition and are not tied to a pixel. `render` with a kernel
function is what a GPU host runs (kernels, chapter 16); `map_pixels` and `filter` run
on the CPU.

The result extent of `render` (`size`) and of `filter` (the extent of
`image`) is part of this rule, not an `ensure`: both are generic, and
their bodies are proven per instance, where the extent of a raster
built by a class constructor is not a fact the prover holds. Fixtures
check it.

<!-- R-17-IMAGE-8, normal -->
**Edges.** `near` resolves a point outside the raster by the policy given
to `filter`: `Clamp` takes the nearest pixel inside; `Mirror` reflects
about the edge pixel's outer side (column 0 maps to 1, column −1 to 2;
column `W + 1` to `W`), and repeats with period `2W` when the reach
exceeds the raster (the symmetric extension); `Fill(p)` gives `p`. Neighbourhoods always see the
source raster, never pixels already computed.

### 17.44.4 Geometry operations

```brava
    function crop(image: Raster, area: Region) return Raster
        require well_formed(area) and inside(image, area)
        ensure  width(crop'result)  == area.last.column - area.first.column + 1
        ensure  height(crop'result) == area.last.row - area.first.row + 1

    type Turn is (Quarter, Half, ThreeQuarters)     # clockwise

    function rotate(image: Raster, turn: Turn) return Raster
        require none
        ensure  none
    function flip_horizontal(image: Raster) return Raster
        require none
        ensure  extent(flip_horizontal'result) == extent(image)
    function flip_vertical(image: Raster) return Raster
        require none
        ensure  extent(flip_vertical'result) == extent(image)

    # The raster placed on a canvas of the given extent filled with
    # `fill`, its pixel (1, 1) landing on (at.column, at.row) of the
    # canvas. Parts outside are cut.
    function place(image: Raster, canvas: Extent, at: Placement, fill: Pixel) return Raster
        require canvas.width * canvas.height <= MAX_PIXELS
        ensure  extent(place'result) == canvas

    # A placement may be partly or wholly outside the canvas.
    type PlacementCoordinate is -MAX_SIDE..MAX_SIDE
    group Placement is Equatable, Formattable
        column: PlacementCoordinate
        row:    PlacementCoordinate
    end Placement
```

<!-- R-17-IMAGE-9, normal -->
`rotate(r, Quarter)` turns 90° clockwise: the pixel at `(c, r)` of a
`W × H` raster lands at `(H - r + 1, c)` of the `H × W` result. `Half`
and `ThreeQuarters` are two and three quarter turns. Flips mirror the
columns or the rows. These operations move pixels and never change a
pixel's value.

### 17.44.5 Compositing

```brava
    type BlendMode is (Source, SourceOver, DestinationIn, DestinationOut, Multiply)

    function blend(below: Pixel, above: Pixel, mode: BlendMode) return Pixel
        require none
        ensure  none

    # Every pixel of `above` blended onto `below`, the pixel (1, 1) of
    # `above` landing on (at.column, at.row) of `below`. Pixels of
    # `above` outside `below` are dropped.
    function composite(below: Raster, above: Raster, at: Placement, mode: BlendMode)
        return Raster
        require none
        ensure  extent(composite'result) == extent(below)
```

<!-- R-17-IMAGE-10, normal -->
**Exact formulas.** Write `cs, as` for a colour channel and the alpha of
`above`, `cd, ad` for `below`, all integers in `0..255`. Every division
below is exact rational division followed by one rounding to the
nearest integer, ties to even (`HalfEven`). Each colour channel
(red, green, blue) is computed independently by the same formula.

| Mode | Result alpha `ao` | Result colour `co` |
|---|---|---|
| `Source` | `as` | `cs` |
| `SourceOver` | `round((as·255 + ad·(255 − as)) / 255)` | `round((cs·as·255 + cd·ad·(255 − as)) / (as·255 + ad·(255 − as)))` |
| `DestinationIn` | `round(ad·as / 255)` | `cd` |
| `DestinationOut` | `round(ad·(255 − as) / 255)` | `cd` |
| `Multiply` | as `SourceOver` | `round((cs·cd·as·ad + cs·as·255·(255 − ad) + cd·ad·255·(255 − as)) / (255 · (as·255 + ad·(255 − as))))` |

When the denominator of a colour formula is zero, or `ao` is 0, the
result is `TRANSPARENT`. Blending is in the sRGB-encoded values, which is what SVG 1.1 and browsers do by default.

<!-- R-17-IMAGE-11, normal -->
These formulas are the reference. Every implementation, the GPU
included (kernels, chapter 16), must give these exact results. The true values of every
numerator and denominator are below 2^32 (the `Multiply` numerator is
at most 255^4), but an interval bound taken term by term is not, so
`blend` is a kernel-library operation with a compiler-provided GPU
definition (R-16 kernel library), not a body checked by the width rule.

### 17.44.6 Resizing and conversion

```brava
    type ResampleFilter is (Nearest, Box, BoxLinear)

    function resize(image: Raster, size: Extent, method: ResampleFilter) return Raster
        require size.width * size.height <= MAX_PIXELS
        ensure  extent(resize'result) == size

    # Rec. 709 luma on the encoded values, alpha kept.
    function to_gray(image: Raster) return Raster
        require none
        ensure  extent(to_gray'result) == extent(image)
```

<!-- R-17-IMAGE-12, normal -->
**`Nearest`.** Destination pixel `(c, r)` of a `W' × H'` result takes
source pixel `(⌊(2c − 1)·W / (2W')⌋ + 1, ⌊(2r − 1)·H / (2H')⌋ + 1)` of
the `W × H` source: the one containing the destination pixel's centre
(a centre on a boundary belongs to the pixel to its right or below).

<!-- R-17-IMAGE-13, normal -->
**`Box`.** Destination pixel `(c, r)` covers the source rectangle
`[(c−1)·W/W', c·W/W'] × [(r−1)·H/H', r·H/H']`. Each source pixel's weight
is the exact rational area of its overlap with that rectangle. Alpha is
the weighted mean of alphas; each colour channel is the alpha-weighted
mean of that channel (weights `area · alpha`), so transparent pixels do
not darken edges. Each result is rounded once, `HalfEven`; a zero total
alpha gives `TRANSPARENT`.

<!-- R-17-IMAGE-14, normal -->
**`BoxLinear`.** As `Box`, but each colour value is first decoded to
linear light through `SRGB_TO_LINEAR` (§17.44.7), the weighted mean of
the linear values is rounded once, `HalfEven`, to a `Linear16`, and
that is encoded back through `linear_to_srgb`. Downscaling photographs with `BoxLinear`
avoids the darkening of fine bright detail that `Box` shows.

<!-- R-17-IMAGE-15, normal -->
**`to_gray`.** `y = round((54·R + 183·G + 19·B) / 256, HalfEven)`
(Rec. 709 weights to 1/256), written to all three channels.

### 17.44.7 sRGB tables

```brava
    type Linear16 is 0..65_535

    # SRGB_TO_LINEAR[v + 1] is the linear light of encoded value v,
    # scaled to 0..65_535 (R-17-IMAGE-16).
    SRGB_TO_LINEAR: BoundedList(Linear16, 256) = BoundedList(
        0, 20, 40, 60, 80, 99, 119, 139, 159, 179, 199, 219, 241, 264, 288, 313,
        340, 367, 396, 427, 458, 491, 526, 562, 599, 637, 677, 718, 761, 805, 851, 898,
        947, 997, 1048, 1101, 1156, 1212, 1270, 1330, 1391, 1453, 1517, 1583, 1651, 1720, 1790, 1863,
        1937, 2013, 2090, 2170, 2250, 2333, 2418, 2504, 2592, 2681, 2773, 2866, 2961, 3058, 3157, 3258,
        3360, 3464, 3570, 3678, 3788, 3900, 4014, 4129, 4247, 4366, 4488, 4611, 4736, 4864, 4993, 5124,
        5257, 5392, 5530, 5669, 5810, 5953, 6099, 6246, 6395, 6547, 6700, 6856, 7014, 7174, 7335, 7500,
        7666, 7834, 8004, 8177, 8352, 8528, 8708, 8889, 9072, 9258, 9445, 9635, 9828, 10022, 10219, 10417,
        10619, 10822, 11028, 11235, 11446, 11658, 11873, 12090, 12309, 12530, 12754, 12980, 13209, 13440, 13673, 13909,
        14146, 14387, 14629, 14874, 15122, 15371, 15623, 15878, 16135, 16394, 16656, 16920, 17187, 17456, 17727, 18001,
        18277, 18556, 18837, 19121, 19407, 19696, 19987, 20281, 20577, 20876, 21177, 21481, 21787, 22096, 22407, 22721,
        23038, 23357, 23678, 24002, 24329, 24658, 24990, 25325, 25662, 26001, 26344, 26688, 27036, 27386, 27739, 28094,
        28452, 28813, 29176, 29542, 29911, 30282, 30656, 31033, 31412, 31794, 32179, 32567, 32957, 33350, 33745, 34143,
        34544, 34948, 35355, 35764, 36176, 36591, 37008, 37429, 37852, 38278, 38706, 39138, 39572, 40009, 40449, 40891,
        41337, 41785, 42236, 42690, 43147, 43606, 44069, 44534, 45002, 45473, 45947, 46423, 46903, 47385, 47871, 48359,
        48850, 49344, 49841, 50341, 50844, 51349, 51858, 52369, 52884, 53401, 53921, 54445, 54971, 55500, 56032, 56567,
        57105, 57646, 58190, 58737, 59287, 59840, 60396, 60955, 61517, 62082, 62650, 63221, 63795, 64372, 64952, 65535)

    function linear_to_srgb(value: Linear16) return Byte
        require none
        ensure  none
```

<!-- R-17-IMAGE-16, normal -->
The table is normative as printed. Each entry is
`round(65 535 · f(v / 255), HalfEven)` with `f(x) = x / 12.92` for
`x <= 0.040 45` and `((x + 0.055) / 1.055) ** 2.4` otherwise (IEC
61966-2-1), computed once in exact decimal arithmetic of 60 digits when
this chapter was written (no entry lies near a tie); Brava code never
evaluates the real power, so `Image` stays usable under
`library_axioms = Refused` (R-14-NOAXIOM-1). `linear_to_srgb(y)` is the
encoded value `v` whose table entry is nearest to `y`, the smaller `v`
on a tie. Both are total integer functions, so they are usable in
kernels.

### 17.44.8 Errors

```brava
    type ImageErrorKind is (TooLarge, BadDimensions)

    group ImageError is Equatable, Formattable
        kind:   ImageErrorKind
        detail: String
    end ImageError

    # The checked way to build an Extent from untrusted numbers.
    function checked_extent(columns: Integral, rows: Integral) return Result(Extent, ImageError)
        require none
        ensure  none
end Image
```

<!-- R-17-IMAGE-17, normal -->
`checked_extent` returns `Err(BadDimensions)` unless both values are in
`1..MAX_SIDE`, and `Err(TooLarge)` when their product exceeds
`MAX_PIXELS`.

### 17.44.9 Performance contract

<!-- R-17-IMAGE-18, normal -->
Costs, for a raster of `n` pixels:

| Operation | Cost |
|---|---|
| `pixel`, `extent`, `width`, `height`, `tile_rgba` | O(1) |
| `from_tiles` | O(n / 4096) |
| `set_pixel`, and `with_pixel` on a binding that is the only holder | O(1) amortised |
| `with_pixel` on a shared raster | O(n / 4096) to copy the tile table, plus one tile (≤ 16 KiB) |
| `map_pixels`, `render`, `to_gray`, flips, rotations | O(n) |
| `filter` | O(n · (2·reach + 1)²) calls of `near` at most |
| `composite` | O(pixels of `above` inside `below`) |
| `resize` | O(source pixels + destination pixels) |

*Realisation.* A raster is stored as tiles of 64 × 64 pixels (16 KiB of
RGBA) behind a counted tile table. Changing a pixel of a shared raster
copies the tile table (one word per tile) and the one tile; the other
tiles stay shared. This makes undo histories and per-frame changes
cheap: a frame that changes a few tiles shares the rest with the
previous frame. The bulk operations are Runtime loops (like
`seq_sort`): row-major loops over tiles with no bounds checks in the
inner loop, vectorised by LLVM, calling the function value once per
pixel. When the function argument is a top-level function named at the
call, the lowerer instantiates the loop for it so the call is direct
and can be inlined. Program code sees tiles only through `tile_rgba`
and `from_tiles`, which move them as they are stored: a frame crosses
to a display host tile by tile without a copy (§17.49).
