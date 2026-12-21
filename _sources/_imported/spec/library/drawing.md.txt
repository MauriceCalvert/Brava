## 17.46 Drawing

<!-- R-17-DRAW-1, normal -->
`Drawing` describes pictures as data: paths filled or stroked with
paint, rasters placed by transforms, and groups with opacity, clipping
and a blend mode. A drawing is an ordinary immutable value; it is built
by pure code, compared, stored, sent on a channel, and turned into a
`Raster` (§17.44) by `rasterize`. The model is the static subset of SVG
1.1, so each item has one obvious SVG form. Every operation is pure and
gives the same result on every target: the rasterizer (§17.46.6 to
§17.46.10) defines its output to the bit.

Text is set in a TrueType font loaded by the package `Fonts`, which
§17.46.12 specifies with `TextItem`, `TextRun`, `measure` and
`outline`: a `TextItem` draws exactly the `FillItem` of its outline.

### 17.46.1 Geometry

```brava
package Drawing is
    use Collections
    use Image
    use Math
    use Memory
    use Si
public

    # Continuous coordinates in pixels: x to the right, y down.
    LIMIT = 1_000_000.0
    # Every point the rasterizer produces from an item -- control
    # points, stroke outlines, arc bulges, picture corners -- lies
    # within ±DEVICE_LIMIT once transformed (R-17-DRAW-8), so its grid
    # coordinate fits 31 bits (R-17-RASTER-2).
    DEVICE_LIMIT = 4_000_000.0
    # The pixel of the plane. Image names its colour value Pixel, and a
    # type and a unit share one namespace (R-02-UNIT-1), so the unit is
    # the Pel (symbol px). A coordinate or a length is a quantity in it:
    # `3.0 * Pel`, and `c / Pel` is its number.
    unit Pel as "px"

    type Coordinate is digits 15 -LIMIT..LIMIT unit Pel
    type Length     is digits 15 0.0..LIMIT unit Pel

    # Not Equatable: digits types have no == (§2). (across and down,
    # not x and y: a field name has more than one letter.)
    group Point is Formattable
        across: Coordinate
        down:   Coordinate
    end Point

    # x' = xx·x + xy·y + dx ;  y' = yx·x + yy·y + dy
    type Factor is digits 15 -1.0e6..1.0e6

    group Transform is Formattable
        xx: Factor = 1.0
        xy: Factor = 0.0
        yx: Factor = 0.0
        yy: Factor = 1.0
        dx: Coordinate = 0.0
        dy: Coordinate = 0.0
    end Transform

    IDENTITY: Transform = Transform()

    type Angle is digits 15 -360.0..360.0 unit Degree   # clockwise (y down)

    function translation(dx: Coordinate, dy: Coordinate) return Transform
        require none
        ensure  none
    function scaling(sx: Factor, sy: Factor) return Transform
        require none
        ensure  none
    function rotation(degrees: Angle) return Transform
        require none
        ensure  none
    function rotation(degrees: Angle, around: Point) return Result(Transform, DrawingError)
        require none
        ensure  none
    # compose(inner, outer): inner applied first, then outer.
    function compose(inner: Transform, outer: Transform) return Result(Transform, DrawingError)
        require none
        ensure  none
    function apply(t: Transform, p: Point) return Result(Point, DrawingError)
        require none
        ensure  none
```

<!-- R-17-DRAW-2, normal -->
**Transforms.** `translation` and `scaling` build the obvious
transforms. `rotation(a)` is `xx = cos a`, `xy = −sin a`, `yx = sin a`,
`yy = cos a`, so a positive angle turns clockwise on screen; it uses the
correctly rounded `sin` and `cos` of `Math` after reducing the angle to
a quadrant, so a multiple of 90° gives exactly 0 and ±1 and a rotation
is the same on every target. An `Angle` is a quantity in `Si.Degree`
(R-02-UNIT-4): `rotation(90.0 * Degree)`; a bare `90.0` is
`E_UNIT_MISSING`, the literal zero excepted. `rotation(a, around)` is `rotation(a)` with
`dx = cx − (xx·cx + xy·cy)` and `dy = cy − (yx·cx + yy·cy)`, so it fixes
the point `around = (cx, cy)`. `compose(inner, outer)` is the transform
that applies `inner` then `outer`; `apply` maps a point. Composition,
application and rotation about a point return `Err(OutOfRange)` when a
result coefficient or coordinate would leave its type's range, instead
of asking every caller to prove it.

### 17.46.2 Paths

```brava
    type Segment is
        (MoveTo(to: Point),
         LineTo(to: Point),
         QuadraticTo(control: Point, to: Point),
         CubicTo(first: Point, second: Point, to: Point),
         ArcTo(radius_x: Length, radius_y: Length, rotation: Angle,
               large: Boolean, sweep: Boolean, to: Point),
         Close)

    MAX_SEGMENTS = 1_048_576
    type SegmentCount is 0..MAX_SEGMENTS

    class Path is Formattable
    public
        function path(pieces: List(Segment)) return Result(Path, DrawingError)
            require none
            ensure  none
        function segments(p: Path) return List(Segment)
            require none
            ensure  none
    private
    end Path

    # Shapes, each a closed path starting at its top-left-most point,
    # clockwise on screen. (span_x, span_y, not width, height: Image
    # exports those names.)
    function rectangle(corner: Point, span_x: Length, span_y: Length) return Result(Path, DrawingError)
        require none
        ensure  none
    function rounded_rectangle(corner: Point, span_x: Length, span_y: Length,
                               radius_x: Length, radius_y: Length) return Result(Path, DrawingError)
        require none
        ensure  none
    function ellipse(centre: Point, radius_x: Length, radius_y: Length) return Result(Path, DrawingError)
        require none
        ensure  none
    function circle(centre: Point, radius: Length) return Result(Path, DrawingError)
        require none
        ensure  none
    function polygon(points: List(Point)) return Result(Path, DrawingError)
        require none
        ensure  none
    function polyline(points: List(Point)) return Result(Path, DrawingError)
        require none
        ensure  none
    function line(start: Point, finish: Point) return Result(Path, DrawingError)
        require none
        ensure  none

    # The path with every point moved by t; each ArcTo becomes its
    # cubics (R-17-RASTER-4), since an arc is not closed under every
    # affine transform.
    function transformed(p: Path, t: Transform) return Result(Path, DrawingError)
        require none
        ensure  none

    # (Not `Box`: Image exports ResampleFilter.Box.)
    group BoundingBox is Formattable
        left:   Coordinate
        top:    Coordinate
        right:  Coordinate
        bottom: Coordinate
    end BoundingBox

    # The smallest box holding every point of the path's curves (not
    # just their control points; arcs as their cubics) and every MoveTo
    # point. NONE for an empty path, or when a side of the box leaves
    # Coordinate (an arc can bulge past LIMIT).
    function bounds(p: Path) return @BoundingBox
        require none
        ensure  none
```

<!-- R-17-DRAW-3, normal -->
**Path grammar.** `path` checks: at most `MAX_SEGMENTS` segments; a
non-empty path starts with `MoveTo`; `Close` is followed only by
`MoveTo` or the end. Anything else is `Err(BadPath)`; the empty list is
a valid (empty) path. A path is a list of subpaths, each from a `MoveTo`
to the next `MoveTo` or the end; `Close` adds a line back to the
subpath's start. A subpath that is a lone `MoveTo` draws nothing.

<!-- R-17-DRAW-4, normal -->
**Arcs** are SVG elliptical arcs (SVG 1.1 §F.6), including its
corrections: an arc whose end point equals its start point is omitted;
a zero radius makes the segment a line; negative radii cannot occur
(`Length`); radii too small for the end points are scaled up uniformly
as §F.6.6 says. The rasterizer converts an arc to cubic Béziers of at
most 90° each (R-17-RASTER-4) whose last point is exactly the arc's end
point.

<!-- R-17-DRAW-5, normal -->
**Shapes.** The exact segments are part of the contract, so a shape is
the same path in every program and every SVG written from it. With
`κ = 0.552 284 749 830 793 4` (the standard quarter-circle factor):

- `rectangle(c, w, h)`: `MoveTo(c)`, `LineTo` the corners `(x+w, y)`,
  `(x+w, y+h)`, `(x, y+h)`, `Close`.
- `ellipse(c, rx, ry)`: `MoveTo` the top point `(cx, cy − ry)`, then
  four `CubicTo` quarter arcs clockwise (right, bottom, left, top), each
  with its control points `κ·rx` or `κ·ry` from the end points along the
  tangents, `Close`. `circle(c, r)` is `ellipse(c, r, r)`.
- `rounded_rectangle(c, w, h, rx, ry)`: the radii are clamped to
  `w / 2` and `h / 2`; when either is then 0 the result is
  `rectangle(c, w, h)`. Otherwise `MoveTo (x+rx, y)`, then for each side
  clockwise a `LineTo` to the side's end (of length 0 when the radius is
  half the side) followed by the corner's `CubicTo` with control points
  `κ·rx` and `κ·ry` from its ends, `Close`: ten segments.
- `polygon(ps)`: `MoveTo` the first point, `LineTo` each next one,
  `Close`; `polyline(ps)` the same without `Close`; an empty list gives
  the empty path. `line(a, b)` is `polyline` of the two points.

Every shape function returns `Err(OutOfRange)` when a point it would
produce leaves `Coordinate`.

### 17.46.3 Paint and strokes

```brava
    type Spread is (Pad, Repeat, Reflect)

    type StopOffset is digits 15 0.0..1.0

    group Stop is Formattable
        offset: StopOffset
        colour: Pixel
    end Stop

    MAX_STOPS = 256

    type Sampling is (NearestSample, BilinearSample)

    type Paint is
        (Solid(colour: Pixel),
         LinearGradient(start: Point, finish: Point, stops: List(Stop), spread: Spread),
         RadialGradient(centre: Point, radius: Length, focus: Point,
                        stops: List(Stop), spread: Spread),
         Pattern(tile: Raster, placement: Transform, sampling: Sampling))

    type FillRule is (NonZero, EvenOdd)

    type MiterLimit is digits 15 1.0..100.0
    type LineJoin is (MiterJoin(limit: MiterLimit), RoundJoin, BevelJoin)
    type LineCap is (ButtCap, RoundCap, SquareCap)

    MAX_DASHES = 64

    group StrokeStyle is Formattable
        width:       Length       = 1.0          # px
        join:        LineJoin     = MiterJoin(limit = 4.0)
        cap:         LineCap      = ButtCap
        dashes:      List(Length) = List()      # on, off, on, off, ...
        dash_offset: Length       = 0.0          # px
    end StrokeStyle

    # The dash pieces one stroke may produce (R-17-DRAW-7).
    MAX_DASH_PIECES = 1_048_576
```

<!-- R-17-DRAW-6, normal -->
**Gradient stops.** A gradient has 1..`MAX_STOPS` stops with
non-decreasing offsets; anything else is `Err(BadPaint)` from `picture`
(§17.46.4). Equal offsets make a hard edge: before the shared offset the
earlier stop's colour applies, from it on the later. Colours between
stops are interpolated in the encoded sRGB values with straight alpha
(SVG 1.1's default), exactly as R-17-RASTER-12 defines.

<!-- R-17-DRAW-7, normal -->
**Dashes.** An odd-length dash list is repeated once to make it even
(SVG's rule). A list with more than `MAX_DASHES` entries as given
(before any repetition), or whose sum is zero, is `Err(BadPaint)`; an
empty list means a solid line. A stroke whose dashing would produce
more than `MAX_DASH_PIECES` pieces is `Err(TooLarge)`: the pieces are
counted, never estimated, so the work of a dashed stroke is bounded.

### 17.46.4 Items and pictures

```brava
    type Opacity is 0..255

    type Item is
        (FillItem(shape: Path, paint: Paint, rule: FillRule),
         StrokeItem(shape: Path, paint: Paint, style: StrokeStyle),
         PictureItem(picture: Raster, placement: Transform, sampling: Sampling),
         TextItem(run: TextRun, paint: Paint),
         GroupItem(items: List(Item), placement: Transform, opacity: Opacity,
                   clip: @Path, clip_rule: FillRule, blend: Image.BlendMode))

    MAX_ITEMS = 1_048_576
    MAX_DEPTH = 64

    # A validated drawing. Its constructor is private: `picture` is the
    # only way to make one, so every Picture satisfies R-17-DRAW-8.
    class Picture is Formattable
    public
        function picture(size: Extent, background: Pixel, items: List(Item))
            return Result(Picture, DrawingError)
            require none
            ensure  none
        function picture_size(p: Picture) return Extent
            require none
            ensure  none
        function picture_background(p: Picture) return Pixel
            require none
            ensure  none
        function picture_items(p: Picture) return List(Item)
            require none
            ensure  none
    private
    end Picture

    type Quality is (Exact, High, Fast, Aliased)

    function rasterize(p: Picture) return Raster       # total
        require none
        ensure  none
    function rasterize(p: Picture, quality: Quality) return Raster       # total
        require none
        ensure  none
        require none
        ensure  none
    function rasterize_onto(base: Raster, items: List(Item)) return Result(Raster, DrawingError)
        require none
        ensure  none
```

<!-- R-17-DRAW-8, normal -->
**Validity.** `picture` returns `Err` when `pixel_count(size)` exceeds
`MAX_PIXELS` (`TooLarge`), the tree has more than `MAX_ITEMS` items in
all (`TooLarge`), groups nest more than `MAX_DEPTH` deep (`TooDeep`), a
paint breaks R-17-DRAW-6 or a stroke R-17-DRAW-7 (`BadPaint`, or
`TooLarge` for the dash pieces), or the layers a rasterization needs
exceed the budget of R-17-RASTER-18 (`TooLarge`). It also returns
`Err(OutOfRange)` when a transform composed from the item's enclosing
placements leaves `Factor` or `Coordinate`; when any point the
rasterizer will produce for an item leaves `±DEVICE_LIMIT` once moved
by the item's full transform: the control points of its paths and of
its arcs' cubics (R-17-RASTER-4), the points of its stroke outline
(R-17-RASTER-10, so width, miter and caps are included), the corners of
a `PictureItem`, and its group's clip; or when the inverse of the full
transform of an item whose paint is not `Solid` (with a `Pattern`, of
its placement composed with that transform) has a coefficient outside
`Factor` or a translation outside `Coordinate` (R-17-RASTER-11). An item
whose transform has determinant 0 draws nothing and needs no inverse.
A `TextItem` is checked exactly as `FillItem(outline(run), paint,
NonZero)` (R-17-FONT-3): when `outline(run)` is an `Err` (a point of the
text leaving `Coordinate`, or more than `MAX_SEGMENTS` segments),
`picture` returns that `Err`; otherwise its outline's points are
checked against `±DEVICE_LIMIT` like a fill's.
The size is checked first; the items are then checked in painter's
order, depth first, and the first failure is returned. Because a
`Picture` exists only through `picture`, `rasterize` is total.
`rasterize_onto` applies the same checks to its items over the base
raster's extent and draws them onto it.

<!-- R-17-DRAW-9, normal -->
**Painter's order.** Items are drawn in list order, each over the
result of the ones before, starting from a raster of `size` filled with
`background`. A `GroupItem` draws its items, in its own coordinate
system (`placement` then the enclosing transforms), onto a transparent
layer; the layer is clipped by `clip` under `clip_rule` (in the group's
coordinates), multiplied by `opacity / 255`, and blended onto what is
below with `blend` (R-17-RASTER-16). A group with opacity 255, no clip
and `SourceOver` draws the same pixels as its items drawn directly, by
definition (R-17-RASTER-17).

### 17.46.5 Errors, hit testing and display

```brava
    type DrawingErrorKind is (OutOfRange, BadPath, BadPaint, TooLarge, TooDeep)

    group DrawingError is Equatable, Formattable
        kind:   DrawingErrorKind
        detail: String
    end DrawingError

    function covers(p: Path, at: Point, rule: FillRule) return Boolean
        require none
        ensure  none
end Drawing
```

<!-- R-17-DRAW-10, normal -->
**Hit testing.** `covers(p, at, rule)` is TRUE when the point,
quantised as the rasterizer quantises (R-17-RASTER-2), is inside the
path's filled polygons (R-17-RASTER-7) under the fill rule, by the
sample rule of R-17-RASTER-8. So a hit test agrees exactly with what is
drawn: a point whose pixel is fully covered is inside, and the boundary
is decided by the same arithmetic. A path some point of which cannot be
quantised (an arc bulging past `DEVICE_LIMIT`) covers no point.

<!-- R-17-DRAW-11, normal -->
**Display.** `to_string` of a `Path` is `Path(segments = n)` and of a
`Picture` is `Picture(width = w, height = h, items = n)` (the items of
the top level). Neither prints the contents: a path or a picture can
hold millions of numbers, and a log line holding one is a defect, not a
convenience. `segments` and `picture_items` give the contents.

### 17.46.6 The rasterizer

<!-- R-17-RASTER-1, normal -->
`rasterize` turns a `Picture` into a `Raster`. This section and the
next four define its result: exactly for geometry, coverage and
compositing, and within 1 per channel of a reference for a gradient's
colour (R-17-RASTER-12). Every step is either Brava's own deterministic
floating point (strict IEEE, correctly rounded maths, §2) or exact
integer arithmetic, so the same picture gives the same bytes on every
target. Anti-aliasing is part of the contract,
not a quality left to the implementation; a snapshot test of a drawing
compares bytes. The program chooses how finely coverage is sampled with
a `Quality` (R-17-RASTER-8); each level is exact and deterministic in
its own right. `rasterize(p)` is `rasterize(p, Exact)`.
`rasterize_onto(base, items)` gives exactly what `rasterize` gives at
`Exact` for a picture whose background raster is `base`.

The pipeline for one item:

```text
 item geometry --transform--> device space --quantise--> 1/256-pixel grid
   --flatten curves--> edges --(stroke: expand)--> closed polygons
   --count samples--> coverage per pixel --paint--> source pixels
   --blend--> layer
```

<!-- R-17-RASTER-2, normal -->
**Quantisation.** Device space is the picture's pixel plane.
A device-space point `(x, y)` becomes the grid point
`(X, Y) = (round(x · 256, HalfEven), round(y · 256, HalfEven))`. One
pixel is 256 × 256 grid units; pixel `(c, r)` spans
`X` in `[(c − 1)·256, c·256]` and `Y` likewise. Every point the
rasterizer produces lies within `±DEVICE_LIMIT` = ±4·10^6 pixels
(R-17-DRAW-8), so `|X|, |Y| <= 1.024 · 10^9 < 2^30`; a difference of two
coordinates is below 2^31 and every cross product below is below 2^62,
inside 64-bit signed integers.

<!-- R-17-RASTER-3, normal -->
**Transforms** are applied to points in floating point (`Factor` and
`Coordinate` arithmetic), before quantisation. The full transform of an
item is the product of the enclosing groups' placements, innermost
applied first. No point can leave its range at render time: `picture`
rejected every item for which one would (R-17-DRAW-8).

### 17.46.7 Flattening curves

Curves are flattened after their control points are transformed and
quantised. Write `‖V‖ = max(|V.X|, |V.Y|)` for a grid vector.

<!-- R-17-RASTER-4, normal -->
**Arcs** become cubics first, in user space and floating point: the
SVG 1.1 §F.6.5 conversion to centre parameterisation gives the centre,
radii, start angle `θ` and sweep `Δθ`; the arc is split into
`k = max(1, ⌈|Δθ| / 90°⌉)` equal parts, each a cubic with the standard
control-point factor `4/3 · tan(Δθ / (4k))`. The last cubic ends exactly
at the arc's end point. The cubics are then transformed and quantised
like any other.

<!-- R-17-RASTER-5, normal -->
**Quadratic** `P0, P1, P2` (grid points): `D = ‖P0 − 2·P1 + P2‖`;
`n = min(1024, max(1, ⌈√⌈D / 64⌉⌉))`. The curve becomes `n` lines
through the points
`P(k) = round(((n − k)²·P0 + 2·k·(n − k)·P1 + k²·P2) / n², HalfEven)`
for `k = 0..n`, each coordinate an exact rational rounded once. (The
chord error of `n` equal steps is at most `D / (4n²)` grid units per
coordinate, so with these `n` it is at most 16 units, 1/16 pixel,
whenever `n < 1024`.)

<!-- R-17-RASTER-6, normal -->
**Cubic** `P0..P3`: `D = max(‖P0 − 2·P1 + P2‖, ‖P1 − 2·P2 + P3‖)`;
`n = min(1024, max(1, ⌈√⌈3·D / 64⌉⌉))` (chord error at most
`3D / (4n²)` units, so again 1/16 pixel); points
`P(k) = round(((n−k)³·P0 + 3·k·(n−k)²·P1 + 3·k²·(n−k)·P2 + k³·P3) / n³, HalfEven)`.

`⌈√m⌉` is the least integer whose square is at least `m`: an exact
integer function, never a floating-point square root.

<!-- R-17-RASTER-7, normal -->
**Edges.** After flattening, a subpath is a sequence of grid points. A
filled subpath is closed implicitly (its last point joined to its
first). Each pair of consecutive distinct points is an edge with a
direction; an edge with equal end points is dropped. Horizontal edges
are kept (they never count, R-17-RASTER-8).

### 17.46.8 Coverage: counted, not estimated

<!-- R-17-RASTER-8, normal -->
**Sample points.** Each pixel has `n × n` sample points, where `n` is
16 for `Exact`, 8 for `High`, 4 for `Fast` and 1 for `Aliased`: a
lattice of pitch `p = 256 / n` grid units at offsets `p·i + p/2` and
`p·j + p/2` (`i, j` in `0..n − 1`) from the pixel's top-left corner, so
every sample lies on the grid and every test below stays exact.
`Exact` is the reference; `High` is for interactive display (its
difference from `Exact` is not visible at normal viewing), `Fast` for
animation and previews (shallow edges show coarser steps), `Aliased`
for pixel art and masks (one sample at the pixel centre, no
anti-aliasing). Coverage work is proportional to `n` sample rows per
pixel row. A sample `(SX, SY)` is **inside** a set of edges under
a fill rule when its winding number `w` is non-zero (`NonZero`) or odd
(`EvenOdd`), where `w` is the sum over edges of:

- `+1` for an edge going down (`Y0 < Y1`) with `Y0 <= SY < Y1`,
- `−1` for an edge going up (`Y1 < Y0`) with `Y1 <= SY < Y0`,

counted only when the edge passes strictly to the right of the sample:
`(X1 − X0)·(SY − Y0) − (SX − X0)·(Y1 − Y0)` has the sign of
`(Y1 − Y0)` and is not zero. These are exact integer tests: the
half-open rule for `Y` decides vertices, the strict rule for `X`
decides a sample that lies exactly on an edge (it is inside only when
the edges strictly to its right make it so).

<!-- R-17-RASTER-9, normal -->
**Coverage** of a pixel by a shape is `c = k · 256 / n²` in `0..256`,
where `k` is the number of its samples inside (so at `Exact`, `c` is
the count itself). A fill's coverage uses its fill rule; a stroke and a
picture use `NonZero`; a clip uses the group's `clip_rule`.

### 17.46.9 Strokes

<!-- R-17-RASTER-10, normal -->
A stroke is turned into polygons and filled `NonZero`. Each polygon
below is emitted with positive orientation (winding `+1` inside), so
overlapping parts form their union; a polygon of zero area is dropped.
The construction runs in user space in floating point, then the
polygons are transformed and quantised like any path; so a non-uniform
transform stretches the pen, as in SVG. With `w` the width and
`h = w / 2`:

1. **Flatten** the user-space path. Arcs first become cubics
   (R-17-RASTER-4). For each curve, `n` is computed by R-17-RASTER-5 or
   R-17-RASTER-6 from the grid images of its control points under the
   item's full transform (so the flattening is fine enough on screen);
   the points `P(k)` are then evaluated in user space, in floating
   point, by the same Bernstein formulas without rounding to the grid,
   and `P(n)` is the curve's end point exactly. Consecutive equal
   points are merged (a segment has length 0 when
   `dx² + dy² <= 0`); a closed subpath whose last point equals its
   first drops the last.
2. **Dash** (when `dashes` is not empty): walk each subpath by arc
   length (lengths from Brava's correctly rounded `sqrt`), starting
   `dash_offset` into the pattern (reduced modulo the pattern's sum);
   keep the "on" pieces as open subpaths. A closed subpath's pieces do
   not join across its start. A piece of length 0 is a zero-length
   subpath (step 5).
3. **Segments:** each line segment of length `L > 0` gives the
   rectangle of its two ends offset by `h` on either side.
4. **Joins**, at each vertex where two segments of a subpath meet (and
   at the start of a closed subpath), with `u1`, `u2` the unit
   directions of the segments and the turn on the outer side:
   - `BevelJoin`: the triangle of the vertex and the two offset ends;
   - `MiterJoin(limit)`: when `limit · √((1 + u1·u2) / 2) >= 1` (that is
     `1 / sin(φ / 2) <= limit`, φ the angle between the segments), the
     quadrilateral of the vertex, the two offset ends and the miter
     point `v + h·(n1 + n2) / (1 + u1·u2)` (`n1`, `n2` the outer unit
     normals); else the bevel;
   - `RoundJoin`: the circular sector of radius `h` between the
     offset ends, as an arc turned into cubics (R-17-RASTER-4) and
     flattened by step 1.
5. **Caps**, at both ends of each open subpath: `ButtCap` none;
   `SquareCap` the rectangle extending the end by `h`; `RoundCap` the
   half-disc of radius `h`, flattened like a round join. A subpath
   of zero length that has segments, with a round or square cap, is a
   disc of radius `h` (a full arc from its top point), or a square of
   side `w` with sides parallel to the user-space axes, centred on its
   point; with a butt cap it draws nothing. A lone `MoveTo` draws
   nothing (R-17-DRAW-3).

A width of 0 draws nothing.

### 17.46.10 Paint and compositing

<!-- R-17-RASTER-11, normal -->
**Where paint is evaluated.** Paint is evaluated once per pixel, at the
pixel centre `(c − 0.5, r − 0.5)` in device space, mapped into the
paint's coordinates by the inverse of the item's full transform
(`Factor` and `Coordinate` floating point; for a `Pattern`, of its
placement composed with that transform). An item whose transform has
determinant 0 covers no sample (its geometry collapses to a line), so
it draws nothing; `picture` rejected every item with a non-`Solid`
paint whose inverse leaves `Factor` or `Coordinate` (R-17-DRAW-8).

<!-- R-17-RASTER-12, normal -->
**Gradients.** The gradient parameter `t` at the mapped point `p` is
- linear: `t = ((p − start) · (finish − start)) / |finish − start|²`
  (an item with `start = finish` paints its last stop's colour);
- radial: the SVG 1.1 §13.2.3 focal formula, `t = |p − f| / |q − f|`
  with `q` the point where the ray from the focus `f` through `p` meets
  the circle. With `a = f − centre`, `d = p − f` and
  `s = radius² − |a|²`, this is `t = |d|² / (√((a·d)² + |d|²·s) − a·d)`
  (`t = 0` at `p = f`). A focus that is not strictly inside the circle is
  first moved, along the line from the centre, to distance
  `radius · (1 − 2^−10)` from the centre, so `t` is defined everywhere.
  A radius of 0 paints the last stop's colour.

`t` is first clamped to `±2^53` (where the spreads below are exact),
then turned into an exact integer `T = round(spread(t) · 65 536,
HalfEven)` in `0..65_536`, where `spread` maps `t` into `[0, 1]`: `Pad`
clamps, `Repeat` takes the fractional part `t − ⌊t⌋`, `Reflect` takes
`1 − |1 − (t mod 2)|`. Stop offsets become `O = round(offset · 65 536,
HalfEven)`. With `T` below the first stop or above the last, that stop's
colour applies. Otherwise, with `(O0, C0)` the last stop whose
`O0 <= T` and `(O1, C1)` the stop after it (so `O0 <= T < O1`), each
channel (alpha included) is
`round((C0·(O1 − T) + C1·(T − O0)) / (O1 − O0), HalfEven)`. Equal
offsets thus follow R-17-DRAW-6.

**Tolerance.** These formulas are the reference. A pixel's gradient
colour, before coverage and blending, differs from the reference
colour by at most 1 in each channel, alpha included: below what a
viewer can see, and enough for an implementation to evaluate `t`
incrementally along a span of pixels and to look colours up in a
table instead of recomputing both per pixel. The result is still
deterministic (R-17-RASTER-1): Core fixes that evaluation.

<!-- R-17-RASTER-13, normal -->
**Patterns.** The mapped point is reduced modulo the tile's width and
height (Euclidean remainder, so the pattern repeats in every
direction). `NearestSample` takes the tile pixel containing it (a point
on a pixel boundary belongs to the pixel to its right or below).
`BilinearSample` takes the four tile pixels whose centres surround it
(wrapping) with weights `(256 − fx)·(256 − fy)`, `fx·(256 − fy)`,
`(256 − fx)·fy`, `fx·fy`, where `fx = round(frac · 256, HalfEven)` and
`frac` is the offset of the point from the centre to its left (likewise
`fy` from the centre above); alpha is the weighted mean of alphas and
each colour the alpha-weighted mean, rounded `HalfEven` (as `Box`,
R-17-IMAGE-13); a result of alpha 0 is `TRANSPARENT`.

<!-- R-17-RASTER-14, normal -->
**Pictures.** A `PictureItem(raster, placement, sampling)` is drawn as
the fill (`NonZero`) of the raster's rectangle `[0, W] × [0, H]` under
`placement` and the enclosing transforms, painted by sampling the
raster as a pattern, except that a sample outside the raster clamps to
its nearest edge pixel instead of wrapping. An axis-aligned, unscaled
placement with integer offsets therefore copies pixels exactly.

<!-- R-17-RASTER-15, normal -->
**Item over layer.** For each pixel with coverage `c > 0`, the source
pixel is the paint colour with alpha `round(alpha · c / 256, HalfEven)`;
it is blended onto the layer with `SourceOver` (R-17-IMAGE-10). Pixels
with coverage 0 are not touched. Only pixels within the bounding box of
the item's grid points can have coverage.

<!-- R-17-RASTER-16, normal -->
**Groups.** A `GroupItem` draws its items onto a new transparent layer
covering the pixels of the group's device bounding box (the box of all
grid points its items produce, cut to the enclosing layer); pixels
outside it are transparent. Then each layer pixel's alpha is replaced
by `round(alpha · cclip / 256, HalfEven)` where `cclip` is the clip
path's coverage of that pixel (under `clip_rule` and the group's full
transform; 256 when there is no clip), then by
`round(alpha · opacity / 255, HalfEven)`; a pixel whose alpha becomes 0
becomes `TRANSPARENT`. Finally the layer is blended onto the enclosing
layer, pixel by pixel, with the group's `blend` mode (R-17-IMAGE-10).
`SourceOver`, `DestinationOut` and `Multiply` leave a pixel below a
`TRANSPARENT` one as it is, so only the box is blended; `Source` and
`DestinationIn` make every pixel of the enclosing layer outside the box
`TRANSPARENT`.

<!-- R-17-RASTER-17, normal -->
**Plain groups are not layers.** A group with `opacity` 255, no clip
and `blend` `SourceOver` is drawn by drawing its items directly onto the
enclosing layer, with its placement composed into their transforms.
(Drawing it through a layer would round twice and could differ in the
last bit.)

### 17.46.11 Cost

<!-- R-17-RASTER-18, normal -->
`rasterize` takes time proportional to the total number of edges times
the sample rows they span, plus the pixels inside the items' bounding
boxes, plus the pixels of every layer, plus, for each `Source` or
`DestinationIn` group, the pixels of its enclosing layer. Its memory is
the picture plus the layers open at once, along one chain of nested
non-plain groups. **Layer budget:** `picture` computes, for every chain
of nested non-plain groups, the sum of their layers' pixel counts, and
rejects the picture (`TooLarge`) when any chain's sum exceeds
`MAX_PIXELS`; it also rejects it when the sum over all non-plain groups
of their layers' pixel counts exceeds `16 · MAX_PIXELS`, a `Source` or
`DestinationIn` group counting the whole picture's pixels (a bound of
its enclosing layer). So rasterizing any `Picture` holds at most twice
the largest raster in memory and touches a bounded number of pixels.

*Realisation.* Coverage is computed scanline by scanline: for each of
a pixel row's 16 sample rows, the crossing edges (kept in an active
list sorted by their first sample row) give their exact `X` crossing
as `⌈(ΔX·(SY − Y0) + (X0 − 8)·ΔY) / (16·ΔY)⌉` sample columns, are
sorted, and are turned into spans of inside samples; the 16 rows' spans
are accumulated into per-pixel counts through a difference array. This
is exact (it computes precisely the counts of R-17-RASTER-8) and costs
`O(edges · sample rows + pixels)`. Pixel rows outside an item's box are
skipped. The canvas is one flat row-major RGBA byte list, built once
into a `Raster` by `Image.from_rgba`; the loops over it are flat and
call-free in their innermost parts, with a fast path for opaque
sources. A picture of 1000 × 1000 pixels with 600 anti-aliased filled
and stroked circles renders in about a third of a second.

### 17.46.12 Text and fonts

`Fonts` is its own package, used by `Drawing`: a `Font` is a value
loaded from the bytes of a TrueType file.

```brava
package Fonts is
    use Collections
    use Discrete
    use Math
    use Memory
public

    MAX_FONT_BYTES      = 33_554_432
    MAX_GLYPHS          = 65_535
    MAX_GLYPH_POINTS    = 65_535    # points of one glyph, composites expanded
    MAX_COMPOSITE_DEPTH = 8

    type UnitsPerEm     is 16..16_384
    type GlyphId        is 0..MAX_GLYPHS - 1
    type GlyphTotal     is 1..MAX_GLYPHS
    type FontUnit       is -32_768..32_767
    type Advance        is 0..65_535
    type PointCount     is 0..MAX_GLYPH_POINTS
    type FontCoordinate is digits 15 -1.0e12..1.0e12

    type FontErrorKind is (Unrecognised, Truncated, Malformed, Unsupported, TooLarge)

    group FontError is Equatable, Formattable
        kind:   FontErrorKind
        detail: String
    end FontError

    # One point of a glyph outline, in font units, y up.
    group GlyphPoint is Formattable
        across:   FontCoordinate
        up:       FontCoordinate
        on_curve: Boolean
    end GlyphPoint

    # contour_ends[k] is the 1-based index in `points` of the last
    # point of contour k.
    group GlyphOutline is Formattable
        points:       List(GlyphPoint)
        contour_ends: List(PointCount)
    end GlyphOutline

    class Font is Formattable
    public
        function load(bytes: List(Byte)) return Result(Font, FontError)
            require none
            ensure  none
        function family_name(f: Font) return String
            require none
            ensure  none
        function units_per_em(f: Font) return UnitsPerEm
            require none
            ensure  none
        function glyph_count(f: Font) return GlyphTotal
            require none
            ensure  none
        function ascender_of(f: Font) return FontUnit
            require none
            ensure  none
        function descender_of(f: Font) return FontUnit
            require none
            ensure  none
        function glyph_of(f: Font, code: CodePoint) return GlyphId
            require none
            ensure  none
        function advance_of(f: Font, glyph: GlyphId) return Advance
            require none
            ensure  none
        function kerning_of(f: Font, left: GlyphId, right: GlyphId) return FontUnit
            require none
            ensure  none
        function glyph_outline(f: Font, glyph: GlyphId) return GlyphOutline
            require none
            ensure  none
    private
    end Font
end Fonts
```

The glyph-level queries (`glyph_count` to `glyph_outline`) are public
because `Drawing`, another package, lays text out with them; they are
the font facts R-17-FONT-2 and R-17-FONT-3 name, so a program can also
build its own layout from them. A glyph id at or above `glyph_count`
answers as glyph 0 in `advance_of` and `glyph_outline`. `to_string` of
a `Font` is `Font(family = …, units_per_em = …, glyphs = …)` and never
prints its tables.

In package `Drawing`:

```brava
    type FontSize is digits 15 0.0..10_000.0 unit Pel

    group TextRun is Formattable
        font:     Fonts.Font
        size:     FontSize          # pixels per em
        baseline: Point             # start of the baseline
        content:  String
    end TextRun

    group TextMetrics is Formattable
        advance: Coordinate         # signed: kerning can make it negative
        ascent:  Length
        descent: Length
    end TextMetrics

    function measure(run: TextRun) return Result(TextMetrics, DrawingError)
        require none
        ensure  none
    function outline(run: TextRun) return Result(Path, DrawingError)
        require none
        ensure  none
```

<!-- R-17-FONT-1, normal -->
**Accepted fonts.** `load` reads its input as hostile (R-00-INPUT-1):
any bytes give a `Font` or an `Err`, never a panic, and its work and
memory are proportional to the file. It accepts TrueType outline fonts
(`sfnt` version `0x0001_0000` or `true`) with the tables `head`, `hhea`,
`maxp`, `hmtx`, `cmap`, `loca` and `glyf`; `kern` and `name` are read
when present; every other table is ignored. The checks, in order:

- a file longer than `MAX_FONT_BYTES` is `Err(TooLarge)`, before any
  byte is read;
- `OTTO` (OpenType with CFF outlines), `ttcf` (a collection), `wOFF` and
  `wOF2` are `Err(Unsupported)`, as is a file with `CFF ` or `CFF2` and
  no `glyf`; any other version is `Err(Unrecognised)`;
- input ending inside the header or the table directory, or a table
  extending past the end of the file, is `Err(Truncated)`;
- the rest is `Err(Malformed)`: a table tag listed twice; a required
  table missing; `head` shorter than 54 bytes, with a magic number other
  than `0x5F0F3CF5`, `unitsPerEm` outside `16..16384` or
  `indexToLocFormat` other than 0 and 1; `numGlyphs` 0; `numberOfHMetrics`
  outside `1..numGlyphs` or `hmtx` too short for it; `loca` too short or
  its offsets decreasing or passing the end of `glyf`; a glyph whose
  header, contour ends, instructions, flags (with repeats) or
  coordinates pass its `loca` extent, whose contour ends do not
  increase, whose points exceed `MAX_GLYPH_POINTS`, or whose
  coordinates leave `-32768..32767`; a `numberOfContours` below -1; a
  composite naming a glyph id at or above `numGlyphs`; a cmap, kern or
  name structure passing its table, or the inconsistencies of
  R-17-FONT-2 and below.

**Composites.** Each component is placed by its offset and its optional
scale, x and y scales or 2 × 2 matrix (2.14 fixed point): `x' = a·x +
c·y + e`, `y' = b·x + d·y + f`. The offset is not scaled unless
`SCALED_COMPONENT_OFFSET` is set and `UNSCALED_COMPONENT_OFFSET` is not.
A component positioned by matching points (`ARGS_ARE_XY_VALUES` clear)
is `Err(Unsupported)`: point matching is rare, and rejecting it keeps
expansion a pure placement. A composite nested deeper than
`MAX_COMPOSITE_DEPTH` (a composite of simple glyphs has depth 1),
referring to itself directly or through other composites, or whose
expansion has more than `MAX_GLYPH_POINTS` points (counting every
component each time it is used) is `Err(Malformed)`; the depth and
point count are computed per glyph with each component's computed
once, so the work of `load` stays proportional to the file. `load`
validates every glyph once, so later use of a font fails only by range
(`measure` and `outline` return `Err(OutOfRange)` when a result leaves
`Coordinate`). Table checksums and hinting instructions are not read.

**Family name.** `family_name` is name ID 1 of the `name` table: the
first record with platform 3, encoding 1 and language `0x0409`
(Windows, Unicode BMP, US English), else the first (3, 1) record, else
the first Unicode-platform (0) record, else the first Macintosh Roman
(1, 0) record; `""` when there is none or no `name` table. UTF-16BE is
decoded with an unpaired surrogate as U+FFFD (an odd length is
`Err(Malformed)`); Mac Roman bytes above 127 become U+FFFD. Every
record's string must lie inside the table (`Err(Malformed)`).

<!-- R-17-FONT-2, normal -->
**Text layout is deliberately simple and fully specified.** Each code
point maps through `cmap` to a glyph. The subtable used is the first, in
record order, of format 4 or 12 among the Unicode platform's records
(platform 0, any encoding but 5), else the first among Windows (3, 1)
and (3, 10) records; a font with neither is `Err(Unsupported)` at
`load`. Format 4 segments must be sorted and disjoint, format 12 groups
sorted, disjoint and within U+10FFFF, and every mapped glyph id below
`numGlyphs` (`Err(Malformed)` otherwise). An unmapped code point uses
glyph 0. Glyphs are placed left to right on the baseline, each advanced
by its `hmtx` advance plus the `kern` value for the pair it starts with
the next glyph, scaled by `size / units_per_em`. The `kern` table must
have version 0 (`Err(Unsupported)` otherwise); its first subtable of
format 0 with horizontal, non-minimum, non-cross-stream coverage is
used and the others are skipped; its pairs must be in strictly
ascending order of (left, right) and name glyph ids below `numGlyphs`
(`Err(Malformed)`). There is no hinting, no ligature, no contextual or
bidirectional shaping, no combining-mark positioning and no line
breaking (a `LineFeed` maps like any code point, usually to glyph 0).
This is enough for Latin, Greek and Cyrillic labels; programs needing
complex scripts are out of scope.

`measure(run)` gives `advance` = `(p · size) / units_per_em`, where `p`
is the sum in font units of every glyph's advance and kern value;
`ascent` = `(max(ascender, 0) · size) / units_per_em` and `descent` =
`(max(−descender, 0) · size) / units_per_em` from `hhea`, whatever the
content. It is `Err(OutOfRange)` when one of the three leaves its type.

<!-- R-17-FONT-3, normal -->
**Glyph outlines.** A glyph's quadratic contours become `MoveTo`,
`LineTo` and `QuadraticTo` segments, each contour ending with `Close`.
A contour starts at its first point when that is on the curve, else at
its last point when that is (which is then not visited again), else at
the midpoint of the two. The points are then visited in order: an
on-curve point is a `LineTo`, or ends a `QuadraticTo` whose control is
the pending off-curve point; two consecutive off-curve points imply the
on-curve midpoint between them, as TrueType defines; a pending
off-curve point at the end gives a `QuadraticTo` back to the start. A
contour of fewer than two points is skipped. Midpoints are taken in
font units. A point `(x, y)` in font units of a glyph whose pen position
is `p` font units becomes

    across = baseline.across + ((p + x) · size) / units_per_em
    down   = baseline.down − (y · size) / units_per_em

in binary64, in that order, so the outline is the same on every target.
`outline(run)` is the path of all the glyphs in order; it is
`Err(OutOfRange)` when a point leaves `Coordinate` and `Err(TooLarge)`
when it would have more than `MAX_SEGMENTS` segments (the work stops
there). A `TextItem` draws exactly the pixels of `FillItem(outline(run),
paint, NonZero)`, and `picture` checks it as that item (R-17-DRAW-8).

*Realisation.* `load` decodes every simple glyph once into flat lists
of points, flags and contour ends and every composite into a list of
placed components; `glyph_outline` expands a composite by walking its
components with their placements composed. The `cmap` subtable is
turned into sorted ranges of consecutive code points and glyphs,
searched by bisection, and the kern pairs into a sorted list of keys.
Loading a 2 MB font of 12 000 glyphs takes about 45 ms; laying out
9 000 glyphs about 50 ms.
