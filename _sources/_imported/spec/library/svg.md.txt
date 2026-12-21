## 17.47 Svg

<!-- R-17-SVG-1, normal -->
`Svg` converts between `Drawing.Picture` (§17.46) and SVG 1.1 text. It
is pure and built on `Xml` (§17.24). Writing covers the whole drawing
model. Reading accepts a stated static subset of SVG: enough for icons,
for diagrams and for the output of common editors once flattened. It
rejects the rest with a precise error instead of guessing. `read`
treats its text as hostile input (R-00-INPUT): any text gives a
`Picture` or an `Err`, never a panic. The work and memory of a call
are bounded by the length of the text and by the limits, and are
linear in them.

```brava
package Svg is
    use Collections
    use Drawing
    use Fonts
    use Image
    use ImageCodec
    use Base64
    use Xml
public

    type TextOutput is (TextAsOutlines, TextAsSvgText)
    type BlendOutput is (RejectUnrepresentable, RasterizeUnrepresentable)

    group WriteOptions is Equatable, Formattable
        text:  TextOutput  = TextAsOutlines
        blend: BlendOutput = RejectUnrepresentable
    end WriteOptions

    type SvgErrorKind is
        (NotSvg, XmlError, Unsupported, Malformed, ExternalReference,
         TooLarge, Unrepresentable, EmbeddedImage)

    group SvgError is Equatable, Formattable
        kind:    SvgErrorKind
        element: String          # local name of the element at fault, or ""
        detail:  String          # fixed English text naming the rule
    end SvgError

    function write(p: Picture, options: WriteOptions) return Result(String, SvgError)
        require none
        ensure  none

    type ElementTotal is 1..Drawing.MAX_ITEMS

    group ReadLimits is Equatable, Formattable
        elements: ElementTotal     = 1_048_576          # = Drawing.MAX_ITEMS
        pixels:   Image.PixelTotal = Image.MAX_PIXELS   # all embedded images together
    end ReadLimits

    # `size` is the extent to render at; the document's viewBox (or
    # width and height) is fitted into it (R-17-SVG-8).
    function read(text: String, size: Extent, limits: ReadLimits) return Result(Picture, SvgError)
        require none
        ensure  none
end Svg
```

The element count type is `ElementTotal`, not `ElementCount`, because
`Collections` exports `ElementCount` and a name imported from two
packages is ambiguous (R-12-COLL-2). `Base64`, `ImageCodec` and `Xml`
also export overlapping names (`decode`, `encode`). The body of `Svg`
calls them qualified (`Base64.decode`).

An `SvgError`'s `detail` is fixed English text that names the rule
broken. It never quotes the input, so a hostile document cannot put
its own text into a diagnostic.

### 17.47.1 Writing

<!-- R-17-SVG-2, normal -->
**Document.** `write` produces one `<svg>` element in the SVG namespace.
It carries `xmlns:xlink`, `version="1.1"`, and `width` and `height`
equal to the picture's extent in pixels. Its `viewBox` is `"0 0 W H"`.
An XML declaration naming UTF-8 comes first. A background with
alpha > 0 is a first `<rect>` covering the view box. A background with
alpha 0 is not written: it paints nothing. A `<defs>` element holds
every definition, before the items. The items follow in painter's
order (R-17-DRAW-9). Each item, stop and definition starts a new line.

Definitions get the ids `p1`, `p2`, …, in the order the writer first
needs them. Each use gets its own definition: two equal gradients make
two `<linearGradient>` elements. So the output is a function of the
picture and the options alone.

<!-- R-17-SVG-3, normal -->
**Mapping.**

| Item | SVG |
|---|---|
| `FillItem` | `<path d=… fill=… fill-rule="nonzero"/"evenodd" stroke="none">` |
| `StrokeItem` | `<path d=… fill="none" stroke=… stroke-width stroke-linejoin stroke-miterlimit stroke-linecap>`, plus `stroke-dasharray stroke-dashoffset` when dashed; `stroke-miterlimit` only for `MiterJoin` |
| `PictureItem` | `<image width height transform image-rendering xlink:href="data:image/png;base64,…">`; `NearestSample` → `image-rendering="optimizeSpeed"`, `BilinearSample` → `"optimizeQuality"` |
| `TextItem` | `TextAsOutlines`: a `<path d=… fill=… fill-rule="nonzero" stroke="none">` of `outline(run)` (§17.46.12); `TextAsSvgText`: `<text xml:space="preserve" x y font-family font-size fill=…>`, whose content is the run's text, laid out by the viewer |
| `GroupItem` | `<g transform opacity clip-path>`; the `<clipPath clipPathUnits="userSpaceOnUse">` holds one `<path d clip-rule>`; `Multiply` → `style="mix-blend-mode:multiply"` |
| `Solid` paint | `#rrggbb`, plus `fill-opacity` or `stroke-opacity` when alpha < 255 |
| gradients | `<linearGradient>` or `<radialGradient>` with `gradientUnits="userSpaceOnUse"`, `spreadMethod` and `<stop offset stop-color stop-opacity>` |
| `Pattern` | `<pattern patternUnits="userSpaceOnUse" width height patternTransform>` holding one `<image width height image-rendering xlink:href>` of the tile |

A `transform` (or `patternTransform`) is `matrix(xx yx xy yy dx dy)`.
It is left out for the identity. An opacity `k` (alpha, or a group's
opacity) is written as `k / 255`. Path data uses absolute commands only
(`M L Q C A Z`). Every number is written in Brava's shortest round-trip
form (`f"{x}"`, R-17-FMT), for example `1.0`, `0.1` or `1.5e-7`. That
form is valid SVG number syntax, and reading it back gives the same
float.

An embedded raster is the PNG `ImageCodec.encode_png(r, PngOptions())`
in standard Base64. PNG is lossless, so the raster reads back
unchanged.

Under `TextAsSvgText` the font family and the text are escaped (`&amp;`
`&lt;` `&gt;` `&quot;`). A code point that XML 1.0 cannot hold makes
`write` return `Err(Unrepresentable, "text")`. Those code points are
the controls below U+0020 other than tab, line feed and carriage
return, the surrogates, U+FFFE and U+FFFF. A `TextItem` whose outline
fails makes `write` return `Err(Unrepresentable, "path")`. That cannot
happen for an item of a valid picture (R-17-DRAW-8).

<!-- R-17-SVG-4, normal -->
**Unrepresentable blends.** SVG 1.1 has no `Source`, `DestinationIn` or
`DestinationOut` compositing for groups. A picture with such a group,
at any depth, is `Err(Unrepresentable, "g")` under
`RejectUnrepresentable`.

Under `RasterizeUnrepresentable`, let *k* be the last top-level item
that is, or contains, such a group. The writer rasterizes the picture
made of the background and items 1..*k*, exactly as `rasterize` would
draw them. It writes that layer as a first `<image>` covering the view
box with `image-rendering="optimizeSpeed"`, and writes no background
`<rect>`. Items *k*+1 onwards follow as vectors. The output is then
exact, but the part up to *k* is no longer vector.

### 17.47.2 Reading

<!-- R-17-SVG-5, normal -->
**Security and bounds.**

- **No fetching.** `read` never fetches anything.
  - A paint or `clip-path` reference is `url(#id)`, an element of the
    same document.
  - A gradient's `href` or `xlink:href` is `#id`.
  - An `<image>` `href` is a `data:` URI. Its prefix is exactly
    `data:image/png;base64,` or `data:image/jpeg;base64,`. White space
    in the payload is ignored.
  - Any other reference, to an image, paint server or clip path, is
    `Err(ExternalReference)`. A paint or `clip-path` value that is not
    `url(…)` at all, and a fragment naming no element (or an element
    of the wrong kind), are `Err(Malformed)`.
  - An element with both `href` and `xlink:href` is `Err(Malformed)`.
  - An `xlink:href` on an element that takes no reference is
    `Err(Unsupported)`.
- **No DTDs or processing instructions.** These are `Err(Unsupported)`:
  - a DTD (`<!DOCTYPE`)
  - a declaration (`<!ENTITY`, `<!ELEMENT`, `<!ATTLIST`)
  - a processing instruction other than an XML declaration that starts
    the text (`<?xml` followed by white space)

  The check is lexical and runs before `Xml` sees the text. So such
  markup is refused even inside a comment or a CDATA section. The
  reason is that `Xml` skips DTDs silently, and `Svg` refuses
  documents whose meaning a DTD could change.
- **Well-formed XML.** A document that `Xml.parse` reports any error
  for is `Err(XmlError)` with a fixed detail. That includes nesting
  deeper than `Xml.MAX_XML_DEPTH`. A root that is not `svg` in the SVG
  namespace is `Err(NotSvg)`.
- **Embedded images.** An embedded image is decoded with
  `ImageCodec.decode_image`. The options are `DepthPolicy.RejectOtherDepths`,
  and the pixel limit is what remains of `limits.pixels`.
  - Images whose pixels together exceed `limits.pixels` are
    `Err(TooLarge)`.
  - These are `Err(EmbeddedImage)`: a payload that is not Base64, a
    sniffed format that differs from the declared type, and a failed
    decode.
- **Limits.**
  - Every element counts against `limits.elements`, including elements
    ignored with their content (title, metadata, foreign namespaces).
    One more is `Err(TooLarge)`.
  - A path of more than `Drawing.MAX_SEGMENTS` segments is
    `Err(TooLarge)`.
  - A gradient of more than `Drawing.MAX_STOPS` stops is
    `Err(Malformed)`.
- **Drawing's checks.** The result passes `Drawing.picture`.
  - Its `TooLarge` and `TooDeep` become `Err(TooLarge)`. One such case
    is `g` nesting deeper than `Drawing.MAX_DEPTH`.
  - Its `OutOfRange`, `BadPath` and `BadPaint` become `Err(Malformed)`.
- **Linear work.** Each clip path is resolved once, and each pattern
  image decoded once. Every reference shares the result. So a document
  that names one definition many times costs work linear in its
  length, and its pattern pixels are charged once.

<!-- R-17-SVG-6, normal -->
**Accepted elements.**

- `svg` (the root only).
- `g`, `defs`.
- The shapes: `path`, `rect`, `circle`, `ellipse`, `line`, `polyline`,
  `polygon`.
- `image`.
- `linearGradient` and `radialGradient`, which hold only `stop`
  elements. A `stop` is accepted only inside a gradient.
- `clipPath`, which holds shapes. When referenced, it must hold exactly
  one shape.
- `pattern`, only in the form the writer produces:
  - `patternUnits="userSpaceOnUse"`;
  - `x` and `y` zero or absent;
  - no `viewBox`, and no `patternContentUnits` other than
    `userSpaceOnUse`;
  - exactly one child, an `image` at the origin whose `width` and
    `height` equal the pattern's `width` and `height` and its decoded
    raster's size in pixels.
- `title`, `desc` and `metadata`, ignored with their content.

Any other element in the SVG namespace is `Err(Unsupported)` naming it.
That includes `text`, `use`, `symbol`, `mask`, `filter`, `marker`,
`style`, `script`, `foreignObject`, `switch`, `a` and animation. So are
a nested `svg` and a `pattern` of any other form. A shape, `image` or
`stop` with element children is also `Err(Unsupported)`.

Elements in other namespaces are ignored with their content (editor
metadata). Text and comments between elements are ignored.

<!-- R-17-SVG-7, normal -->
**Accepted attributes and properties.**

Every attribute of an accepted element is one of these:

- one of its own attributes, those SVG 1.1 defines for it within this
  subset:
  - `svg`: `width height viewBox preserveAspectRatio version
    baseProfile x y zoomAndPan contentScriptType contentStyleType`
  - `transform` on `g`, `defs`, the shapes, `image` and `clipPath`
  - the geometry attributes of each shape and of `image`
  - the gradient, `stop`, `clipPath` and `pattern` attributes named in
    this section
- a core attribute: `id`, `class`, `style`, `xml:space`, `xml:lang`,
  `xml:base`
- a namespace declaration (`xmlns`, `xmlns:*`)
- an `xlink:*` attribute other than `href`, which is ignored
- an attribute in another namespace (with a prefix), which is ignored
- a property

Anything else, such as `pathLength`, conditional processing or event
attributes, is `Err(Unsupported)`. An `id` names one element: a
duplicate is `Err(Malformed)`. `class` has no effect, since there are
no style sheets.

Properties can be written as presentation attributes or in a `style`
attribute. A `style` attribute is a `;`-separated list of
`name: value`, with no selectors, comments or `!important`
(`Err(Unsupported)`). It overrides the presentation attributes of the
same element. The handled properties are:

- the fill and stroke properties: `fill`, `fill-opacity`, `fill-rule`,
  `stroke`, `stroke-opacity`, `stroke-width`, `stroke-linejoin`,
  `stroke-miterlimit`, `stroke-linecap`, `stroke-dasharray`,
  `stroke-dashoffset`
- `opacity`, `clip-path`, `clip-rule`
- `display`: `none` skips the element and its content
- `visibility`: `hidden` and `collapse` paint nothing, but a child can
  be `visible` again
- `color`, `stop-color`, `stop-opacity`
- `mix-blend-mode`: `normal` and `multiply` only; any other value is
  `Err(Unsupported)`
- `image-rendering`: `optimizeSpeed` and `pixelated` mean
  `NearestSample`; `auto` and `optimizeQuality` mean `BilinearSample`

The inheritable properties inherit through `g` as SVG 1.1 says: fill
and stroke properties, `clip-rule`, `visibility`, `color` and
`image-rendering`. The value `inherit` is accepted for an inheritable
property. It is `Err(Unsupported)` for a non-inheritable one.
`currentColor` is the `color` in effect on the element that declares
it (SVG 1.1).

**Colours** are written in one of these forms:

- `#rgb` or `#rrggbb`;
- `rgb(r, g, b)`, with three integers clamped to 0..255, or three
  percentages clamped to 0..100 and scaled as `round(p · 255 / 100, HalfEven)`,
  the product taken first so that `50%` is exactly 127.5 and gives 128;
- one of the 147 SVG colour keywords, compared ignoring ASCII case;
- `currentColor`;
- `none`, where a paint is expected.

All other keywords are case-sensitive, as SVG 1.1 says.

**Opacities** (`opacity`, `fill-opacity`, `stroke-opacity`,
`stop-opacity`) are numbers clamped to `[0, 1]`. Each becomes
`round(v · 255, HalfEven)`. The writer writes `k / 255`, so a written
alpha reads back unchanged.

**Lengths** are plain numbers or numbers with `px`. Any other unit or a
percentage is `Err(Unsupported)`. There are two exceptions where a
percentage is allowed: a gradient's coordinates under
`objectBoundingBox`, and a `stop` `offset`.

**Other values.** A value that is not valid SVG 1.1 syntax for its
property is `Err(Malformed)`. A valid value with no representation here
is `Err(Unsupported)`. These cases are `Err(Unsupported)`:

- a `stroke-miterlimit` above `Drawing`'s 100;
- a negative `stroke-dashoffset`.

These cases are `Err(Malformed)`:

- a `stroke-miterlimit` below 1;
- a negative `stroke-width` or dash length.

A `stroke-dasharray` whose lengths sum to 0 is a solid stroke. A
dash list of odd length is repeated, as SVG says.

**Ignored properties.** Any other property in an accepted element is
ignored only when it is in SVG 1.1's property list and has no effect on
this model:

- `cursor`, `pointer-events`, `shape-rendering`, `text-rendering`,
  `color-rendering`, `enable-background`;
- `color-interpolation`, but only as `auto` or `sRGB`;
- `overflow`, but only as `visible`;
- SVG 1.1's font and text properties: `font`, `font-family`,
  `font-size`, `font-size-adjust`, `font-stretch`, `font-style`,
  `font-variant`, `font-weight`, `direction`, `letter-spacing`,
  `text-decoration`, `unicode-bidi`, `word-spacing`, `writing-mode`,
  `alignment-baseline`, `baseline-shift`, `dominant-baseline`,
  `glyph-orientation-horizontal`, `glyph-orientation-vertical`,
  `kerning`, `text-anchor`. These have no effect, because `text` is
  not read.

Any other property is `Err(Unsupported)`.

**Shapes** follow SVG 1.1's equivalent paths.

- A `rect` is a path of lines and, at rounded corners, arcs. An `rx`
  or `ry` that is missing takes the other's value, and each is clamped
  to half the side.
- `circle` and `ellipse` are four `ArcTo` quarters starting at
  (cx + rx, cy).
- `line`, `polyline` and `polygon` are open or closed paths.
- A missing or zero `width`, `height`, `r`, `rx` or `ry` renders
  nothing. A negative one is `Err(Malformed)`. So is an odd count of
  `points` coordinates.
- A shape paints its fill, then its stroke.

**Clip paths.**

- `clipPathUnits` must be `userSpaceOnUse`.
- A referenced `clipPath` holds exactly one shape.
- A clip path is not itself clipped, either on the `clipPath` or on
  its shape (`Err(Unsupported)`).
- The shape's `transform` and the `clipPath`'s `transform` move the
  path.
- The shape's `clip-rule` is the group's clip rule.
- A hidden shape, or one that renders nothing, clips everything away.
- `clip-path` on a shape or image wraps it in a `GroupItem` with that
  clip.

**Gradients.**

- A gradient takes the attributes and stops it lacks from the chain of
  `href` references. The chain is at most 32 long. A cycle, or a
  reference to an element of another kind, is `Err(Malformed)`.
- `gradientUnits` is `userSpaceOnUse` or `objectBoundingBox` (the
  default). Under `objectBoundingBox` the gradient is mapped through
  the shape's bounding box:
  - exactly for a linear gradient;
  - for a radial gradient only when the box and `gradientTransform`
    together are a similarity, so that a circle stays a circle.
    Otherwise it is `Err(Unsupported)`.
- An empty bounding box paints nothing.
- Under `userSpaceOnUse` the default coordinates are percentages of
  the viewport, as SVG says.
- A singular `gradientTransform` is `Err(Malformed)`.
- Stop offsets are clamped to `[0, 1]` and raised to at least the
  previous offset (SVG 1.1 §13.2.4).
- One stop paints its colour as `Solid`. No stops paint nothing.

<!-- R-17-SVG-11, normal -->
**Opacity mapping.**

- `fill-opacity` and `stroke-opacity` multiply the paint's alpha: a
  solid colour's alpha and each gradient stop's alpha. Each becomes
  `round(alpha · k / 255, HalfEven)`, with `k` the property's value
  in 0..255.
- On a pattern, below 255, they wrap the item in a `GroupItem` with
  that opacity.
- `opacity` on a shape or image wraps it in a `GroupItem` with that
  opacity: identity placement, no clip, `SourceOver`. `clip-path` and
  `mix-blend-mode` on a shape or image join the same group.
- `opacity` on a `g` is the group's opacity.
- A `g` always becomes one `GroupItem`, whatever its properties.
- A shape or image with a `transform` becomes a `GroupItem` with that
  placement.

<!-- R-17-SVG-8, normal -->
**Viewport.**

- The document's `viewBox` is mapped into the requested `size` by
  `preserveAspectRatio`, as SVG 1.1 §7.8 says. All nine alignments,
  `meet`, `slice` and `none` are supported, and a leading `defer` is
  ignored. A root with no `viewBox` uses `0 0 width height`.
- The root's `width` and `height` serve only when there is no
  `viewBox`. Then they must be present and in user units. A root
  without either is `Err(Unsupported)`, because their default, `100%`,
  is a percentage.
- A negative `viewBox` size is `Err(Malformed)`. A zero one renders
  nothing.
- When the mapping is not the identity, the content is one
  `GroupItem` with that placement.
- An `image` is fitted into its `x y width height` the same way. Under
  `slice` the image is clipped to that viewport.
- The picture's background is transparent.

<!-- R-17-SVG-9, normal -->
**Grammar.**

- **Path data** follows SVG 1.1's path grammar exactly: relative and
  absolute commands, implicit repeats, and `H V S T` expanded. The arc
  flags are single digits.
  - A command other than `M` after `Z` starts its subpath at the
    closed one's start, with an explicit `MoveTo`.
  - A malformed `d` is `Err(Malformed)`. That includes a trailing comma
    and data that does not start with a moveto. SVG's "render up to
    the error" rule is not followed.
  - An empty `d` renders nothing.
- **Transform lists** accept `matrix`, `translate`, `scale`, `rotate`
  (with or without a centre), `skewX` and `skewY`, separated by white
  space or commas. In `A B`, B applies first.
- **Number ranges.** These are `Err(Malformed)`:
  - a number outside `Coordinate`;
  - a factor outside `Factor`;
  - an angle outside `Angle` (the number read is attached as degrees);
  - a skew of ±90°.
- **Numbers** follow SVG's number grammar, with an optional exponent.
  They are converted to the nearest binary64, ties to even. The
  conversion is exact, so the shortest form the writer emits reads
  back as the same float.

### 17.47.3 Round trip

<!-- R-17-SVG-10, normal -->
Take any picture `p` and options `o` for which `write(p, o)` succeeds,
where `p` has no `TextItem` written under `TextAsSvgText`. Then
`read(write(p, o), picture_size(p), ReadLimits())` succeeds and its
rasterization equals `rasterize(p)`. This holds because:

- shapes written as paths come back as the same segments;
- numbers come back as the same floats;
- embedded rasters come back through lossless PNG;
- opacities come back as the same 0..255 values.

There is one exception: a picture whose background has alpha 0 but is
not `TRANSPARENT` reads back with a `TRANSPARENT` background. It
rasterizes the same.

### 17.47.4 Realisation notes

*Realisation.* The document is parsed by `Xml` (§17.24). The value
grammars of R-17-SVG-7 and -9 are hand-written scanners, not `Parse`
grammar constants as the design sketched. They make one pass with no
backtracking and keep each number exact.

Decimal conversion is exact. A fast path covers up to 15 significant
digits with |exponent| ≤ 22. Otherwise a big-integer quotient keeps the
first 800 significant digits plus a sticky digit, which is enough to
round any binary64 correctly.

Reading has two passes. A survey walks every element once to count
elements, check elements, attributes and values, and build the `id`
table. Rendering then reads only the rendered elements. Paint servers
and clip paths are looked up through the `id` table, wherever they are
in the document.
