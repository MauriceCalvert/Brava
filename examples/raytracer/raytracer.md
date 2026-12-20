# raytracer — a path tracer of the Cornell Box

## What this example is

A Monte Carlo path tracer of the Cornell Box, the room of red, green and
white walls with two white blocks and a square lamp that the Cornell
graphics group first rendered in 1984 and that every global-illumination
renderer has drawn since. Soft shadows, the red and green light bleeding
onto the blocks and the white walls, and the light that reaches the
ceiling only by bouncing all come out of one short integrator.

The program has two modes:

| Command | What it does |
|---|---|
| `raytracer` | Runs the self-checks, renders the box at 32 × 32 with 4 samples per pixel, and prints a checksum and eight pixels. This is the pinned test. |
| `raytracer window` | Opens a 1000 × 1000 window and refines the image one sample per pixel per pass (about four seconds a pass), printing the sample count after each, until the window is closed, Escape is pressed or 4 096 passes are done. |

Both modes use the same seed, and Brava's floating point is the IEEE
operation in the order written, with no reassociation and no fused
multiply-add unless a build option asks; `sqrt` is correctly rounded. The
same seed therefore gives the same bytes on every machine, and the test
output below is exact.

The program proves: it compiles with the proof layer on and has no
`E_UNPROVEN` obligation, so no range overflow, division by zero, bad
index or failed contract can happen in it.

## Reading the code

The example is a directory: the program `raytracer.brava`, its
`manifest.brava`, and three packages.

| File | Pure? | What it holds |
|---|---|---|
| `Vectors/vectors.brava` | yes | The number types; `Point`, `Displacement`, `Direction`, `Ray`; `Colour`, `Albedo`; dot and cross products, normalisation, moving along a ray. |
| `Cornell/cornell.brava` | yes | The scene: five walls and the lamp as axis-aligned rectangles, the two blocks as boxes turned about the vertical, the materials, the camera, and `nearest_hit`. |
| `PathTracer/path_tracer.brava` | yes | The random-number generator, cosine-weighted sampling, direct light from the lamp, the integrator `radiance`, a whole image (`render_image`), progressive accumulation (`accumulate`) and the display encoding (`encoded`). |
| `raytracer.brava` | no | `main`: the self-checks, the pinned test render, and the window loop through `Display`. |

Reading order: `Vectors`, then `Cornell` from `nearest_hit` down, then
`radiance` in `PathTracer`, then `main`.

### The scene

The room is a cube 555 units on a side, x to the right, y up, z away from
the camera, open at z = 0 where the camera looks in from (278, 273, -800).
The left wall is red, the right wall green, the rest white; the lamp is a
130 × 105 rectangle just under the ceiling, emitting 15 in each channel
from its lower face. The short block (165 on a side, turned 18°) stands
at the front right, the tall one (165 × 330 × 165, turned -16°) at the
back left, as in the photographs of the real box.

A ray meets a rectangle where it crosses the rectangle's plane
(`crossing`) inside its bounds; it meets a block by the slab method in
the block's own frame (`meet_block`): the ray is turned into the frame,
each pair of faces narrows the interval of distances, and the face the
ray last entered by gives the normal, turned back to the world. A miss is
`NONE`, so no caller can read the distance of a hit that did not happen.

### The integrator

`radiance` follows one path for up to six bounces off matte surfaces. At
each bounce it adds the light arriving straight from a random point of
the lamp (next-event estimation: Lambert's law over the lamp's area,
`L cos θ cos θ' A / (π d²)`, unless the shadow ray is blocked), then
continues in a cosine-weighted random direction, so the throughput is
simply multiplied by the surface's albedo. A path that meets the lamp
after its first bounce stops without adding it, since that light was
already counted directly. Sampling the lamp directly is what makes the
image recognisable after a single sample per pixel.

Cosine-weighted directions use Malley's method: a uniform point of the
unit disc, found by rejection, lifted onto the hemisphere. It needs one
square root and no trigonometry.

### Random numbers

`Random` is L'Ecuyer's combined multiplicative generator (CACM 31(6),
1988): two Lehmer generators with prime moduli 2 147 483 563 and
2 147 483 399, combined by subtraction, with a period of about 2.3 × 10¹⁸.
It is a plain group of two integers that each `draw(mutable random)` lends
and updates, so every function that draws stays pure. Every product fits
in 64 bits. Each pixel of each pass starts its own generator from a
32-bit integer hash of the seed, the pixel number and the pass
(`random_for`), so neighbouring pixels draw unrelated numbers and a pass
can be recomputed on its own.

### Display

Linear radiance is clamped to 0..1, so the lamp and the brightest spots
saturate, and encoded with gamma 2 (`encoded`: a square root, then the
nearest byte). The window mode keeps a running total per pixel
(`accumulate`), divides by the number of passes, and sends the result as
an `Image.Raster` frame on the window's `Sender(FramePart)`; the next pass
starts when the host reports the frame shown. The Windows host runs the
worker `brava-display-windows.exe` from beside the program's executable
(`build.bat` builds it into `llvm_compiler\bin`).

## Design notes

**Proving floating-point code.** The proof layer knows a float by the
interval of its type, and it proves every binding against the target's
range: a quotient needs a divisor that excludes zero, `sqrt` an argument
that is not negative. The program is written so that these facts are
local:

- Each kind of quantity has a type with a meaningful range: `Coordinate`
  (±10⁴), `Span` (a difference of coordinates), `Axis` (a component of a
  unit vector, -1..1), `Distance` (0..10⁵), `Fraction` and `Reflectance`
  (0..1), `Level` (radiance, 0..10⁷).
- A product of a value with itself is not seen as a square by interval
  arithmetic, so `square` takes the absolute value first; the sum of
  squares is then provably non-negative and `sqrt` of it is defined.
- A division happens only in a branch that has excluded small divisors
  (`crossing`, `slab`, `normalised`), and its quotient is bound to the
  wide type `Wide` before it is compared or clamped.
- A function that builds a direction from arithmetic ends by clamping each
  component into -1..1 (`to_axis`). For the exact result the clamp is a
  no-op, since a unit vector's components lie in that interval; for the
  rounded one it removes at most the last bit. Likewise `to_coordinate`,
  `to_level` and `to_sum` hold their values to their types' ranges.
- A test of a field does not narrow the field, so the slab test copies
  `third.near` to a local before it tests and converts it.
- `normalised` returns `@Direction`: `NONE` for a vector too short to have
  a direction, so "not the zero vector" becomes a case every caller
  handles, rather than a `require` the caller would have to prove from
  field values.

**Contracts.** The clamping functions state their ranges as `ensure`s
(`to_axis'result >= -1.0 and to_axis'result <= 1.0`, and so on), `square`
and `length_squared` ensure a non-negative result, `cosine` ensures a
value in -1..1, `draw` a value in 0..1, and `pixel_radiance` requires its
pixel to lie inside the image. The other ranges are carried by the types
of the parameters and results, which the proof checks at every binding.
That a direction has unit length is a fact of real arithmetic that
interval arithmetic cannot state, so the self-checks test it at run time.

**Self-checks.** `self_checks` runs seventeen checks of facts that a silent
error would break while leaving a plausible picture: the normalisation of
(3, 4, 0), the zero vector having no direction, the cosines and the cross
product of the axes, a ray crossing a plane ahead, behind and in parallel,
rays meeting the back wall, the red and green walls, the floor, the top of
the short block and the lamp at the right distance with the right surface
and an outward normal, the turned front face of the short block having the
turned normal, the display encoding, the generator being repeatable and
averaging one half, and cosine samples being unit vectors above the
surface. A failed check panics with its name.

**Operand types.** Where an argument or a group field is computed from
values of a narrower type than the parameter or field (a coordinate plus a
distance times a direction component, passed as `Wide`), the expression's
first operand is converted to the target type (`Wide(ray.origin.px) + …`).
The checker and the prover need nothing of the sort; the conversion works
around a lowering defect that range-checks such an intermediate against its
first operand's type at run time. The same defect touches returns and
`Math` calls; the conversions can go once it is fixed.

**What it leaves out.** The original brief for this example also asked for
a bounding-volume hierarchy, metal and glass, tiles rendered by parallel
tasks, and a PPM file. The scene has eight objects, so a hierarchy would
cost more than it saves; the room has only matte paint; Core is
single-task, so tasks belong to a gateway and not to this pure renderer;
and the image goes to a window, not a file.

## Expected output

```
self-checks: 17 passed
Cornell box, 32 x 32, 4 samples per pixel, seed 2026
3072 bytes, checksum 2747204814
pixel (16, 4) the lamp: 255 255 255
pixel (16, 10) the back wall: 125 127 121
pixel (2, 16) the red wall: 100 28 27
pixel (31, 16) the green wall: 37 67 38
pixel (11, 18) the tall block: 84 73 59
pixel (20, 22) the top of the short block: 126 131 124
pixel (20, 25) the front of the short block: 37 37 37
pixel (16, 31) the floor: 62 44 44
```
