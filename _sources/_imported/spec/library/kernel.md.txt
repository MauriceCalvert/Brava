## 17.48 Kernel

`Kernel` runs a pure Brava function once per pixel, on a GPU when the
host has one and on the CPU otherwise, with the same result to the bit.
A kernel is an ordinary function `f(at: PixelPoint, input: K) return
Pixel` that the compiler also checks against the rules a GPU adds
(§11.13, R-11-KERNEL-1..7) and translates to one WGSL compute module
(§16.13, R-16-KERNEL-10). Kernels compute only with integers,
and every intermediate fits 32 bits (R-11-KERNEL-5), so GPU integer
arithmetic gives exactly the CPU's values.

The same function runs three ways with one result: called directly (in
tests and proofs), through `Image.render` on the CPU, and through a
display host's GPU (`Display.ShaderFrame`, §17.49).

### 17.48.1 Surface

```brava
package Kernel is
    use Collections
    use Image
public
    MAX_TEXTURES = 8
    MAX_TABLE    = 65_536            # elements of one BoundedList input or constant
    MAX_STEPS    = 1_048_576         # static bound on the work for one pixel

    # One 32-bit word of a kernel's input buffer (R-17-KERNEL-9).
    type KernelWord is 0..2 ** 32 - 1

    # A kernel: the function, plus its GPU translation, made by the
    # compiler when the program is compiled.
    class Shader(K) is Formattable
    public
        # Only as the initialiser of a package constant, with a top-level
        # function named directly (R-11-KERNEL-1).
        function shader(shade: function(PixelPoint, K) return Pixel) return Shader(K)
        function name(s: Shader(K)) return String           # the function's name
        function wgsl(s: Shader(K)) return String           # the module (R-16-KERNEL-10)
        function compiled(s: Shader(K)) return CompiledKernel
        function to_string(s: Shader(K)) return String      # "Shader(<name>)"
    end Shader

    # What the compiler made of one kernel. Only the compiler makes one.
    class CompiledKernel is Formattable
    public
        function name(parts: CompiledKernel) return String
        function wgsl(parts: CompiledKernel) return String
        # The words of the constant tables the kernel reads (R-17-KERNEL-9).
        function table_words(parts: CompiledKernel) return List(KernelWord)
        # CPU execution (R-17-KERNEL-11).
        function run(b: BoundShader, size: Extent) return Raster
            require size.width * size.height <= MAX_PIXELS
        function to_string(parts: CompiledKernel) return String  # "CompiledKernel(<name>)"
    end CompiledKernel

    # A kernel with its input fixed: not generic, immutable, sendable.
    class BoundShader is Formattable
    public
        function bind(s: Shader(K), input: K) return BoundShader
        function name(b: BoundShader) return String
        function wgsl(b: BoundShader) return String
        function words(b: BoundShader) return List(KernelWord)   # binding 0
        function textures(b: BoundShader) return List(Raster)    # bindings 2, 3, ...
        function compiled(b: BoundShader) return CompiledKernel
        function to_string(b: BoundShader) return String         # "BoundShader(<name>)"
    end BoundShader
end Kernel
```

Every operation has `require none` and `ensure none` except `run`. A
program uses it like this:

```brava
type Phase is 0..255

group Waves is
    phase: Phase
end Waves

function stripes(at: PixelPoint, waves: Waves) return Pixel
    require none
    ensure  none
is
    level: Byte = Math.remainder(at.column * 16 + waves.phase, 256)
    return Pixel(red = level, green = 255 - level, blue = 0)
end stripes

STRIPES: Shader(Waves) = Kernel.shader(stripes)

shown: Raster = run(bind(STRIPES, Waves(phase = 5)), Extent(width = 64, height = 64))
```

`Kernel.shader` is checked and translated when the program is compiled:
the constant holds the kernel's name, its WGSL module, the words of the
package-constant tables it reads and its CPU runner. A `Shader` constant
whose function the compiler rejects is not usable: the program does not
compile (R-11-KERNEL-1..7).

### 17.48.2 Kernel library

<!-- R-17-KERNEL-8, robust, E_KERNEL_CALL -->
**Library.** Besides the program's own eligible top-level functions
(R-11-KERNEL-4), a kernel calls these Core operations, each translated
to WGSL with the result of its Brava definition:

| Package | Operations |
|---|---|
| `Math` | `quotient`, `remainder` (Euclidean), `abs`, `min`, `max` on integer ranges |
| `Discrete` | `ordinal` and `val` on an enumeration; `succ`, `pred` |
| `Image` | `width`, `height`, `holds`, `pixel` and the total `pixel_clamped` on a texture (a `Raster` member of the input) |
| `Collections` | `count` of a `BoundedList`; reading one element by position; `for` over its elements |
| operators | `+ - *` on integers and `delta` values (a `delta` product excepted), comparisons of scalars, `and or xor not` |

Any other call of a Core operation, a gateway function, an `is separate`
slot or an `is external` binding is `E_KERNEL_CALL`. The following
operations are intended for kernels but have no translation yet (not yet
implemented), and are `E_KERNEL_CALL`: `Image.blend`,
`linear_to_srgb`, `SRGB_TO_LINEAR`, the `Bits` operations and
`Discrete.ordinal`/`val` on integer ranges; a `delta`
product and `round`; comparing groups, unions or lists
with `==`.

`Math.clamp` and `Math.sign` are not in the table: Core defines `clamp`
on `Real64` only and has no `sign`; a kernel writes `Math.max(low,
Math.min(high, x))`.

### 17.48.3 Input words

<!-- R-17-KERNEL-9, normal -->
**Words.** `bind(s, k)` encodes `k` as 32-bit words, in this order:
members in declaration order, groups flattened; an integer range value
as its value, a signed one in two's complement; a `delta` value as its
scaled integer; an enumeration as its 0-based ordinal; a `Boolean` as 0
or 1; a union as its variant's 0-based ordinal followed by the members
of its largest variant (words a smaller variant does not use are 0); a
`BoundedList(T, N)` as its count followed by `N` slots of `T` (slots
past the count are 0). A `Raster` member is no word: it is a texture,
and `textures(b)` lists them in declaration order. After the input's
words come the kernel's constant tables: each package-constant
`BoundedList` the kernel reads (directly or through the functions it
calls), in the order of first reading, in the same encoding. `words(b)`
is that list; the layout is the compiler's, and programs do not depend
on it except through `words`.

`run` decodes the input from these very words and textures, so the CPU
reads exactly what a GPU reads.

### 17.48.4 Equivalence

<!-- R-17-KERNEL-11, normal -->
**Equivalence.** For every input `k` and extent `e` within `MAX_PIXELS`,
`run(bind(s, k), e)` is `Image.render(e, f, k)` for the function `f` of
`s`, and a host that runs `bind(s, k)` on a GPU (R-16-KERNEL-10)
produces exactly that raster. A host uses the GPU only when the
dispatch fits the device's limits (the output and every texture within
its largest 2-D texture side, the words within its largest storage
buffer binding); otherwise it runs `run`, which gives the same raster,
so the equivalence holds for every extent. The translation is part of
the trusted base, like code generation for the CPU; fixtures compare
the two paths byte for byte.

*Realisation.* `shader` stores the parts the compiler made for `f`
(through the compiler primitive `compiled_kernel`); `bind` encodes the
input per input type (`encoded_words`, `encoded_textures`); `run` calls
the kernel's CPU runner, an instance of `Image.render` over `f` and the
decoded input. A rejected kernel's constant holds a placeholder; the
program carries the `E_KERNEL_*` diagnostic and does not compile.

### 17.48.5 Decisions

These settle points the rules above leave open, by the strict
reading:

- **Integers.** An integer value is carried as `i32` bits on the GPU; a
  comparison, quotient, remainder, `min` or `max` whose operands' interval
  lies in `0 .. 2^32 - 1` but not in `-2^31 .. 2^31 - 1` is translated
  unsigned. A static integer expression is folded to its value.
- **Literals.** A real literal in a kernel is read in the `delta` type of
  the other operand (`gain > 0.5`); any other real literal is
  `E_KERNEL_TYPE`.
- **Statements.** A call statement, a nested function declaration, a
  labelled loop or labelled exit, a `for` over several variables, and a
  step that is not a static non-zero integer have no translation
  (`E_KERNEL_CALL` or `E_KERNEL_LOOP`). An `assert` is proven when the
  unit is accepted and emits nothing. A `BoundedList` built inside the
  kernel has no translation yet (`E_KERNEL_CALL`): a
  kernel reads lists from its input and from package constants.
- **Constants.** A kernel reads a package constant of a scalar or group
  type (its value is folded into the module) or of a `BoundedList` type
  (a table, R-17-KERNEL-9). A constant of a union type, and a union of
  existing types (`type Shape is Circle | Square`), have no translation
  yet (`E_KERNEL_TYPE`).
- **Work.** The work bound counts one per statement, `trips · (body +
  2)` per loop (a `BoundedList` loop runs `N` trips), the larger branch
  of an `if` or `case`, `callee + 1` per call and 4 per library
  operation.
- **Names.** A kernel's diagnostics are reported at the offending node
  when it is in the program's own file and at the `Kernel.shader` call
  otherwise, naming the chain of calls from `f`.
- **CPU cost.** `run` is `Image.render` over the decoded input: it calls
  `f` through a function value per pixel. A flatter CPU loop is open
  work; the result is exact either way.
