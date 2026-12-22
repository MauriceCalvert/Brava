## 17.16 Pseudorandom and Random

<!-- R-17-RANDOM-1, structural -->
Pseudo-random number generation, in two packages divided by purity
(R-00-PURITY-1): `Pseudorandom`, in Core, holds the generator and every
draw, all pure and reproducible from a seed; `Random` holds the
system-entropy slot and `entropy_generator()`, the one way to seed a
generator from the machine. A program that draws from a fixed seed says
`use Pseudorandom`; a program that seeds from entropy also says
`use Random`, and its import list shows that its result depends on the
machine. The generator is an immutable value —
each call returns a result and a new generator with updated state. This
makes sequences reproducible from a given seed and safe to use in pure
functions (the generator state is threaded explicitly, not hidden).

<!-- R-17-RANDOM-2, normal -->
Brava conforms to the **c2sp.org/chacha8rand** specification: a fast
key-erasure CSPRNG built on ChaCha8. Sequences are bit-identical with
any conforming implementation (for example Go's `math/rand/v2`).

<!-- R-17-RANDOM-3, normal -->
Creating a generator from system entropy (`Random.entropy_generator`) is
impure. Every operation of `Pseudorandom` is pure.

Pseudorandom is an ordinary package written in Brava types: its raw 64-bit
draw is a `Bits.Word64` (`0..2 ** 64 - 1`, R-17-BITS-3), and the
ChaCha8 word arithmetic (32-bit modular add, rotate) is Brava code over
named ranges with the `Bits` operations. It does not use `Hardware`,
which only a gateway may import (R-12-PRELUDE-5), and so stays pure. A
unit that names the draw's type writes `use Bits` (or `Bits.Word64`
after it).

```brava
package Pseudorandom is
    use Bits
public

    class Generator is
    public

        # Create a generator from a fixed integer seed.
        # The seed is placed in bytes 0..7 of a 32-byte ChaCha8Rand
        # seed in little-endian order; bytes 8..31 are zero.
        function generator(seed: Integral) return Generator
            require seed >= 0 and seed < 2 ** 64
            ensure  none

        # Create a generator from a 32-byte ChaCha8Rand seed.
        # This is the canonical form; required to match the c2sp
        # reference vectors and for cross-implementation interop.
        function generator(seed: List(Byte)) return Generator
            require count(seed) == 32
            ensure  none

        # Return a raw 64-bit output and a new generator. The
        # value is the next little-endian 64-bit word from the
        # ChaCha8Rand output stream.
        function next_u64(g: Generator) return Word64, Generator
            require none
            ensure  none

        # Return a uniform integer in 0..max-1 and a new generator.
        # `max` must be proven positive.
        function next_count(g: Generator, max: Integral)
            return Integral, Generator
            require max > 0
            ensure  next_count'result(1) >= 0 and next_count'result(1) < max

        # Return a uniform value of the approximate type T in
        # 0.0..1.0 (exclusive of 1.0) and a new generator; T must
        # contain that interval.
        function next_real(g: Generator, of: type T: Approximate)
            return T, Generator
            require none
            ensure  none

        # Return a fair Boolean and a new generator.
        function next_boolean(g: Generator) return Boolean, Generator
            require none
            ensure  none

    end Generator

end Pseudorandom
```

```brava
package Random is
    use Pseudorandom
public

    # The platform's entropy source (§12.14), the one impure slot:
    # 32 bytes from the operating system's cryptographic generator.
    function system_entropy() return List(Byte)
        panics EntropyUnavailable
        require none
        ensure  none
        is separate

    # The entropy source failed; status is the platform's code.
    group EntropyUnavailable is Equatable, Formattable
        status: EntropyStatus
    end EntropyUnavailable
    type EntropyStatus is -2_147_483_648 .. 2_147_483_647

    # Create a generator seeded from system entropy (impure).
    function entropy_generator() return Generator
        require none
        ensure  none

end Random
```

Usage, rebinding the generator:

```brava
use Pseudorandom

gen: Generator = generator(SEED)
for i in 0..99
    roll: DieIndex, gen = next_count(gen, 6)   # declares roll, rebinds gen
    process(roll + 1)       # 1..6
end for
```

<!-- R-17-RANDOM-4, normal -->
- `entropy_generator()` reads system entropy — impure, not
  reproducible. Use for production randomness. Its 32-byte key is
  `system_entropy()`'s (R-17-RANDOM-10).
<!-- R-17-RANDOM-10, normal -->
- `system_entropy()` is Random's one `is separate` slot (§12.14): the
  package is Brava source, and the build binds a provider that reads
  the platform's cryptographic generator. `RandomWindows` is the
  Windows provider (`BCryptGenRandom` with the system-preferred
  generator); a build binds it in its manifest with
  `ProviderBinding(consumer = "Random", provider = "RandomWindows")`. A
  build that reaches `entropy_generator()` and binds no provider for Random is
  `E_SEPARATE_UNBOUND` (R-12-IMPL-6). A failed platform call raises
  `EntropyUnavailable` with the platform's status, never a predictable
  key.
<!-- R-17-RANDOM-5, structural -->
- `generator(seed: Integral)` is pure and reproducible — same seed produces
  the same sequence. The integer-to-32-byte mapping (little-endian in
  bytes 0..7, zero in 8..31) is normative and stable across language
  versions.
<!-- R-17-RANDOM-6, normal -->
- `generator(seed: List(Byte))` accepts a 32-byte raw key, matching the
  c2sp.org/chacha8rand reference form. Use this whenever interop with
  another conforming implementation matters, or when validating against
  published vectors.
<!-- R-17-RANDOM-7, structural -->
- `next_u64` is the lowest-level draw; the other three are defined in
  terms of it. The ChaCha8Rand output is consumed in groups of 124
  64-bit words (992 bytes per iteration); on the 125th draw the generator
  performs a refill that simultaneously derives a fresh 32-byte key
  from the iteration's tail (fast key erasure). Past output cannot be
  recovered from future generator state.
<!-- R-17-RANDOM-8, normal -->
- The algorithm is ChaCha8Rand as specified at
  https://c2sp.org/chacha8rand. Sequences are normative and identical
  for any seed across every supported Brava target.
