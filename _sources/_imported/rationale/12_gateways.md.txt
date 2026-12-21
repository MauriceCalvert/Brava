# 12. Gateways

Gateways are Brava's firewall between the pure language and the outside
world. Every call to the operating system, every hardware register
access, every foreign-function call, every external process, every
instance of the raw machine-representation types (the `Hardware.*`
fixed-width integers, floats, vectors, and pointers) crosses the
gateway boundary. On the inside, pure Brava code with full immutability,
range-typed values, and compiler-verified purity. On the outside,
everything that touches the host: files, sockets, peripherals,
intrinsics, and whatever the C ABI requires. This chapter explains the
boundary, why it is absolute, and what kinds of work happen on each
side.


## 1. The boundary, in one sentence

A **gateway** is a top-level declaration (sibling to packages) whose
only role is to contain impure operations — `is external`, `is
intrinsic`, `callback` — and to present a curated pure-Brava public API
that uses them.

```brava
gateway Net is
    use Hardware

public
    function http_get(url: String) return Result(String, Error)
        require none
        ensure  none
    is
        ...
    end http_get

    function http_post(url: String,
                       body: String) return Result(String, Error)
        require none
        ensure  none
    is
        ...
    end http_post

private
    function raw_socket() return Hardware.Int32
        require none
        ensure  none
    is external
    function raw_send(fd: Hardware.Int32,
                      bytes: Hardware.Pointer,
                      len: Hardware.Uint64) return Hardware.Int32
        require none
        ensure  none
    is external
    ...
end Net
```

The key properties:

- Pure Brava code uses gateway packages as if they were ordinary
  packages: `Net.http_get("https://example.ch")`.
- The public API of a gateway uses only pure Brava types (String,
  `List(Byte)`, user-defined range types, user-defined groups, etc.).
- `Hardware.*` types — `Int8..Int64`, `Uint8..Uint64`, `Float32`,
  `Float64`, the `Vec*` SIMD family, `Pointer` — are available inside
  the gateway and forbidden in pure Brava code.
- `is external`, `is intrinsic`, and `callback` declarations are
  available inside gateways and forbidden in packages.

**Why place-based impurity.** The annotation lives on the location,
not the signature. A function's signature tells the caller what values
it takes and returns; whether the implementation reaches a gateway is
an internal matter of the package. Other languages thread impurity
through signatures (Haskell's `IO`, Koka's effect rows, Rust's
`unsafe`), which makes "does this function touch the outside world?" a
type-system question that propagates to every caller; Chapter 15 §7.4
records the designs considered.

Place-based impurity gives the compiler a clean call-graph analysis:
every function transitively reachable from a gateway is impure;
everything else is pure. The readability payoff is direct — a reader
looking at `Net.http_get` sees a function that returns
`Result(String, Error)`, exactly as if it were pure Brava.


## 2. External functions

Brava programs need access to the operating system and to services
implemented in other languages. A gateway may call specified host
interfaces directly. Application-supplied foreign components run in
another process and exchange messages with a gateway. This keeps
their code outside Brava's address space while letting applications
use existing libraries through a worker process.

**The chosen solution.** An `is external` declaration tells the
compiler that a function is implemented outside Brava. The compiler
generates the calling sequence for the target platform and ABI:

```brava
function get_tick_count() return Hardware.Uint32
    require none
    ensure  none
    is external "kernel32.dll" "GetTickCount"
```

The full form names a permitted host library and entry point as two
string literals. The compiler emits the call with the platform's
default calling convention. An application that needs a foreign
compression library can send byte blocks to a worker over IPC.

The short form — `is external` with no arguments — binds to the Brava
runtime library, resolved to mangled runtime symbols (§16.3.1).

**Why.** `is external` is declarative: the function's shape lives in
Brava, the implementation lives elsewhere. No C header parsing, no
auto-generated binding crates, no ABI heuristics. The programmer
states the signature and the link target; the compiler generates the
call, including the marshalling rules of §16.3 (Hardware-typed groups
lay out to match the C ABI; `String`, `List`, and `Integral` never cross
the boundary).

Public gateway APIs use Brava types. A file-reading wrapper can return
`Result(List(Byte), IoError)`, while the private zone handles the raw
pointer and length.


## 3. Intrinsics

**The problem.** Compilers often need to emit specific machine
instructions — SIMD operations, atomic reads, memory barriers,
platform-specific special-purpose instructions — that cannot be
expressed as a general function call. Traditional approaches use
assembly blocks (Ada's machine code insertions, C's `asm`), compiler-
specific keywords (`__builtin_*`), or MSVC-style `#pragma intrinsic`.

**The chosen solution.** An `is intrinsic` declaration binds a
gateway function to a named LLVM intrinsic, which the backend
compiles directly to the machine instruction:

```brava
gateway Simd is
    use Hardware

    function vec_add_8_f32(a: Vec8F32, b: Vec8F32) return Vec8F32
        require none
        ensure  none
        is intrinsic "llvm.x86.avx.add.ps.256"

    function vec_fma_8_f32(a: Vec8F32, b: Vec8F32,
                           c: Vec8F32) return Vec8F32
        require none
        ensure  none
        is intrinsic "llvm.fma.v8f32"
end Simd
```

LLVM intrinsic names are platform-specific by design — hardware-level
code is inherently platform-specific, and the binding string makes the
dependency visible. For the portable cases the compiler defines
`brava.simd.*` intrinsic names that it translates to the
target-appropriate LLVM intrinsic or a scalar fallback (§16.9.7).
Additional string literals after the intrinsic name pass through as
LLVM metadata arguments (register names, for example).

Inside a gateway, every `is intrinsic` function is impure — the
gateway is the impurity surface. The one carve-out lives outside
gateways: an intrinsic on Brava's normative allowlist (popcount, byte
swap, leading/trailing zeros, rotations, checked arithmetic, `sqrt`,
`fabs`, `fma`, `brava.simd.*`) may be bound `is intrinsic` inside a
*package* and stays pure (§16.9.9). That is how `Math` and `Bits`
reach single instructions without becoming gateways.

The list is Brava's, not LLVM's. The earlier criterion — LLVM's
`memory(none)` attribute — means "touches no memory", not "defined and
deterministic": it admitted `llvm.ctlz` with zero-is-poison (undefined
on 0) and `llvm.x86.sse.rcp.ps` (results vary by microarchitecture),
breaking R-00-VERIFY-1 and float reproducibility inside pure code; a
package binding `llvm.x86.*` failed to compile on ARM with nothing
marking it platform-specific; and LLVM's table changes between LLVM
versions, so Brava's semantics would have shifted with a compiler
upgrade. Each allowlisted entry is instead specified once, as a pure
mathematical function; target-specific intrinsics are gateway-only.

**Why.** An intrinsic is a function that happens to be a single
instruction. Declaring it as `is intrinsic` keeps it in Brava's type
system (its signature is checked against the LLVM type mapping, its
callers are pure Brava), while letting the compiler emit inline code.
No assembly blocks, no preprocessor directives, no separate build
system.


## 4. Callbacks

Some host operating system interfaces accept function pointers that
they call later from their own thread or event loop. Brava functions
cannot be passed directly as C function pointers — they do not have
the right calling convention, their captured state is Brava-managed,
and they may panic in ways the C library cannot handle.

**The chosen solution.** A `callback` declaration in a gateway is a
signature with no body. The compiler generates everything that
bridges the C calling convention to Brava's channel model: a
C-callable trampoline, a ring buffer, and the type marshalling
(§16.4.5). On the Brava side a callback value behaves as a typed
channel: construct it with a buffer capacity, hand it to the
registering external function, and receive from it in a task.

An application-supplied event loop can send events over IPC. Its
Brava gateway decodes the events and delivers typed values to a task.

A callback with a return type runs the protocol the other way (Brava
supplies data that C pulls), and a callback with both parameters and
a return type is synchronous request-response, answered with the
`respond` built-in (§16.4.3). An `overflow` clause — `block` (the
default), `drop`, or `overwrite` — fixes the full-buffer policy at
compile time.

The foreign library's mental model is unchanged: register a function
pointer, call it when events happen. The Brava programmer's mental
model is unchanged: receive from a typed channel. The compiler-built
trampoline bridges the two.

**Why.** Callbacks are event sources; channels are Brava's event-
delivery primitive. Mapping one to the other at the gateway boundary
gives foreign libraries exactly what they need (a function pointer)
and gives Brava code exactly what it prefers (a typed channel), with
no impedance mismatch in between.


## 5. `use Hardware` confinement

**The chosen solution.** Hardware-shaped types — `Int8` through
`Int64`, `Uint8` through `Uint64`, `Float32`, `Float64`, the `Vec*`
SIMD family, `Pointer` — live in `Hardware`, usable only inside
gateways. `use Hardware` is valid in a gateway and a compile error in a
pure package. The types specify machine details that make sense at the
boundary with hardware and the C ABI; the gateway is the place where
those details belong.

```brava
# Pure package — compile error
package Domain is
    use Hardware                   # compile error
public
    function size_in_bytes() return Hardware.Uint32
        require none
        ensure  none
    is    # compile error
        ...
    end size_in_bytes
end Domain

# Gateway — fine
gateway Net is
    use Hardware                   # OK inside gateway
private
    function socket_fd(s: Socket) return Hardware.Int32
        require none
        ensure  none
    is
        ...
    end socket_fd
end Net
```

**Why.** The confinement is the firewall's enforcement. Without it,
`use Hardware` would spread into pure packages and the "this code
talks to the outside world" visibility would be lost. The compile
error is blunt but exact — the programmer who needs `Hardware.Int32`
needs to wrap the usage in a gateway and return pure types. That is
the correct architectural decision made visible.


## 6. What belongs in a gateway

Some categories are clearly gateway-only:

- **I/O**: file read/write, socket send/receive, stdin/stdout, process
  spawning. `Posix`, `Net`, `Fs`, `Console`.
- **Time sources**: `Clock.now`, `Clock.monotonic`, system timer
  events. `Clock` (Chapter 13).
- **Hardware registers**: memory-mapped I/O, DMA controllers, PWM
  outputs, I²C/SPI buses. Target-specific gateways.
- **Graphics and audio device APIs**: SDL, Vulkan, ALSA, WASAPI.
- **Entropy**: seeding a `Random` generator from system entropy, and
  `Uuid.uuid()` (version-4 random), reach the OS entropy source
  through a gateway and are impure in consequence (§17.16, §17.19).

Some are pure:

- **`Math`**: `sqrt`, `sin`, `cos`, `exp`, `log`. These depend on the
  IEEE float libm, but Brava's `digits` reals are already an IEEE
  concept (Chapter 02), and the mathematics is deterministic once the
  input is fixed. The pure package binds allowlisted intrinsics
  directly (§16.9.9), not a gateway.
- **`Bits`**: pure package for bit-level operations — `bit_and`,
  `bit_or`, `bit_xor`, `bit_not`, `shift_left`, `shift_right` — on
  `Byte` and bounded integer range types (§17.4a). Wraps
  verified-pure intrinsics; no hardware types exposed.
- **`Hash`**: cryptographic and general-purpose digests are pure —
  a deterministic function from input bytes to digest (§17.20).
- **`Random` stepping**: the generator is an immutable value; each
  call returns a result and a new generator, reproducible from the
  seed — pure, and safe in pure functions (§17.16). Only the
  entropy-seeded constructor is impure.
- **`Json`, `Html`, `Xml`, `Parse`, `Query`**: pure text processing.
- **`StringOps`, `Format`**: pure string manipulation.
- **`Collections`**: pure data structures.


## 7. Pure types at the public API

A gateway's public API uses only pure Brava types. Every crossing of
the boundary converts:

- `Hardware.Uint8` arrays → `List(Byte)`
- `Hardware.Pointer`-and-length pairs → `String` or `List(Byte)`
- `Hardware.Int32` return codes → `Result(T, E)`
- `Hardware.Float64` → `Coordinate` or another `digits` real type
  declared by the caller (a `delta` value is reached through a named
  integer, never directly from a float — spec §2.4.1)

The conversion happens inside the gateway's private zone. From the
caller's perspective, the gateway call is a normal Brava function call
producing a normal Brava value.

**Why.** A pure caller never sees hardware types. A future change that
switches from Int32 to Int64 (or from one ABI to another) is contained
inside the gateway. The caller's signature does not change, and no
downstream code needs modification.


## 8. Testing gateways

Gateways present a testing challenge: the pure Brava side wants
deterministic, reproducible tests, but the gateway calls the outside
world.

**The chosen solution.** Gateway-level interfaces are designed for
substitution. A production gateway that calls `Posix.open` can be
replaced in tests by a fake that reads from an in-memory store. Since
the gateway's Brava-facing API uses only pure Brava types, the
substitution is transparent: the calling code does not care that the
"file" is actually a `Map` of name-to-bytes.

The sanctioned mechanism is the separate-body provider system
(§12.14): a platform package such as `Clock` or `File` declares its
varying operations `is separate`, and the build manifest binds
exactly one provider per consumer — an OS-backed gateway in
production, an in-memory package under test. Application code says
`use Clock` identically in every build; the binding happens at link.
Any package author may write `is separate` slots and `provides`
units (the earlier "standard-library authors only" sentence was an
unenforced restriction and is gone); for everything else,
substitution remains the ordinary design pattern of a curated API
over a private implementation. Providing bodies for slots is a
different relation from satisfying a contract, so it has its own word,
`provides`, rather than a revived `implements` with a second meaning.
Slots are monomorphic because the consumer compiles once, before any
provider is chosen: a link-time provider cannot supply bodies for
instantiations it cannot foresee.


## 9. Concurrency and gateway calls

A gateway call that blocks (`read`, `recv`, `Futex_wait`) blocks only
the calling task — not the whole program. The runtime's scheduler
keeps other tasks running on the rest of its thread pool.

Gateway calls honour timeout parameters where the underlying OS call
supports them. Brava-level cancellation (Chapter 10 §5) is
asynchronous preemption, but the cancel trampoline cannot fire while
execution is inside a foreign call: `Task.kill` sets the kill flag,
and the `TaskCancelled` panic is delivered when the call returns
into Brava code (§13.5). Long-running blocking foreign calls
therefore delay the kill — which is why gateway functions that may
block accept their own timeout parameters where applicable.

**Why.** The gateway is the place where the outside world's own
scheduling interacts with Brava's. The boundary honours both: Brava
tasks are preemptively scheduled across OS threads by Brava's runtime;
OS-level blocks in gateway calls are handled by OS-level blocking,
which the runtime's scheduler knows how to pick up. No additional
machinery bridges the two — the gateway is thin enough that the OS
call and the runtime's thread pool coordinate directly.


## 10. Priority inversion and the gateway

A real-time concern that affects every language with concurrent tasks:
when a high-priority task's gateway call queues behind a low-priority
task's gateway call, the high-priority task waits. Brava's position
(Chapter 10 §12): be honest about it. The gateway's own scheduler
(typically the OS) determines the queue order. Brava does not wrap
gateway calls in priority-inheritance locks because it does not know
which gateway calls are coarse-grained blockers (a `read` on a stream
could be milliseconds or hours).

Priority-sensitive applications use dedicated OS threads for
critical gateway calls and keep their critical sections inside pure
Brava code where the runtime's scheduler can manage priorities
directly.

**Why honesty matters.** A language that claims priority discipline it
cannot enforce misleads the programmer. Brava's priorities are
controlled where Brava controls them (task scheduling, channel
operations) and the gateway boundary is explicit about its limits.


## 11. What belongs on which side

| Domain | Side | Reason |
|---|---|---|
| Arithmetic on domain values | Pure | Range-typed values are domain data |
| `Hardware.*` fixed-width types | Gateway | Machine representation and C ABI |
| Collections, queries | Pure | Structural operations on values |
| Clock | Gateway | External time source |
| File I/O | Gateway | OS call |
| Network | Gateway | OS call |
| Parse, Json, Html, Xml | Pure | Text-to-value transformations |
| Format, printing | Pure (stringification) + Gateway (output) | Stringify is pure; writing to stdout is not |
| Hash | Pure | Deterministic digest of input bytes |
| Random seeding from entropy | Gateway | Entropy source |
| Random generator stepping | Pure | Immutable generator value, reproducible |
| UUID generation | Gateway | Needs entropy |
| Bits operations | Pure | Bit-level ops on `Byte` and ranges |
| SIMD intrinsics | Gateway | Hardware-specific instructions |
| Math (sqrt, sin, cos) | Pure | Deterministic; verified-pure intrinsics |


## 12. Explicit C export; modular Hardware arithmetic

**The problem.** A gateway function became an unmangled C symbol
whenever its signature happened to use only `Hardware` types. In the
personality-function example the helpers `read_type_id` and
`match_type` were exported as well as `brava_personality`; same-named
helpers in two gateways clashed at link, and a helper that merely used
`Hardware` types silently lost range checks and Brava calls. And
"no Brava range checks on Hardware type arithmetic" left overflow
unspecified: with LLVM's usual no-overflow flags it is poison, an
over-wide shift is poison, and a division by zero cannot panic under
`panics none`.

**The chosen solution.** Export is a declaration: only
`is exported "symbol"` makes a C symbol (spec §16.8). The C-export
discipline — `panics none`, no ordinary Brava calls — follows
reachability from exported functions; helpers keep internal linkage
and mangled names. `Hardware` integer arithmetic is defined as
two's-complement modular arithmetic, shift counts are taken modulo the
width, and an unproven divisor in `panics none` code is a compile error
(§17.21). Raw memory stays gateway-only under the trust premise
(§16, R-16-TRUST-1).

**Why.** In the formal core the `Hardware` types become ordinary
modular-integer types with total operations, and exported functions sit
outside the proof by the trust premise. Because `Hardware` types exist
only in gateways (§5), wrapping never reaches ordinary code, whose
integers are exact. The `wrap_add`/`wrap_sub`/`wrap_mul` functions,
which existed so that operators would "never silently wrap", are
redundant and removed ([chapter 15](15_what_was_rejected.md) §9.6).


## 13. Layouts: representation as a separate, reversible declaration

**The problem.** Foreign formats — device frames, protocol messages,
file records — fix sizes, codes, byte order and bookkeeping fields
(lengths, tags, presence flags). Putting those on the domain type makes
the type carry wire facts it does not mean, and bookkeeping stored in
the program can drift out of step with the data it describes. A
hand-written decoder and encoder pair is two programs that must agree
and, in practice, are tested rather than known to agree.

**The chosen solution** (spec §16.11). A
`layout` is a separate declaration paired with a type, in the Ada
tradition of representation clauses. Its lines are domain fields,
derived wire fields (counts, sizes, presence, tags — functions of the
data, never stored in it) and wire constants. There is no expression
language: optional data is `@T`, alternatives are unions. Every layout
is a bijection, checked per construct by the compiler; every type has a
default layout in the manner of ASN.1 PER. `Raw` and the `decode` /
`encode` functions over it live in `Hardware`, so raw bits exist only
in gateways; the same layouts decode and encode a `List(Byte)` in
ordinary code (`Layout.decode`, `Layout.encode`), so a
program that already holds bytes parses them in pure, verified Brava.
Brava-facing APIs still prefer typed values; `List(Byte)` is for opaque
content and for algorithms defined on bytes — hashing, compression,
cryptography, UTF-8.

**Why.** Reversibility by construction gives two guarantees testing
cannot: decoding what was encoded returns the value, and every accepted
message re-encodes to itself, so there is one encoding per value.
Deriving bookkeeping from the data removes a whole class of
inconsistency. The exclusions — checksums, compression, cross-message
state, back-references, random access, non-unique encodings — all fall
where determinism or front-to-back reading stops, which is evidence the
boundary is in the right place; they stay gateway code. From RecordFlux
come bits as the unit, the single-pass rule (derived fields precede
their subjects) and coverage checking; from ASN.1 PER, encodings derived
from ranges; from Ada, representation as a separate declaration. A
layout's `encode` is total only where the type bounds every list —
the certified profile's bounded collection types — since
ordinary collections carry no capacity.

The surface syntax is provisional and several questions (forward
compatibility, unknown tags, tag by value range, validity bits) are
open. `Byte` stays: the
design's "no generic byte type" would have left hashing, compression,
cryptography and UTF-8 without a currency, and gateway-only decoding
would have pushed pure parsing of bytes in hand into gateways (chapter
15 §9.46).


## Summary

| Concept | Mechanism | Spec |
|---|---|---|
| Impurity location | Gateway (top-level declaration, sibling to package) | §16.1, §0.2 |
| External functions | `is external "lib" "sym"` binds a specified host interface. The bare form binds the runtime. | §16.3 |
| Machine intrinsics | `is intrinsic "llvm.name"`; verified-pure ones allowed in packages | §16.9 |
| C callbacks | `callback` signature; value behaves as a typed channel | §16.4 |
| Hardware types | `use Hardware` only inside gateways | §16.3.4 |
| C export | `is exported "symbol"` only; discipline by reachability | §16.8 |
| Hardware arithmetic | Modular (two's complement); shifts mod width | §17.21 |
| Trust premise | Guarantees hold relative to gateway behaviour | §16 |
| Brava-facing API | Pure Brava types only | §16.2, §16.3.4 |
| Layouts | Separate reversible `layout` declaration; `Raw`/`decode`/`encode` gateway-only | §16.11 |
| Caller perspective | Gateway calls look like ordinary function calls | — |
