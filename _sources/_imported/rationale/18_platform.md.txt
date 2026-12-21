# 18. Platform is build-time; Environment is runtime

The `Platform` package (§17.27) and the `Environment` package
(§17.17) are both impure-looking from a casual reading, but they
serve different purposes and live on opposite sides of an important
line. This chapter explains the line and why the spec puts each on
the side it does.


## 1. The two packages

`Platform` describes the **target of compilation**. When you build
a Brava program for Windows on x86_64, `Platform.OS = Windows` and
`Platform.ARCHITECTURE = X86_64` in the resulting binary. These
values are decided when the compiler runs and are compiled into
the binary as constants. They cannot change while the program
runs. Reading `Platform.OS` is free; cases on it are dead-code-
eliminated; only the matching arm reaches the executable.

`Environment` exposes process state at runtime: environment
variables, eventually working directory, hostname, etc. These can
change between program runs (you set a different env var) and in
some cases during a run. Reading `Environment.env("HOME")` is a
real call into the operating system through a gateway.

Both look like "platform-ish" names. The split is intentional and
load-bearing.


## 2. Why `Platform` is compile-time, not a runtime call

A reasonable competing design: `Platform.os()`, `Platform.arch()`,
`Platform.endian()` as runtime functions returning the answer.

The problem with the runtime version:

1. **Branches don't optimise away.** `if Platform.os() == Windows`
   stays in the binary, costs a comparison every time it runs, and
   prevents the compiler from eliminating Linux-specific code on
   Windows builds.
2. **Cross-compilation gets confused.** `Platform.os()` returning
   the answer at runtime means "where this program is running",
   which on a cross-compiler test rig might be the *host* by
   accident if the runtime function looks at the wrong place.
   Compile-time substitution forces the question to be "what
   target was this compiled for", which is unambiguous.
3. **Some answers are unknowable at runtime.** Whether the build
   assumed AVX2 (`HAS_AVX2`) is a property of the binary, not of
   the CPU it runs on. A binary built without AVX2 may run on a
   CPU that has AVX2; that doesn't make `HAS_AVX2 = TRUE` for the
   binary's purposes — the compiler emitted no AVX2 instructions.
4. **It encourages branching where source-file substitution is
   cleaner.** Many gateway concerns (clock, file paths, threading
   primitives) are best handled by per-platform source files
   selected at build time, not by a runtime branch in a single
   file. A compile-time `Platform` value composes naturally with
   that pattern; a runtime call doesn't.

By making `Platform` a set of compile-time constants, the
compiler's existing CTE machinery does the right thing: dead code
disappears, ambiguity disappears, runtime cost disappears.


## 3. Why `Environment` is runtime

The same questions, the other way around:

1. **The values genuinely vary at run.** `HOME`, `PATH`, custom
   configuration variables — these are decided by whoever launched
   the process, not by whoever compiled it. A constant would lie.
2. **They are a side-channel into the program.** Reading them is
   inherently impure; the value depends on the surrounding
   process, not on the program's arguments. That is exactly what
   the gateway boundary exists for.
3. **They can be missing.** `Environment.env(name)` returns `@String`
   so the absence of a variable is structurally visible. A
   compile-time constant cannot represent "maybe set, maybe not".

`Environment` is therefore a normal impure runtime package built
on a gateway, with `Result`-typed or `@T`-typed returns where
appropriate.


## 4. The line in one sentence

If the answer is fixed by the build, it lives in `Platform`. If
the answer can change without recompiling, it lives in
`Environment` (or whichever runtime package owns the relevant
domain).

Concrete tests:

- "Is this Windows?" — fixed by build → `Platform.OS`.
- "What is `HOME`?" — varies per launch → `Environment.env("HOME")`.
- "Is the path separator `\`?" — fixed by build → `Platform.PATH_SEPARATOR`.
- "What is the working directory?" — varies during run → runtime
  call (Environment or File, when added).
- "Does this build assume AVX2?" — fixed by build → `Platform.HAS_AVX2`.
- "Does the actual CPU have AVX2 right now?" — varies per host →
  `Hardware.cpu_features` (a separate runtime API, kept distinct
  from `Platform`).
- "What is the cache line size?" — fixed by target →
  `Platform.CACHE_LINE_BYTES`.
- "What is the hostname?" — varies per host → runtime call.

The cache-line case shows the rule clearly. A binary compiled for
ARM64 will run on machines with various microarchitectures, but
within ARM64 the convention `CACHE_LINE_BYTES = 64` holds for the
purposes of the build's cache-padding decisions. A more precise
runtime value, if ever needed, lives in a separate
`Hardware.cpu_features` API and does not contradict the
`Platform` constant.


## 5. Why this distinction matters more than it first looks

Lots of bugs in cross-platform code come from confusing these two:

- **The "tested on my machine" failure.** A program reads its
  config from `Environment.env("CONFIG_DIR")` to decide whether
  to use Windows-style or POSIX-style paths. Works for the author;
  fails for any user with a different env. The right fix is to
  use `Platform.PATH_SEPARATOR` for path construction (it's known
  at build time) and reserve `Environment` for genuinely-runtime
  things.
- **The "my CI is broken" failure.** A program does
  `if env_or("OS", "linux") == "windows"` and the CI rig sets
  `OS=Windows_NT`. The right fix is `Platform.OS == Windows` at
  build time.
- **The "phantom AVX-512" failure.** A program does
  `if cpu_has_avx512()` (a runtime check) and dispatches to an
  AVX-512 routine, but the build never included AVX-512 codegen
  because `min_cpu = x86_64_v3`. The runtime check returns true
  on a fancy host; the dispatch crashes with an illegal
  instruction. The right fix is to be explicit about which
  `Platform.HAS_AVX*` was assumed at build, and only do runtime
  detection over and above that minimum baseline.

In every case the bug is the same: deployment configuration was
allowed to override a build-time decision, or vice versa. The
package split makes the right answer easy to find.


## 6. The build manifest is the single source of truth

Both gateway file selection and `Platform` constants flow from the
target triple in the build manifest. The manifest cannot
contradict itself: if the triple says Linux, you cannot link a
Windows clock gateway file, and `Platform.OS = Linux` follows by
construction. This invariant is normative; tooling that derives
either from a different source is a bug.

The corollary: `Platform` is consulted only at compile time, never
at compiler-runtime to make decisions about the user's program.
The compiler binary has its own internal target descriptor; it
does not import `Platform` from user-space. This avoids
self-hosting circularity (Phase 3) — the compiler-being-built and
the compiler-doing-the-building are independent on this point.

**Where the manifest lives**. The manifest used to be found as
`./manifest.brava` in the working directory, else synthesised with no
providers, a console sink, the host's triple and default limits. The
same source and command could then build different programs depending
on where the command ran: a different target, sink, provider set or
compile-time limit, with nothing in the tree to say which. Since the
target, the providers, the floor sink and the compile-time limits all
live in the manifest, its location must be as deterministic as the
source. It is now `manifest.brava` in the source root, beside the
entry-point file (§14.3, R-14-MANIFEST-13). A project without one does
not build (R-14-MANIFEST-14); the synthesised default — and the host
triple — survive only for a single-file script, where there is no tree
to hold a manifest. A manifest must name its target (R-14-MANIFEST-15),
and every artefact records the digest of the manifest it was built with
(R-14-MANIFEST-16), so two binaries can be shown to share one
configuration.


## 7. The scope of `Platform`

`Platform` answers one question: "what was this compiled for". Every
member is a compile-time constant of the build target — OS, CPU
family, word size, endian, pointer width. The list in §17.27 is
closed for v1 and treated like adding a keyword.

Adjacent concerns live in their own runtime packages:

- **System info** — hostname, IP addresses, CPU model strings — is
  runtime data and lives in runtime packages.
- **Runtime CPU feature detection** beyond the build baseline lives
  in `Hardware.cpu_features`, with different semantics and
  different consumers.
- **Configuration** lives in `Environment`, files, and command-line
  arguments, where values can change between runs.

The split keeps each surface coherent: `Platform` for what the
binary knows about itself, the runtime packages for what the
running program discovers about its environment.


## Summary

| Question | Package | Why |
|---|---|---|
| What OS am I targeting? | `Platform` | Decided at build, doesn't change. |
| What CPU features did the build assume? | `Platform` | Decided at build, doesn't change. |
| What path separator do my outputs need? | `Platform` | Decided by target. |
| What's the value of `HOME`? | `Environment` | Set by the launching shell. |
| What CPU features does the host have right now? | `Hardware.cpu_features` (runtime) | Varies per host, distinct from build assumption. |
| What's the working directory? | Runtime call | Varies during execution. |

If a value is decided when the compiler runs, it goes in
`Platform`. If a value is decided when the program runs, it goes
in `Environment` (or another runtime package). The two are
deliberately not the same package.
