## 17.27 Platform

<!-- R-17-PLAT-1, normal -->
The `Platform` package describes the build target. Every
member is a compile-time constant or a compile-time type
attribute. Reading `Platform.OS` is free; cases on
`Platform.OS` are dead-code-eliminated during lowering, so
only the matching arm reaches the binary.

<!-- R-17-PLAT-2, normal -->
`Platform` describes the **target** of compilation, not the host
running the compiler. When cross-compiling Windows → Linux,
`Platform.OS = Linux` in the compiled output. The compiler's own
host facts are never exposed to user source.

`Platform` is for build-time facts. Anything that varies during
program execution — working directory, hostname, environment
variable, screen resolution — belongs in the runtime packages
`Environment`, `Net`, `Display`, etc.

```brava
package Platform is
public

    type ByteSize is 0..MAX_LENGTH

    # Target identity
    type OperatingSystem is
        (Windows, Linux, Macos, Freebsd, EmbeddedNone)
    type Architecture is
        (X86_64, Arm64, Riscv64, X86_32, Arm32)
    type Endian is (Little, Big)

    OS:                      OperatingSystem
    ARCHITECTURE:            Architecture
    ENDIAN:                  Endian

    # Memory and cache geometry
    PAGE_BYTES:              ByteSize
    CACHE_LINE_BYTES:        ByteSize

    # Filesystem and text conventions
    PATH_SEPARATOR:          String
    LINE_ENDING:             String
    MAX_PATH_BYTES:          ByteSize
    FILENAME_CASE_SENSITIVE: Boolean

    # Minimum-baseline CPU features the build assumes are present.
    # These reflect the build profile (e.g. min_cpu = x86_64_v3),
    # not the host CPU. For runtime feature detection on a CPU
    # richer than the baseline, see Hardware.cpu_features.
    HAS_AVX2:                Boolean
    HAS_AVX512:              Boolean
    HAS_NEON:                Boolean
    HAS_AES_NI:              Boolean

    # DMA coherence assumed by the build target. TRUE on x86-64 with
    # PCIe and on most server-class ARMv8; FALSE on some embedded
    # ARMv8 SoCs. The compiler dispatches DmaCommand.Flush /
    # Invalidate accordingly.
    DMA_COHERENT:            Boolean

end Platform
```

Type attributes provided alongside `Platform` (`'bits`, R-02-ATTR-13,
on the relevant `Hardware` types, and therefore usable only inside
gateways, R-16-HWTYPE-1):

| Attribute | Result | Comment |
|---|---|---|
| `Hardware.Pointer'bits` | 32 or 64 | Address width on the target |
| `Hardware.CInt'bits`   | 16 or 32 | C `int` width for ABI calls |
| `Hardware.CLong'bits`  | 32 or 64 | LP64 vs LLP64 discriminator |

Notes:

<!-- R-17-PLAT-3, structural -->
- The build manifest's target triple is the single source of truth.
  Both per-platform gateway file selection (e.g.
  `clock_gateway_windows.brava` vs `clock_gateway_posix.brava`) and
  the values of `Platform` members derive from the same triple. The
  manifest cannot override one without the other.
- Members are compile-time constants. Substitution happens at
  parse-into-AST time exactly like any other public CTE'd constant,
  so case dispatch on `Platform.OS` is dead-code-eliminated. There
  is no runtime cost.
<!-- R-17-PLAT-4, structural -->
- The list of members is closed for v1. Additions are spec changes.
- User code branching on `Platform.OS` becomes the equivalent of
  C's `#ifdef`. The legitimate users are gateway authors selecting
  per-OS implementations within a single file; portable utility
  libraries (paths, line endings); and the floor sink (§15.8.6).
  Higher-level user code should remain platform-agnostic.
- For runtime CPU-feature detection on a host with capabilities
  beyond the build baseline (e.g. AVX-512 available even though
  the build only requires AVX2), see `Hardware.cpu_features` —
  a separate runtime API kept distinct from `Platform`.
<!-- R-17-PLAT-5, robust -->
- `TaskLocal` is a name reserved for future use. v1 does not provide
  user-defined task-current state; the closed family in §13.2.3 is
  the only such mechanism. See [`docs/rationale/17_task_current_state.md`](../../rationale/17_task_current_state.md).
