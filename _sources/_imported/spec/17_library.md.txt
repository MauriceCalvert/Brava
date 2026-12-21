# 17. Standard library

*Normative specification. For design rationale, see [`rationale/06_collections_and_iteration.md`](../rationale/06_collections_and_iteration.md) and [`rationale/11_error_handling.md`](../rationale/11_error_handling.md).*

All standard library packages are written in brava unless they are built on
gateways. Each package is Core tier or gateway tier (§0.2.2, R-00-TIER-1);
its section states which, and a package named Core tier that does not
compute as Core tier is `E_CORE_TIER` (R-00-TIER-3).

## 17.0 Core

`Core` is the universe-scope prelude package. Its contents are
language-level built-ins — implicitly available in every compilation
unit without `use Core`. The package wrapper is the namespace through
which the same names are reachable as `Core.X` for explicit
qualification.

Core's surface is normatively defined in earlier chapters; this
section is the cross-reference index.

**Scalar built-in types** (chapter 2): `Integral` (§2.2; written only
in parameter and return types), `Boolean`. **Text** (chapter 3):
`CodePoint`, the `code` enumeration of every Unicode scalar value
(R-02-CODE-2), and `String`, `Core`'s name for `List(CodePoint)`
(R-03-STRING-1), whose `List` operations need no `use Collections`.
The reserved
constants `TRUE`, `FALSE`. (`NONE`, the empty-reference literal, is
`Memory`'s, §17.9: writing it needs `use Memory`, R-08-DEF-1. The
references that `Iterator(T).next` and `T'try` return may be received
and passed on without it, R-12-PRELUDE-2.) **Standard declarations:**
`type Byte is 0..255` (§2.6) — an ordinary range type declared in
`Core`, not a built-in; `type ExitCode is 0..255` — the process exit
code returned by `main` (§14.1) and by panic sinks (§15.8.1). **Named
number:** `MAX_LENGTH = 2 ** 32`, the length bound of every collection
and `String` (R-07-COLL-6).

**Result type** (chapter 11 §11.7, §17.7 below): `Result(T, E)` for
success-or-error returns.

**Standard contracts** (chapter 6 §6.4): the six contracts every
type may implement to opt into language-level operations.

- `Equatable` — `==`, `<>` derived.
- `Comparable` — `<`, `>`, `<=`, `>=` derived from `<`.
- `Formattable` — `to_string` for f-strings and the format pipeline.
- `Releasable` — `release` for `with`-block resource handoff.
- `Iterable(T)` — `iterator` returning a fresh `Iterator(T)`.
- `Iterator(T)` — `next` returning `@T`, `NONE` for exhaustion.

**Type attributes** (chapter 2 §2.9): compile-time queries on a
type. The surface syntax `T'attr` is sugar for `Core.attr(T)`. Every
call folds to a constant at the use site.

| Attribute | Source-syntax sugar | Returns |
|-----------|---------------------|---------|
| `code(v)`, `code(T, n)` | `m'code`, `T'code(n)` | `code` enumerations: a member literal's number; the member numbered `n` (static: checked, `T`; run-time: `@T`) (R-02-CODE-3) |
| `count(T)`   | `T'count`   | cardinality of `T` (compile error on infinite / approximate) |
| `digits(T)`  | `T'digits`  | decimal precision (exact-decimal / approximate only) |
| `first(T)`   | `T'first`   | smallest representable value (compile error on `Integral`) |
| `last(T)`    | `T'last`    | largest representable value |
| `name(v)`    | n/a         | literal-only: source name of an enum variant |
| `ordinal(v)` | n/a         | literal-only: 1-based variant position |
| `range(T)`   | `T'range`   | the compile-time range `first..last` |
| `try(T, x)`  | `T'try(x)`  | run-time, total: `@T`, the value if it fits `T`, else `NONE` (R-02-ATTR-12) — the one attribute that does not fold |

`Discrete.image` and `Discrete.ordinal` (§17.6) are the runtime
counterparts of `name` and `ordinal` for non-literal arguments.

## Packages

Each package is specified in its own file under `library/`; section
numbers and rule IDs are those of this chapter.

| Section | Package |
|---|---|
| §17.1 | [Collections](library/collections.md) |
| §17.2 | [Query](library/query.md) |
| §17.3 | [String and StringOps](library/stringops.md) |
| §17.4 | [Math](library/math.md) |
| §17.4a | [Bits](library/bits.md) |
| §17.5 | [Format](library/format.md) |
| §17.6 | [Discrete](library/discrete.md) |
| §17.7 | [Result type](library/result.md) |
| §17.8 | [Concurrency and Task](library/concurrency.md) |
| §17.9 | [Memory](library/memory.md) |
| §17.10 | [Io](library/io.md) |
| §17.11 | [File](library/file.md) |
| §17.12 | [Net](library/net.md) |
| §17.13 | [Args](library/args.md) |
| §17.14 | [Time and Clock](library/clock.md) |
| §17.15 | [Testing](library/testing.md) |
| §17.16 | [Pseudorandom and Random](library/random.md) |
| §17.17 | [Environment](library/environment.md) |
| §17.18 | [TimeZone](library/timezone.md) |
| §17.19 | [Uuid](library/uuid.md) |
| §17.20 | [Hash](library/hash.md) |
| §17.21 | [Hardware](library/hardware.md) |
| §17.22 | [Parse](library/parse.md) |
| §17.23 | [Html](library/html.md) |
| §17.24 | [Xml](library/xml.md) |
| §17.25 | [Json](library/json.md) |
| §17.26 | [Panic](library/panic.md) |
| §17.27 | [Platform](library/platform.md) |
| §17.28 | [Crypto](library/crypto.md) |
| §17.29 | SystemManifest (not part of this release) |
| §17.30 | [Utf8](library/utf8.md) |
| §17.31 | [BuildManifest](library/buildmanifest.md) |
| §17.32 | [Layout](library/layout.md) |
| §17.33 | [Process](library/process.md) |
| §17.34 | [Ascii](library/ascii.md) |
| §17.35 | [Streams](library/streams.md) |
| §17.36 | [Locale](library/locale.md) |
| §17.37 | [Logging](library/logging.md) |
| §17.38 | [Tracing](library/tracing.md) |
| §17.39 | [Service gateways](library/service.md) |
| §17.40 | [Sql](library/sql.md) |
| §17.41 | [Shell](library/shell.md) |
| §17.42 | [Inflate](library/inflate.md) |
| §17.43 | [Base64](library/base64.md) |
| §17.44 | [Image](library/image.md) |
| §17.45 | [ImageCodec](library/imagecodec.md) |
| §17.46 | [Drawing](library/drawing.md) |
| §17.47 | [Svg](library/svg.md) |
| §17.48 | [Kernel](library/kernel.md) |
| §17.49 | [Display](library/display.md) |
| §17.50 | [HttpServer](library/httpserver.md) |
| §17.51 | [Si](library/si.md) — the SI units, prefixes and exact constants |
| §17.52 | [Customary](library/customary.md) — imperial and US customary units |
| §17.53 | [Information](library/information.md) — bits, octets and their prefixes |
| §17.54 | [Level](library/level.md) — level scales and decibel conversions |
| §17.55 | [Codata2022](library/codata2022.md) — the measured physical constants of the 2022 CODATA adjustment |
| §17.56 | [Number](library/number.md) — numbers and quantities read from text |
