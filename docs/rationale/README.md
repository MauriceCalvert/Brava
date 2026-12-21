# Brava Rationale

Why the language looks the way it does. One file per topic, ordered roughly
from foundations outward. Each chapter states a problem, reviews what other
languages did, records what Brava chose, and explains why.

## Chapters

|  # | Topic | Covers |
|----|-------|--------|
| 01 | [Philosophy](01_philosophy.md) | Purity, compiler-chosen representation, structural safety, Swiss lineage |
| 02 | [Types and ranges](02_types_and_ranges.md) | Range types, `Integral`, `Byte`, exact and approximate reals, `Numeric` |
| 03 | [Values and mutation](03_values_and_mutation.md) | Immutable-by-default, rebinding, the `mutable` loan, dead-value optimisation |
| 04 | [References and cycles](04_references.md) | `@Element`, `NONE`, `?`, the ID pattern |
| 05 | [Functions](05_functions.md) | Declarations, nested functions, yield, multi-return, group construction |
| 06 | [Collections and iteration](06_collections_and_iteration.md) | `List`/`Set`/`Map`/`PriorityQueue`, fresh-iteration `Iterable`, query chains |
| 07 | [Syntax and operators](07_syntax_and_operators.md) | Compound statements, rejected keywords, 10-tier precedence, explicit conjunction |
| 08 | [Naming and conventions](08_naming_and_conventions.md) | Casing rules, unique names within a function, declarations at point of use, structural contracts |
| 09 | [Packages and modules](09_packages.md) | Zones, `use`, aliasing, `main`, acyclic import graph, the namespace as the source tree |
| 10 | [Concurrency](10_concurrency.md) | Channel ends `Sender(Element)` / `Receiver(Element)`, the `Task` package, `panic_to` (cancellation in Chapter 20) |
| 11 | [Error handling](11_error_handling.md) | Three tiers, typed panic, `Result`, `try`/`when panic`, `Releasable`/`with` |
| 12 | [Gateways](12_gateways.md) | Pure/gateway boundary, callbacks as channels, C interop |
| 13 | [Time and clocks](13_time.md) | `Instant` and `Timestamp`, one unsigned microsecond `Duration`, waits on monotonic time, leap-second table, mock time |
| 14 | [Structured text](14_structured_text.md) | Parse, Utf8, Html/Xml/Json |
| 15 | [Rejected alternatives](15_what_was_rejected.md) | Catalogue of the alternatives to each design decision and why Brava does not adopt them |
| 16 | [Safety by construction](16_safety_by_construction.md) | Class field immutability, sendable predicate, Releasable confinement |
| 17 | [Task-current state](17_task_current_state.md) | Closed five-package family, `Task.start` snapshot, `panic_to` |
| 18 | [Platform](18_platform.md) | Compile-time `Platform` vs runtime `Environment` |
| 19 | [No live upgrade](19_no_live_upgrade.md) | Brava is for restart-tolerant programmes; BrOS escape hatch |
| 20 | [Async preemption](20_async_preemption.md) | Stack-map preempt, `TaskScope`, `Task.kill`, runtime-delivered cancellation |
| 21 | [Floating-point semantics](21_floating_point.md) | Absolutely strict; source-observable order preserved; NaN and ±∞ proven absent; correctly rounded maths |
| 22 | [Postconditions, not docstrings](22_postconditions.md) | `ensure` clauses; documentation as structural surface |
| 24 | [Brava versus Ada](24_brava_vs_ada.md) | Four structural divergences from Ada (purity, mutable state, collections, errors) |
| 25 | [Sorting](25_sorting.md) | `List.sort`: cost model, in-place stable merge kernel, codegen, and the correctness/verification record |
| 26 | [Integer division](26_integer_division.md) | Why quotient/remainder are named functions, why Euclidean, what was rejected |
| 27 | [Featherweight Brava](27_featherweight_brava.md) | The formal core of sequential Brava: values, constructs, translation, theorems T1–T7, Lean-first proof plan |
| 28 | [Ascii](28_ascii.md) | A byte-stored text type: representation shared with `String`, conversions, bounded form, layout |
| 29 | [Core and gateway tiers](29_core_and_gateway_tiers.md) | Computed unit tiers, the determinism line, task and channel split, mixed-package split, how Core reaches the runtime |
| 30 | [Purity and effects](30_purity_and_effects.md) | Two purity classes and the effect analysis |
| 31 | [Incompleteness](31_incompleteness.md) | Rice's theorem accepted: sound by rule, incomplete by consequence, and the obligations that follow |
| 32 | [Prover certificates](32_prover_certificates.md) | The Go prover is untrusted: the Lean analysis re-checks every unit, hash-bound verdicts, hints that only select |
| 33 | [Translation validation](33_translation_validation.md) | Per-compile Lean check of the emitted LLVM IR against the core term through the OIR, certificates, op table, mutant gate |
| 34 | [Out-of-process service gateways](34_service_gateways.md) | Provider selection, transport and protocol boundaries, and failure traces |
| 35 | [Running programs](35_process.md) | `Process` and `Shell`: neutral model over platform providers, exact argv, containment, a child reached through channels and remote links |
| 36 | [Network peers](36_network_peers.md) | `Net`: a connection as a channel pair, authenticated remote links between Brava programs, datagrams as messages |
| 37 | [Units of measure](37_units_of_measure.md) | A unit as a clause of the numeric type, exact derived conversion with `to`, points and scales, the radian as a base unit; specified, not yet implemented |
| 38 | [Modular scales](38_modular_scales.md) | A scale that is a circle: total moves, named differences (`ahead`, `nearest`), no order, cyclic enumerations, a storage order for keys; specified, not yet implemented |

## How to read this

A canonical rationale in the Ada tradition answers two questions for every
feature: *what problem does it solve?* and *why this answer rather than that
one?* Brava's audience is programmers with decades of experience who want to
know the reasoning, not just the rules. Every chapter is self-contained but
cross-references others where a decision depends on another being in place.
Spec section numbers in the form §N.M point into `docs/spec/`.
