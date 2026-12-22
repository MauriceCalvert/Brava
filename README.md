> **Work in progress. Version v2.9, pre-1.0.** This is a preview for language designers, verification people and embedded engineers. It is not ready for production use. Issues and discussion are welcome.

# <img src="docs/Logo128.png" alt="Brava logo" height="40"> Brava: proven before it's run

**A language whose compiler must prove that your program cannot fail. The soundness of that proof is itself machine-checked in Lean.**

Most safe languages make a class of bugs rare. Brava refuses to compile a program until every place that could panic has been proven unable to. The analysis that does the refusing is proven sound in Lean 4, with no `sorry`. You write contracts; you do not write proofs.

The specification, the design rationale and the examples can be read with Brava's syntax highlighting at [mauricecalvert.github.io/Brava](https://mauricecalvert.github.io/Brava/).

## Seeing it

Take a score between 0 and 100 and a bonus between 0 and 100:

```brava
type Percent is 0..100

function add_bonus(score: Percent, bonus: Percent) return Percent
is
    return score + bonus
end add_bonus
```

```text
error E_UNPROVEN: in add_bonus: RangeOverflow at return: computed 0..200 against 0..100
```

No test was needed, and nothing was run. State the precondition and the program compiles:

```brava
function add_bonus(score: Percent, bonus: Percent) return Percent
    require score + bonus <= 100
is
    return score + bonus
end add_bonus
```

## Quick links

- **The language in a few pages:** [`docs/tldr.md`](docs/tldr.md)
- **Sample programs:** [`examples/`](examples/README.md), from [`basics/`](examples/basics/README.md) to a [ray tracer](examples/raytracer/README.md) (**[run native brava raytracer in this browser](https://mauricecalvert.github.io/Brava/raytracer-wasm/view.html)**), a [sounding rocket](examples/rocket/README.md), [SHA-256](examples/sha256/README.md), an [order book](examples/orderbook/README.md) and the [hardware set](examples/hardware/README.md)
- **Rationale, specification and rules:** [why each feature is the way it is](docs/rationale/README.md); [the normative specification](docs/spec/00_general.md), chapter by chapter; [every rule id](docs/spec/crossref.md), with the conformance fixtures under [`verification/tests/core/`](verification/tests/core/README.md)
- **The runtime, in Brava:** [`llvm_compiler/Runtime/`](llvm_compiler/Runtime/README.md), and Core, the built-in library, in [`standard_source/`](standard_source/README.md)
- **Verification:** [claims](docs/claims.md), each with its assumptions and the command that checks it; [tightness ledger](docs/tightness.md), how tight each guarantee is today and what closes the gap; [Featherweight Brava](lean/featherweight/README.md), the core calculus and its Lean proofs
- **How Brava's own code is written:** [the engineering laws](docs/engineering_laws.md), eight rules for the compiler, Core and runtime, each with the check that enforces it
- **Platforms:** the compiler runs on, and targets, Windows and Linux on x86-64. Embedded targets are planned, not built: ARM Cortex-M microcontrollers (STM32 and the like), AArch64, and AVR. The specification already requires a program to be accepted or rejected identically on every target (R-00-VERIFY-7).

## What makes Brava different

### Gateways: purity is a place, not an annotation

Brava has no effect annotations to forget or get wrong. Every operation that reaches outside the program is legal only inside a **gateway**: system calls, device registers, foreign functions, CPU instructions, even the fixed-width machine types. A gateway is a top-level declaration beside packages. The compiler marks every function that can reach a gateway as impure and everything else as pure, so the classification cannot lie.

```brava
gateway Port is
    type ByteSequence is List(Byte)
    type PortId is 0..65535
    type ReadLength is 0..65535
    function port_read(port: PortId, length: ReadLength) return ByteSequence
        require none
        ensure  none
    is external
end Port
```

What follows from that:

- **Pure code needs no mocks.** A pure function's outcome is fixed by its arguments, so testing it means inputs in and outputs out. The compiler is free to reorder, memoise or parallelise it.
- **The program's whole contact with the world is a short list a reviewer can read.** Proof stops at gateways and only there. What Brava assumes about them is stated once, as the trust premise (R-16-TRUST-1).
- **Real and simulated hardware are interchangeable.** A gateway is bound to its provider in the build manifest, so swapping a servo drive for a simulated one changes one line and none of the program. Every program in [`examples/hardware/`](examples/hardware/README.md) ships a `…Mocked` provider.

  ```brava
  providers = List(ProviderBinding(consumer = "ServoHw", provider = "ServoHwMocked"))
  ```

- **The boundary cannot fail on bad bits.** Every parameter and return type of a foreign binding accepts every bit pattern. Foreign data enters Brava's ranged types only through a proven or checked conversion, and a foreign function's `ensure` is checked on return (`ForeignFault`).
- **Foreign code stays out of the process.** Application-supplied foreign code runs in its own process and talks to Brava over IPC, without shared writable memory. Brava's own runtime is written in Brava ([`llvm_compiler/Runtime/`](llvm_compiler/Runtime/README.md)), so no C, C++ or assembly ships with a program.

### Every unit is proven, not just the ones you opt in

The prover is part of the language. It runs on the program, its packages and the standard library, and no mode accepts a program without the proof. Its power is fixed exactly by the reference interpreter's proof layer (R-00-VERIFY-7), so every conforming compiler accepts and rejects exactly the same programs on every target. A rejection names the check and the worst case, as in the example above.

### Numbers mean what they say

- **Ranges are the type system.** With `type Percent is 0..100`, a value outside the range cannot be stored, and the compiler picks the machine width.
- **Exact decimals are built in.** With `type Currency is delta 0.01 0.0..999_999.0`, `0.10 + 0.20` is exactly `0.30`.
- **Floating point is bit-identical on every target.** There is no platform `libm`, no reassociation, no fused multiply-add and no fast-math. Overflow and NaN panic instead of becoming values, and `==` on approximate reals is a compile error.

### Whole bug classes cannot be written

- **No undefined behaviour.** Every operation gives either a defined value or a panic, and a logic panic must be proven unreachable.
- **No null.** `@T` is the only optional type, and `NONE` lives only there. The compiler rejects any access that is not guarded by `?`, and narrows the type after the guard.
- **No shared mutable state.** A mutable cannot escape its function, and collections are values (copy-on-write underneath), so iterator invalidation is impossible. Tasks share only channels, which carry immutable values.
- **No leaks.** `with` is mandatory for anything `Releasable`, and theorem T2 proves that every handle is released exactly once.
- **No crash on hostile input.** Malformed input produces an `Err` value, never a panic. The `Parse` package replaces regular expressions with combinators that run in linear time without backtracking, and the JSON, XML and HTML readers collect errors instead of failing.

### Predictable memory, for embedded work

At start-up a program asks the operating system for one memory region, sized in its build manifest, and takes every block from it afterwards. No foreign binding may name an allocator or a memory mapper, so the budget covers every byte. References are reference-counted and cycles cannot be built, so there is no tracing collector and no collection pause. Running out of memory or stack is a defined, catchable panic.

### Small on purpose

Brava has no macros, lambdas, inheritance, implicit conversions, shadowing, per-module operator overrides or exception hierarchies. Keywords are full English words, every block closes with `end` and its name, and type annotations are mandatory. Each construct does one job, so there are fewer cases for the proofs and less for a reviewer to hold in their head. What was left out, and why, is in [`docs/rationale/15_what_was_rejected.md`](docs/rationale/15_what_was_rejected.md).

## Where to start, by what you came for

| You are… | Read |
|---|---|
| **New to Brava** | [`docs/tldr.md`](docs/tldr.md), the language on a few pages; then the small programs in [`examples/basics/`](examples/basics/README.md) |
| **A language designer** | [`docs/rationale/`](docs/rationale/README.md), why each feature is the way it is; [`docs/faq/`](docs/faq/faq_index.md), short answers to "why not X?"; the grammar in [`tree-sitter-brava/brava.ebnf`](tree-sitter-brava/brava.ebnf) |
| **Into verification** | [`docs/claims.md`](docs/claims.md), every claim with its assumptions and the command that checks it; [`docs/tightness.md`](docs/tightness.md); the Lean proofs in [`lean/featherweight/`](lean/featherweight/README.md) |
| **An embedded or safety engineer** | the hardware examples in [`examples/hardware/`](examples/hardware/README.md) (PID servo, Modbus, GPS, power grid, audio, depth camera), each with a mocked device; [`docs/rationale/12_gateways.md`](docs/rationale/12_gateways.md) on how impure code is fenced off; [`docs/rationale/21_floating_point.md`](docs/rationale/21_floating_point.md) |
| **Checking a specific rule** | the normative specification, [`docs/spec/`](docs/spec/00_general.md). Rules carry stable ids such as `R-00-VERIFY-4`; the conformance fixtures in [`verification/tests/core/`](verification/tests/core/README.md) sit in one directory per rule id |

## What is proven, and where

[`lean/featherweight`](lean/featherweight/README.md) is the reference interpreter of Brava's core calculus and the subject of its proofs. Seven theorems are proven there, with no `sorry` and only Lean's standard axioms:

| | Theorem | In words |
|---|---|---|
| T1 | Type safety | An accepted program never gets stuck. |
| T2 | Exactly-once release | Every `Releasable` is released exactly once: no leak, no double free. |
| T3 | Determinism | The outcome depends only on the gateway calls the run actually makes. |
| T4 | No shared mutable state | Mutable data is never aliased, so data races cannot be written. |
| T5 | `mutable` is only a speed-up | Rewriting in place preserves the program's meaning. |
| T6 | Compile time equals run time | A compile-time evaluation gives the result the program would give at run time. |
| T7 | No logic panics | A proven program never ends in a logic panic: no overflow, no out-of-range index, no failed `require`. |

The compiler's own prover (the `E_UNPROVEN` above) runs on every user unit by default. It is a rule of the language (R-00-VERIFY-4), not an optional tool. Its answers are cross-checked against the Lean prover: on the current corpus, 143 units agree with 0 disagreements.

## Related work

Brava belongs to the Wirth and Ada lineage ([`docs/rationale/24_brava_vs_ada.md`](docs/rationale/24_brava_vs_ada.md)) and owes SPARK a great deal. The differences below are specific and can be checked. None of them says that Brava is the more mature tool.

| | Ada / SPARK | Rattle | Brava |
|---|---|---|---|
| Surface | Ada | Rust-like, dependently typed | Wirth/Ada-like, ranges as types |
| Who writes the proof | Mostly automatic (SMT), opt-in per subprogram | The programmer (or an AI), in the AnTT proof assistant | Nobody: contracts only, checked by a fixed analysis on every unit |
| Soundness of the checker | SMT solvers are trusted | AnTT checker trusted | Analysis proven sound in Lean over a core calculus |
| Compiler | Trusted | Verified backend down to x86 bytes; frontend trusted | Trusted (Go front end + LLVM) |
| Escape hatches | `Unchecked_*`, `pragma Suppress`, mixing with full Ada | C calls axiomatised by their contracts | None in ordinary code; foreign calls confined to gateway packages |

Rattle proves more about the compiled executable than Brava does. Brava's bet is different: a fixed, proven-sound analysis that needs no proof scripts, so a reviewer only has to read short contracts. This matters most when the code itself was written by an AI.

## What Brava does not claim

A claim about proofs has to say where the proofs stop.

- **The compiler is not verified.** `bravac` (written in Go) and LLVM are trusted. The theorems concern the core calculus, the prover and the Lean interpreter, not the machine code that is emitted.
- **The translation to the core is partial, and this is the largest gap.** The theorems cover the units that translate to the core: 468 of 592 sampled library and corpus units, and 10 of the 41 example units. The rest stop at a bounded rejection (`E_CORE_UNSUPPORTED`). The Go prover still runs on every unit regardless.
- **The trusted base is explicit.** What gateways return (the oracle) and the maths kernels ([`MathAxioms.lean`](lean/featherweight/Featherweight/MathAxioms.lean)) are assumed, and they are written down as assumptions.
- **Pre-1.0, two targets.** Windows and Linux on x86-64. Networking and TLS are still being built. There is no certification history comparable to SPARK's.

The full list, with the assumption behind each claim, is in [`docs/claims.md`](docs/claims.md).

## Questions we would like argued

- Is "ranges as the type system plus a fixed interval analysis" expressive enough for real embedded code, or does it reject too many correct programs? A rejected program you think should pass is the most useful issue you can file.
- Is confining every impure call to declared gateway packages workable in practice, and is the trust premise about what gateways return (R-16-TRUST-1) stated tightly enough?
- What in [`docs/claims.md`](docs/claims.md) do you not believe? Each claim names the command that checks it.

## Building

You need Go (1.22 or later) and the LLVM tools `opt` and `llc`, plus `lld-link` and `llvm-dlltool` on Windows or `ld.lld` on Linux, on the `PATH`.

```text
build.bat          # Windows
./build.sh         # Linux
```

This builds `bravac` into `llvm_compiler/bin/`, the verification tools into `verification/bin/`, and the runtime. To run the conformance fixtures of some rules, list their directories in a file, one per line, and pass it to `brava-verify`:

```text
verification/bin/brava-verify --layer core --subset rules.txt
```

The Lean proofs build with `lake build` in `lean/featherweight/`, using the toolchain pinned in `lean-toolchain`.

## Repository layout

| Path | Contents |
|---|---|
| `docs/spec/` | The normative specification, chapter by chapter, and the library reference in `docs/spec/library/` |
| `docs/rationale/`, `docs/faq/` | Why things are as they are; short answers to "why not X?" |
| `standard_source/` | Core, the built-in library, in Brava |
| `llvm_compiler/` | `bravac`: scanner, parser, checker, prover, lowering to LLVM IR; `Runtime/` is the runtime in Brava |
| `verification/` | `brava-verify` and the conformance fixtures, one directory per rule |
| `lean/featherweight/` | The core calculus, its interpreter and the theorems T1 to T7 |
| `tree-sitter-brava/` | The authoritative grammar (EBNF) and a tree-sitter parser |
| [`examples/`](examples/README.md) | Worked programs, from [`basics/`](examples/basics/README.md) to a [ray tracer](examples/raytracer/README.md) (**[run native brava raytracer in this browser](https://mauricecalvert.github.io/Brava/raytracer-wasm/view.html)**), a [sounding rocket](examples/rocket/README.md), [SHA-256](examples/sha256/README.md), an [order book](examples/orderbook/README.md) and the [hardware set](examples/hardware/README.md) |
| `vscode-brava/`, `tools/` | Editor support, syntax highlighting, the documentation-site builder |

This repository is exported from a private development tree at each release; its history is one commit per release.

## Licence

The software is licensed under the [Apache License 2.0](LICENSE); the
documentation (specification, rationale, FAQ and the other prose documents)
under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The
[NOTICE](NOTICE) file says which is which and credits the published
work the Math kernels rest on.
