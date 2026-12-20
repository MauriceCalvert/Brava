# What Brava guarantees, and what it assumes

Claims document for an outside reader. Every claim is stated so that it can be shown false, with its assumptions and the command that checks it. Version v2.9. Rule ids refer to `docs/spec/`; theorem names refer to `lean/featherweight`. Items marked **[re-verify]** were stated before the current version and have not yet been re-checked against it.

The [tightness ledger](tightness.md) records the coverage audit, current assurance levels, and the checks still needed.

## 0. What "absolute" means here

The aim is an absolute guarantee: a statement that holds without exception, proven, with nothing left to chance. Three things bound what that can honestly mean, and the documents state them so that no claim reaches past them.

1. **Absolute relative to a stated model.** A theorem is certain about its model: the core semantics, the instruction-set model, the oracle contract. The gap between a model and the physical machine (a flipped bit, a faulty part, a power glitch) cannot be closed by proof. Brava drives that gap to a minimum, states it per target, and never leaves it implicit. Every claim is of the form "if the model holds, then ...", and the list of what the model assumes is complete and short.
2. **Soundness is absolute; completeness is not** (rationale 31). No procedure decides every property of every program (Rice's theorem). Brava takes the safe side: a program is accepted only when the proof succeeds, so an accepted program is guaranteed, and a correct program the prover cannot yet prove is rejected (`E_UNPROVEN`) with the unproven site named. Guarantees never weaken; the set of provable programs grows.
3. **The specification is outside any proof.** A proof shows the program meets the specification, never that the specification says what was meant. The answer is validation: short human-reviewed contracts, executable fixtures for every rule, and independent review with its record published ([tightness ledger](tightness.md), row 18).

## 1. The claim in one paragraph

An accepted Brava program reaches no logic panic. The compiler's prover refuses to accept a program unless every site that could raise one is proven not to. Soundness of that refusal is a theorem in Lean over a core calculus, with no `sorry` and only standard axioms. Every claim below holds only for programs whose units translate to that core, under one named trust premise about the outside world. Section 5 says which units do not yet translate.

## 2. Claims, each with its assumptions

**C1. No logic panics (T7, `Core.t1_t7`).** A program the proof layer accepts is never stuck and never begins a logic panic (R-15-CAT-6). Every run ends normally, by a resource panic or user payload, by `ForeignFault`, or does not end.
- *Assumes:* the gateway trust premise (R-16-TRUST-1); a `main` with no parameters and no `require`; the proof analysis fixed exactly by the reference interpreter (R-00-VERIFY-7), proved construct by construct for the interval analysis the core has (declared ranges, narrowing by `if` and `case`, loop invariants, presence, typed positions).
- *Hostile input:* all input is assumed maximally malicious (adaptive, with full knowledge of the source, choosing the worst case; rules R-00-INPUT-1 to R-00-INPUT-7). A failure that untrusted input can trigger is an `Err` value, never a panic, so C1 covers hostile input too. The `Net` package's threat model fixes a limit and a fixture for every surface it parses; the other input-consuming packages are not yet audited ([tightness ledger](tightness.md), row 6).
- *Does not say:* that the program terminates, or that it does what its author meant. Resource exhaustion (`AllocationFailure`, `StackExhausted`) is a defined, catchable panic, not a logic panic.

**C2. Type safety (T1, `Core.t1`).** An accepted program never reaches an undefined state: each step continues, returns a value of the right type, or panics. This is the statement that Brava has no undefined behaviour.

**C3. Exactly-once release (T2, `Core.t2`).** On every run that ends, by normal return, caught panic or escaping panic, every handle is released exactly once and none is used after release. Resource leaks and double close are impossible for accepted programs.

**C4. Determinism (T3, `Core.t3`).** Given the values gateway calls return, the outcome is fixed. It depends on the oracle only through the gateway calls the run actually makes. Pure code needs no mocking.

**C5. No shared mutable state (T4, `Core.t4`).** A value contains no mutable location and no handle unless its type says so; sending a handle-free value shares nothing. Data races on shared mutable state cannot be written.

**C6. `mutable` changes only speed (T5, `Core.Deloan.t5`).** Rewriting every loan of a handle-free value as an ordinary returned parameter, and deleting every other `mutable`, gives the same outcome, owner table and gateway log, for premises that hold of translated Brava (`Clean`, decided by `cleanB`).
- *Does not say:* anything about runs that do not end; the converse direction is not claimed.

**C7. Compile time equals run time (T6, `Core.t6`).** A package constant has the value the same expression gives at run time.

**C8. Numerics.** Declared ranges are enforced at every binding (R-00-VERIFY-4). Floating-point results are bit-identical across targets: no platform `libm`, no reassociation or fused multiply-add, no infinities or NaN as values.
- *Assumes:* the Math kernel axioms listed in `lean/featherweight/Featherweight/MathAxioms.lean`, which are the trusted base for transcendental functions (R-17-MATH-15). Opting out is `library_axioms = Refused` **[re-verify]**.

**C9. Memory.** No read, write or free of freed storage on any path (L1); storage is freed when its last holder drops it (L2); no in-place update is observable (L3). Enforced by seven ownership checks (W1 to W7) on every build, whose design document is not yet published, and by the Lean theorems for the ownership validator **[re-verify]**.
- *Open:* the refinement T8a and the invisibility theorem T8d are not closed; concurrency, closures, `Releasable` values and the release-queue bound lie outside the model **[re-verify]**.

## 3. The trust premise

All seven theorems, T1 to T7 (claims C1 to C7 above), assume one premise about the outside world (R-16-TRUST-1): a gateway returns a value of its declared, handle-free result type within that type's bounds, a fresh handle for a handle result, or `ForeignFault`. Hardware and operating-system operations, and the platform's float intrinsics, enter the proofs as named oracle or axiom entries, never as proven code. A wrong oracle answer is outside every claim.

## 4. The trusted base, in full

- **Lean's kernel** and the standard axioms it reports (printed by `Featherweight/Audit.lean`).
- **LLVM and the linker.** `bravac` (Go) and LLVM produce the machine code; neither is verified. The theorems are about the core calculus and the prover; the emitted code is covered by tests and by differential checks against the Lean interpreter, not by proof.
- **The oracle and the Math axioms** (section 3).
- **The emitter's arithmetic and logic**, covered by tests, while the ownership output is checked by W3 **[re-verify]**.
- **Foreign code**, which by contract keeps no Brava value, and the platform's atomic operations **[re-verify]**.
- **The processor and operating system**, including physical and speculative side channels. The specification can only say what was meant; only review establishes that it means what was intended.

## 5. Where the claims stop today

- **The translation to the core is partial.** The theorems cover only units that translate. In a sweep of every fifth unit of the library and test corpus, 468 of 592 units translate; of the 41 example units, 10 do. The rest stop at a bounded rejection (`E_CORE_UNSUPPORTED`) and run compiled with no Lean-side outcome. The Go prover still runs on every unit, but its verdict on an untranslated unit has no mechanised soundness behind it. Full coverage is the largest open item ([tightness ledger](tightness.md), row 1).
- **The Go prover is not itself the proof.** Agreement between the Go prover and the Lean prover is checked (`prove_agree`: 143 units, 0 disagreements at this version); it is evidence, not a theorem.
- **Concurrency, closures and `Releasable` values** are partly outside the memory model (C9).
- **Two targets, pre-1.0.** Windows and Linux on x86-64.

## 6. How to check, without the author

1. `lake build` in `lean/featherweight` (toolchain pinned in `lean-toolchain`), then the audit in `Featherweight/Audit.lean`: no `sorry`, standard axioms only.
2. `bravac file.brava`: the prover runs by default; an unproven site is reported as `E_UNPROVEN`. Example: `type Percent is 0..100` with `return score + bonus` is rejected with `RangeOverflow at return: computed 0..200 against 0..100`.
3. `bravac --emit-core file.brava`: succeeds only for a unit inside the translated fragment; the failure names the construct.
4. `featherweight 100000`: random well-typed core programs checked against T1 to T3, T5 and T7.

A single clean-machine command that does all four, with pinned versions of Go, LLVM, Lean and Python, is the next deliverable ([tightness ledger](tightness.md), row 11).
