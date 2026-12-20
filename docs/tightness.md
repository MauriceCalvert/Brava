# Tightness ledger

How tight Brava's guarantees are today, the tightest level that is materially achievable for each, and what is deliberately not pursued. "Materially possible" means: a person or tool can close the gap with effort that is large but bounded, and the result is a statement an outside expert can check. Updated when a row changes. Premise: every input is maximally malicious (rules R-00-INPUT-1 to R-00-INPUT-7).

## What "absolute" means here

The aim is an absolute guarantee: a statement that holds without exception, proven, with nothing left to chance. Three things bound what that can honestly mean, and the documents state them so that no claim reaches past them.

1. **Absolute relative to a stated model.** A theorem is certain about its model: the core semantics, the instruction-set model, the oracle contract. The gap between a model and the physical machine (a flipped bit, a faulty part, a power glitch) cannot be closed by proof. Brava drives that gap to a minimum, states it per target, and never leaves it implicit. Every claim is of the form "if the model holds, then ...", and the list of what the model assumes is complete and short.
2. **Soundness is absolute; completeness is not.** No procedure decides every property of every program (Rice's theorem). Brava takes the safe side: a program is accepted only when the proof succeeds, so an accepted program is guaranteed, and a correct program the prover cannot yet prove is rejected (`E_UNPROVEN`) with the unproven site named. Guarantees never weaken; the set of provable programs grows.
3. **The specification is outside any proof.** A proof shows the program meets the specification, never that the specification says what was meant. The answer is validation: short human-reviewed contracts, executable fixtures for every rule, and independent review with its record published (row 18).

Levels: **L0** untested claim; **L1** tested; **L2** checked on every compile or run by a tool; **L3** proven in Lean.

| # | Guarantee | Today | Tightest achievable | Closing it |
|---|---|---|---|---|
| 1 | No logic panic in an accepted program (T7) | L3 for translated units (468 of 592 in the latest sweep, see [claims](claims.md) §5); Go prover runs on all units, agreement with Lean checked (L1/L2) | L3 for every unit | Translate every construct; gateway and hardware calls as named oracle or axiom entries |
| 2 | The Go prover is not trusted | The prover's verdict on a unit is checked only by agreement runs | Prover emits a certificate, a checker proved in Lean validates it on every compile (L2 with an L3 checker) | Designed: [rationale 32](rationale/32_prover_certificates.md) (the Lean analysis re-checks every unit, hash-bound verdict, hints only select; stages 0 to 4). Next: stage 0 inventory and timing, stage 1 `--check-proofs` |
| 3 | Compiler (front end, IR, code generation) | Tests, W3 ownership check, random differential runs against the Lean interpreter (L1/L2) | Level 2 translation validation: per compile, a Lean-proved checker accepts the emitted code's meaning | Designed: [rationale 33](rationale/33_translation_validation.md) (V-A emission and V-B build validation, op table, certificate, emitter mutant gate; stages 0 to 6). Next: stage 0, a census of the emitted IR. LLVM stays trusted |
| 4 | Memory safety of reference counting (claim C9) | Seven ownership checks (W1 to W7) per build, validator theorems; T8a refinement and T8d (full) open; concurrency, closures, Releasable queue bound outside the model | All of T8a to T8d and the concurrency and closure cases inside the model | Close T8a, T8d; extend the counted model |
| 5 | Worst-case cost on hostile input | Unknown: no library operation states a worst case; `Map.put` is quadratic today | Every operation that touches input states its worst-case time and space, with an adversarial fixture (L1) and, for Core collections, a structural bound (L3 where practical) | State worst cases operation by operation; the map redesign must give a guaranteed worst case without a secret seed |
| 6 | Hostile-input handling (resources, parsers) | Net has a written threat model; other packages unaudited | A limit and a fuzz target per input-consuming package, run on both targets (L2) | One audit per input-consuming package, under rules R-00-INPUT-1 to R-00-INPUT-7 |
| 7 | Numerics | Bit-identical floats by construction; Math kernels rest on named axioms ([`MathAxioms.lean`](../lean/featherweight/Featherweight/MathAxioms.lean)) | Kernels checked by exhaustive or interval proof against the axioms where tractable (L3), the rest stay named axioms | Per-kernel Lean proofs, in order of use |
| 8 | Side channels | Constant-time `Hash` and `Crypto` primitives claimed; not verified | Constant-time verified at the emitted-code level for every secret-dependent path (L2: a checker on the IR) | Part of the all-crypto-verified work |
| 9 | The specification itself | Stable normative rule ids. 1,600 of the 1,785 rules have a fixture directory of their own; 185 do not yet. | Every rule has executable evidence, and the specification checks run regularly | Fill the 185 missing fixture directories (`python tools/rule_coverage.py` lists them). Independent review is row 12 |
| 10 | Mutation sensitivity of the proofs | Historic sweep: 34 build failures and one example rejection across 35 mutations. The named nominal-range guard also rejects the C01 mutation in the pinned Lean toolchain. X05 now removes the length guard for lists, strings, and sets. The original collection proof builds and the X05 replay fails in `fitsB_fits`. The X01 to X04 replays each fail their named effect-clause guard. | Every new and existing mutation has current proof or named fixture evidence. | Rerun the complete mutation set against the current reference. |
| 11 | Reproducibility | On Windows, the quick reproduction passed the expected proof rejection, positive check and Core translation. The full wrapper builds the Lean executable before use and checks exit status. | One command on a clean machine, with pinned toolchains and regenerated results (L2). | Run the full wrapper on a clean machine and pin Go, LLVM, Lean and Python. |
| 12 | Outside review | Claims document written ([claims](claims.md)) | Independent language-design and verification experts attack the claims; every finding is filed and closed or answered in writing | This public preview is the start; a structured review follows row 1 |

## Row 9: what the specification tools check

Two read-only scripts check the specification without running the compiler:

| Checked | How |
|---|---|
| Every rule marker (`<!-- R-xx-NAME-n, class -->`) has a fixture directory of the same name under `verification/tests/` | `python tools/rule_coverage.py`: prints counts by class and lists the rules without one |
| The cross-reference table of rules is current | `python tools/crossref_gen.py` regenerates it from the markers and headings; compare with the committed table |

The development tree runs further checks that are not part of this public copy: that the grammar quoted in the documentation equals [`tree-sitter-brava/brava.ebnf`](../tree-sitter-brava/brava.ebnf), that every rule id, error code and path the documentation quotes exists, that no rule is defined twice, and that the version surfaces agree.

Not checked, and why: that a fixture directory contains a passing test for its rule (running the fixture suite does that; a directory is a necessary sign only), and that the specification says what the author meant (row 18).

## Long-horizon rows: nothing is excluded

No gap is declared not worth closing. The rows below are the largest; each has a path and a stated residual, meaning what remains assumed once the path is complete. They are sequenced by size, not left out.

| # | Gap | Path | Residual after the path |
|---|---|---|---|
| 13 | LLVM and the linker are trusted (row 3 only bounds the risk) | Level 3: a Brava backend whose code generation is proved in Lean against the core semantics (CakeML and CompCert style), replacing LLVM for the verified subset; the object writer and the linker step get the same treatment or a validated checker | The Lean statement of the machine semantics (row 14) |
| 14 | The processor and its instruction set are trusted | A formal ISA model for each target (x86-64, then AArch64), validated against hardware by differential testing at scale; the backend of row 13 targets that model | That the model matches the silicon, which only testing against the part can show |
| 15 | Side channels beyond constant-time source code (cache, speculation, power) | A leakage model on the ISA model of row 14 (constant-time and cache-timing as theorems about the emitted code, speculation barriers where the ISA model has them) | Physical channels (power, electromagnetic, fault injection) are outside any software model; the claims document names them per target |
| 16 | The operating system and the gateway oracle | The oracle premise (R-16-TRUST-1) is explicit; narrow it by moving each gateway to a thin, separately specified and tested layer, a minimal Brava-written kernel interface in the BrOS direction, and a Lean model of the system-call contract where one exists | The system-call contract, now stated per call |
| 17 | Lean's kernel and the Lean toolchain | Re-check the proofs with an independent kernel (a second implementation of the Lean checker) on every release, and record the proof terms' hashes in the results page | A common flaw in both checkers, which is reduced by choosing independently written ones |
| 18 | The author's intent versus the specification | Specification validation: every rule has an executable fixture and a reviewed short contract; properties stated as theorems about the core (not just the absence of failure); independent review of the specification and of each package's contracts, findings published | What a reviewer cannot see; the review record shows how many independent people looked |

## Order of work

1. Row 1 (full translation to the core) and rows 5 and 6 (hostile input).
2. Rows 9, 10, 11: cheap, and they make every other row checkable.
3. Rows 2 and 3: the two that remove the largest trusted components.
4. Rows 4, 7, 8, then row 12 once nothing in the [claims](claims.md) is still marked re-verify.
5. Rows 13 to 18 after row 3 (their first deliverables, the ISA model of row 14 and the independent proof check of row 17, are cheap to start).
