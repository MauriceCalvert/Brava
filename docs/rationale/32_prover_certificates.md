# 32. Prover certificates checked in Lean

Design note for row 2 of [the tightness ledger](../tightness.md). Status: design, not implemented. Premise: every input is maximally malicious, and the claims of [the claims document](../claims.md) must not rest on a component nobody has proved.

## The problem

R-00-VERIFY-4 turns every logic-panic site into a compile-time obligation, and the guarantee it gives, theorem T7 (rationale 27 §8), is a theorem about the Lean analysis `Core.Proof.proveProgram` (`lean/featherweight/Featherweight/Proof.lean`, accepted programs are `provenProgram p = true`; `Core.t7` and `Core.t1_t7` take that as their hypothesis). The compiler does not run that analysis. It runs a Go port (`llvm_compiler/prove/`), written definition by definition after Proof.lean, and trusts its verdict. The only link between the two is an agreement script, which runs both on every unit of every fixture and example in CI and compares them function by function (`ci.bat` gates on zero disagreements). That is evidence of the right kind (level 1/2) for the fixtures that exist, and it says nothing about the program a user compiles tomorrow. A Go port that accepts one program the Lean analysis rejects voids T7 for that program, silently.

The aim of row 2: the verdict that admits a program is produced by code whose soundness is a Lean theorem, on every compile. The Go prover is then not trusted; it is a fast front end whose disagreement with the checker is a compile error, never a silent acceptance.

## What exists today

| Piece | Where | Trust today |
|---|---|---|
| Checked AST to proof-mode core term | `llvm_compiler/core/proof.go`, `translate.go` | Trusted (tested; random differential runs against the Lean interpreter) |
| The term on disk | `bravac --emit-proof-core DIR` writes `DIR/<stem>.<hash>.proof.json`, the very term the Go prover decodes, with a JSON schema | The JSON writer is trusted; the Lean reader is `Program.ofJsonString` (derived `FromJson`) |
| Go verdict | `prove.ProveProgram`, `E_UNPROVEN` | Trusted today; this note removes it |
| Lean verdict | `featherweight prove FILE` (Main.lean), `Proof.proveProgram`, `Proof.provenProgram` (= `accepts p && proveProgram p`) | Proved sound: T7 |
| Agreement | The agreement script, CI only | Evidence, not a guarantee per compile |

The Lean analysis already is "one definition" with the Go port; there is no analysis in Go that Lean lacks. That fact shapes the design: a certificate is not needed to make Lean strong enough, only to bind the Go side to the Lean side on each compile, and optionally to save search time.

## Decisions

Each is decided on safety and rigidity; cost does not decide.

**D1. The checker is the Lean analysis itself, run on the emitted term; certificates carry only search choices.** The soundness theorem T7 is stated for `proveProgram`. A second checker (an "inductive annotation" verifier) would need its own soundness proof against the same evaluation rules and would duplicate the proof effort of `ExprT7`, `StmtT7`, `CallProof` and the rest; any gap between the two would become the new trusted component. So the verdict is `provenProgram p` computed by Lean, and the certificate is a list of hints that select among alternatives the analysis already enumerates. Rejected: a standalone annotation checker (second soundness proof, no new power); trusting the Go verdict with a sampling audit (no guarantee per compile).

**D2. A hint can only select, never extend.** `Proof.lean` already searches: `proveAlts` over the entry alternatives of a `require` (`entryAlts`, caps `maxEntryAlts` and `maxEntryAltsHigh`), the loop-invariant candidates (`loopCands`), the per-alternative call facts (`ablockL`, `splitRest`). The hinted analysis `proveProgramHinted p h` takes the first path the hints name and fails if that path does not prove the function. Required theorem `hinted_ok_imp_proven : proveProgramHinted p h = .ok () -> proveProgram p = .ok ()`. Because every path the hinted run may take is one the unhinted search also takes, T7 applies with no new proof of the analysis, and a wrong or malicious certificate can only make the check fail, never succeed wrongly. A certificate that would need a new kind of fact (a relational invariant the Lean domain cannot represent) is not a certificate: it is a new analysis rule, added to Proof.lean and proved there first, the way every prover extension is (rationale 31).

**D3. The empty certificate is a complete certificate.** `proveProgram` is `proveProgramHinted p []`. Stage 1 ships with no hints; hints arrive only if the measured cost of the unhinted check requires them (stage 3). The design therefore never depends on the hint machinery for correctness.

**D4. The verdict is bound to the term by hash.** The driver computes the SHA-256 of the exact bytes of the `.proof.json` it handed to the checker, and accepts a verdict file only if it names that hash and the checker build id. This prevents a stale verdict, a swapped term and a checker run on a different term than the one the compiler continues with.

**D5. Disagreement in either direction is a compile error while a Go prover exists.** Go proven and Lean not proven: `E_PROOF_CHECK` ("the prover's verdict was not confirmed: function F, obligation O"), compile fails. Go not proven and Lean proven: also `E_PROOF_CHECK` (the port has drifted, which is a defect to fix, not a reason to accept). Both not proven: `E_UNPROVEN` as today, with the Go diagnostics (the Go side stays the source of the site, binding and worst-case wording, which Lean's `P` monad gives only as a first message). Rejected: accepting whatever Lean proves (turns a port bug into silent behaviour change) and tolerating a Go-only acceptance with a warning (a warning is not a guarantee).

**D6. The checker reports its level per function.** Proof-mode terms may hold `opaque` forms (typed opaque expressions, `Stmt.opaque`, external functions). The analysis handles them under the assumptions of R-00-VERIFY-5, and T1 to T7 are theorems about programs without them (rationale 27 §8, "Constructs outside the run-mode core"; [tightness ledger](../tightness.md) row 1: 468 of 592 sampled units translate). The verdict therefore carries `opaqueFree : Bool` per function and per unit: `true` is level 3 (a theorem covers it), `false` is level 2 (checked by the Lean analysis on the documented assumption). The build report prints both counts. The two levels meet when the translation covers every construct.

**D7. The checker is a native Lean executable shipped with the toolchain, pinned by hash.** Not a Go port, not an interpreted `lean --run`. `lake build` produces `featherweight` today; the driver finds it through the toolchain pin of row 11 and records its build id in every verdict. It reads the term, never the Brava source: the front end stays outside the checker (see "What is trusted").

**D8. The runtime build and debugging keep an explicit off switch, release builds do not.** `--prove=false` stays for `rt.bat` (the runtime is not proven) and for debugging. `--check-proofs` (a flag this design adds) is on whenever `--prove` is on and the build is a release or CI build. A user cannot ship an artifact compiled with the check off and still call its binary verified: the build report states "proofs: checked by Lean" or "proofs: Go only, not confirmed", and a `Verified` profile (manifest) refuses the second.

## The certificate format

A certificate is a JSON file `DIR/<stem>.<hash>.proof.cert.json` next to the term; the term itself is unchanged.

```
{
  "format": "brava-proof-cert/1",
  "termSha256": "<hex of the .proof.json bytes>",
  "prover": {"name": "bravac-prove", "build": "<bravac build id>"},
  "functions": [
    { "name": "Pkg.f",
      "entryAlt": 0,                 // 0 = joined entry state; k = k-th require alternative, in entryAlts order
      "altCap": "normal" | "high",   // which cap's alternatives entryAlt indexes
      "hints": [ {"path": [3, 1, 2], "kind": "loopCand", "choice": 1},
                 {"path": [5],       "kind": "callAlt",  "choice": 0} ]
    } ]
}
```

`path` is the statement path inside the function body (child indices, the same numbering as the term), `kind` is one of the search points the stage-0 inventory finds in Proof.lean, `choice` an index into that point's candidate list in the analysis's own order. No hint carries a state, an interval or a fact: the analysis recomputes all of those. That is what keeps the certificate unable to lie (D2). An absent function entry, an absent hint, or a hint the analysis cannot follow means "search as `proveProgram` does".

The verdict, written by the checker next to the certificate:

```
{ "format": "brava-proof-verdict/1", "termSha256": "...", "checker": "<featherweight build id>",
  "leanToolchain": "<lean-toolchain contents>",
  "accepts": true,                   // Check.lean accepted the term (T1, T2 apply)
  "functions": [ {"name": "Pkg.f", "proven": true, "opaqueFree": true} ],
  "unit": {"proven": true, "opaqueFree": false, "t7Applies": false} }   // t7Applies = proven && opaqueFree && main shape
```

`t7Applies` is true only when every hypothesis of `Core.t7` holds of the term: `provenProgram p = true`, no opaque form, `main` with no parameters and no `require`, the guarded oracle (rationale 27 §8). The driver prints it; it never infers it.

## What the Lean checker proves

Nothing new about the interpreter or the analysis: the statements are the existing ones, quoted here so the chain is explicit.

1. `Core.t7`: `provenProgram p = true`, an oracle satisfying the trust premise, `main` with no parameters and no `require`, then the run never begins a logic panic. `Core.t1_t7` adds that it is never stuck. `Core.t1`, `Core.t2`: an accepted program (`Check`) is type safe and releases every handle exactly once. `t1_t7_guarded` and `t2_guarded` (`Guard.lean`) hold for every oracle, since `guardOracle_sound` proves the premise of the guarded oracle.
2. New, small: `Cert.hinted_ok_imp_proven` (D2) and `Cert.verdict_sound`: the verdict builder emits `proven = true` for a function only when `proveFn p fn` returns `.ok` on the hinted path, and `unit.proven = true` only when `provenProgram p = true`. Both are one-page proofs by induction on the same search structure `proveFnPlain` already has; no semantic lemma is touched.
3. The checker's output depends on nothing but the bytes of the term and the hints: `Cert.deterministic` (a theorem by `rfl` on the definition, kept as a `#guard` regression on the corpus so a future nondeterministic primitive is noticed).

So after row 2, "the Go prover is not trusted" is the statement: for every unit the compiler accepts, `provenProgram p = true` was computed by the proved analysis on the term whose hash the verdict names.

## What is trusted after row 2

1. The translation from the checked AST to the proof-mode term (`core/proof.go`, `translate.go`, the JSON writer). The Lean statements are about the term; that the term means the program the author wrote is the fidelity gap. It is narrowed by the random differential runs, the sweep of the corpus through the Lean interpreter, the `Check`-in-Lean re-typecheck of the term, and, for emitted code, by row 3 (note 33), which validates the generated code against the same term, so a mistranslation that does not change the generated code's agreement with the term is still a mistranslation. Closing it fully needs a second, independent reading of the Brava source (a Lean front end for the core fragment); it is recorded as the residual of this row.
2. `Program.ofJsonString` and the Lean kernel and compiler that build and run the checker (ledger row 17: independent proof re-check, pinned toolchain hashes via row 11).
3. The oracle premise for gateways (R-16-TRUST-1), narrowed per rationale 27 §7 and ledger row 16.
4. `MathAxioms.lean` (13 named axioms, ledger row 7).
5. The opaque assumptions of R-00-VERIFY-5 for units that are not opaque-free (D6).

Removed from the trusted base: `llvm_compiler/prove/` (15 non-test Go files), as a soundness component.

## Cost per compile

One `featherweight prove`-equivalent run over each unit's term. Known: the Go layer already analyses every user unit in each compile; the agreement script runs the Lean binary over every unit of the corpus in CI (2506 units at the last recorded run). Unknown, and measured in stage 0: Lean wall time per unit and per function against Go's, and the peak memory. The design sets one gate and no budget that could weaken a decision: the check runs at release and CI time in every case (D8); if the unhinted check exceeds the stage-0 gate (a unit of the corpus above 10 s, or the whole corpus above 2x the Go layer's total), stage 3 adds hints, which the Go prover emits at no cost because it already makes the same choices. Hints change time, never the verdict (D2).

## Staged plan

| Stage | Work | Gate | Fixtures |
|---|---|---|---|
| 0. Inventory and measurement | List every search point of Proof.lean (`proveAlts`, `entryAlts`, `loopCands`, `ablockL`, `splitRest`, the caps); extend the agreement script to record Lean and Go time and memory per unit and print a table | The table is recorded; every search point has a name and a candidate order; the worst unit and the corpus total are recorded | none (measurement) |
| 1. Checker in the loop, empty certificate | `bravac --check-proofs`: emit the proof term to a temp dir, run `featherweight prove --verdict`, parse the verdict file, enforce D4, D5, D6; `E_PROOF_CHECK`; build report line; `Core.Cert` with `verdict_sound` | `ci.bat` runs the whole corpus with `--check-proofs` and gets zero `E_PROOF_CHECK`; the verdict's `opaqueFree` counts equal the corpus sweep` translated counts | Fault injection: a hidden env var `BRAVA_PROVE_FAULT=<n>` makes the Go prover skip obligation class n; one fixture per class (division, index, range, require, ensure, float ceiling, slice) must fail with `E_PROOF_CHECK`, not compile. A verdict whose hash does not match must be rejected (fixture with a tampered verdict file) |
| 2. Pinning | The checker's build id and the Lean toolchain in the row 11 pin; `reproduce.cmd` (row 11) rebuilds and compares; the results page lists verdict counts | `reproduce.cmd` regenerates the same counts on a clean checkout | none |
| 3. Hints (only if stage 0 or 1 measures over the gate) | `Cert.proveProgramHinted`, `hinted_ok_imp_proven`; Go emits `proof.cert.json`; the checker follows it | Same corpus, verdicts identical to stage 1 unit by unit (zero differences), time at or under the gate | A certificate with a wrong hint must fail the function or fall back to search and still agree with stage 1; a certificate naming a different `termSha256` must be rejected |
| 4. Retire the Go verdict as authority | `E_UNPROVEN` text still comes from Go, but acceptance is Lean's alone; the Go port stays as diagnostics until Lean's `P` monad reports site, binding and worst case itself, then is deleted | Corpus agreement 0 for 10 consecutive CI runs, then deletion; the ledger row moves to L3 checker | existing `E_UNPROVEN` fixtures (they must not change) |

## Open questions, decided

| Question | Decision | Why |
|---|---|---|
| Certificate checker separate from the analysis, or the analysis itself? | The analysis itself (D1) | One soundness proof; a second checker would be a new trusted component |
| Could a certificate carry intervals or invariants for speed? | No; choices only (D2) | A state in a certificate must be checked, which is a second verifier; a choice is checked by running the analysis |
| What if Lean proves a function the Go port cannot? | `E_PROOF_CHECK` (D5), fix the port | Drift between the two is itself the defect this row exists to expose |
| In-process Lean library or subprocess? | Subprocess with a hash-bound verdict file (D4, D7) | Isolation; the verdict is an artifact the build report and `reproduce.cmd` can store and compare |
| Check the runtime unit (`rt.bat`)? | Not proven today (`--prove=false`); it joins the check when the runtime is translated to Core, ledger row 4 | A check of nothing would only look like coverage |
| Terms with `opaque` forms | Checked, reported level 2 (D6) | Rejecting them would reject valid programs (rationale 31); hiding the level would overstate the guarantee |
| Fail the build when the checker binary is missing? | Yes in release and CI builds (D8); debug builds print "proofs: not confirmed" | An absent checker must not look like a confirmed one |
