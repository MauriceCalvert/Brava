# 33. Per-compile translation validation

Design note for row 3 of [the tightness ledger](../tightness.md): a Lean-checked backend output. Status: design, not implemented. Premise: every input is maximally malicious; the guarantees of rationale 27 are about the core term, and the program that runs is what the lowerer emits.

## The problem

T1 to T7 are theorems about core terms evaluated by the Lean interpreter. The executable is produced by a long chain: checked AST, core term, OIR (`llvm_compiler/oir`: typed ANF with explicit `copy`/`move`/`drop` and panic edges as ordinary edges), textual LLVM IR (`llvm_compiler/lower`, emitted with `Builder.Emit`), `opt`, `llc`, `lld-link`, linked with `runtime.obj` (itself Brava, built by `rt.bat`). Today the evidence that the emitted code means what the term means is tests (fixtures run on both the Lean interpreter and the compiled program), random differential runs, and for ownership the proved validator of the counted OIR (`lean/featherweight/Counted/Validate.lean`, invariants W1 to W7 of the counted-ownership design; see [COUNTED.md](../../lean/featherweight/COUNTED.md)). A defect in the lowerer that changes the meaning of one construct is found only if a fixture exercises it.

Row 3: on every compile, a checker proved in Lean accepts the meaning of the emitted LLVM IR relative to the core term, function by function, or names the function it could not accept. LLVM and the linker stay trusted (ledger rows 13, 14); this row moves the lowerer, the OIR builder and the emitter out of the trusted base.

## What is validated against what

```
checked AST --(translate, trusted: note 32)--> core term C        T1..T7 are about C
     \                                                              |
      \--(oir.Build/Insert, untrusted)--> OIR unit O                | V-B: O implements C
                                              |                     |
                          (lower/oir_emit*.go, untrusted)           |
                                              v                     |
                                       LLVM IR text L  <------------+  V-A: L implements O
                                              |
                  opt, llc, lld-link: trusted (row 13)
```

Two validators, composed.

**V-A (emission validation): L implements O.** Each OIR instruction has a fixed emission template (an `op` of kind arithmetic, comparison, projection, call, panic edge, `dup`, `drop`, `move`, branch). The checker parses L (the exact text handed to `opt`), is given a map from each OIR block and instruction to the LLVM block and instruction range that implements it, and checks that the range matches the template for that instruction under a consistent assignment of OIR variables to SSA registers and stack slots. The map is produced by the lowerer and is untrusted: a wrong map fails the match. V-A is local and mostly syntactic.

**V-B (build validation): O implements C.** The core term is a structured tree (expressions, eleven statement forms); the OIR is a graph of blocks over numbered variables. The lowerer provides a second map (OIR block to core statement path, OIR variable to core binding or temporary). The checker runs both sides symbolically from related states: a core statement sequence gives a symbolic effect (bindings, owner-table operations, gateway log entries, panic outcome), an OIR block gives the same through its ops, each op read through the **op table** (below). The two are compared after normalising with a small set of proved rewrites (ANF flattening, erasure of `copy` and `drop` of values with no owner-table effect, unwinding of landing blocks). Where control flow joins, the map gives the relation to be re-established (a loop invariant of the simulation: which OIR variables hold which core bindings), and the checker verifies it holds on entry and is preserved around the back edge.

**The op table** is the one place where meaning is declared rather than checked: a Lean table from each OIR op name (`runtime` calls such as `brava_rt_list_append`, checked arithmetic, string concatenation, collection operations) to the core primitive (`Core.Prim.*`) whose evaluation it implements, with the arity, ownership mode (borrowed, consumed, lent) and panic set. An op in the table is an axiom of the validation, discharged separately (below, "What is trusted"). The OIR validator's existing kinds and ownership modes (`oir/ir.go`, `Counted/Model.lean`) are the table's other columns, so the table is one definition both validators read.

## What the Lean checker proves

Let `Sim` relate an LLVM machine state to a core state by the abstraction function the maps induce (a memory model of typed cells with provenance, no integer-to-pointer reinterpretation except the named patterns of D5; flat values in cells; counted references as cells holding a count and a descriptor). Statements:

1. **Block simulation (V-A and V-B per step).** If `Sim s t` and the validated map covers instruction i, then one LLVM step sequence for the instruction's range from `t` reaches `t'` with `Sim s' t'` where `s'` is the core state after the corresponding core step, or both end in the same panic class, or both end in `ForeignFault` (same gateway log).
2. **Function refinement.** If every block of function f is simulated and the entry and return relations hold, then for every related argument tuple and every gateway oracle `o` (the guarded oracle of rationale 27 §8, so the same premise T1 to T7 use), the LLVM run of f and the core run of f give related outcomes: the same value under `Sim` or the same panic payload class, with the same owner-table end state and the same gateway log. Proof: induction on the number of LLVM steps with a fuel relation, as `T5Sim.lean` and `Rel.lean` do for the loan rewrite.
3. **Program refinement.** `validated_sound`: every function of the unit validated, the op table sound for the runtime in use (hypothesis `RuntimeRefines`), then the unit's entry point refines `main` of the core term. Combined with `Core.t1_t7_guarded` and `Core.t2_guarded` this gives, for the emitted code: no undefined behaviour of the Brava program, no logic panic when the unit's proof verdict (note 32) says `t7Applies`, every handle released once. The theorem is about the machine model `Llvm.Sem`; it is as strong as that model (ledger row 14).
4. **Unvalidated functions are named, not hidden.** A function the checker cannot accept is listed in the verdict with its first failing instruction; the theorem covers exactly the validated set, and calls into an unvalidated function use only that function's declared signature, panic set and `ensure` (the same treatment an `is separate` slot gets, rationale 27 §7).

The semantics `Llvm.Sem` is a small-step model of the subset the emitter produces, with no poison or undef in the checked output: see D4.

## Decisions

Each is decided canonically (cost is never the deciding factor).

**D1. Validate the text handed to `opt`, before optimisation.** The checker's input is the `.ll` file the driver writes (not the builder's in-memory structures, which are part of what is being checked). Validating after `opt` or on the object code would shrink the trusted base further and is rows 13 to 15; it needs a machine model of the target first. The check is independent of `-O`.

**D2. Both V-A and V-B.** T1 to T7 are about the core term, so only a chain that ends at the term moves them to the emitted code; V-A alone proves faithfulness to an IR whose own meaning is unchecked. V-B needs the OIR as an intermediate because the OIR already exists with a proved ownership validator and is the structured step between a tree and a graph.

**D3. The lowerer supplies maps; the checker searches nothing.** The certificate (below) holds the two maps and the simulation relations at joins. A checker that inferred them would need a search procedure whose completeness is not part of any proof, and could time out on adversarial input. A certificate that is wrong fails the check; it cannot make a wrong program pass, because every step is verified (as in note 32, D2).

**D4. No poison and no unmodelled undef in the checked IR.** The emitter today writes `nsw`/`nuw` (24 lines of emitter source), `inbounds` GEPs (185), `undef` (26) and `poison` (2). Poison-producing flags are removed from the emitter unless the checker can discharge the side condition from the simulation relation (an `nsw` add whose operands the relation bounds; an `inbounds` GEP whose offset the relation bounds against the cell). Where it cannot, the flag is dropped, which is always semantics-preserving, at the price of what LLVM's own range analysis recovers. `undef` is accepted only as the base of an aggregate built entirely by following `insertvalue` (a named pattern); `freeze` is never emitted; any other `undef` or `poison` use is rejected.

**D5. Pointer and integer casts only in named patterns.** The emitter uses `ptrtoint` (67 lines) and `inttoptr` (93 lines) for tagged and packed representations. Stage 0 enumerates them and each becomes a template with a stated memory-model meaning (tag bits of a counted reference, packed descriptor word). A cast outside a template rejects the function.

**D6. A function that cannot be validated does not reject the program.** It is reported (count and names in the build report, first failing instruction in the verdict) and the build continues, because rejecting valid programs for a limit of the checker repeats the error rationale 31 refuses. The `Verified` profile of the manifest requires zero unvalidated functions in the user's units; release builds print the validated fraction. The runtime and the standard library are validated under the same rule once their functions are in the validated fragment; until then they are the named `RuntimeRefines` hypothesis.

**D7. The certificate is bound to the IR by hash, as in note 32.** The verdict names `sha256(L)`, `sha256(C)`, `sha256(O)` and the checker build. The driver compares the hash of the `.ll` it writes and then passes to `opt`; a verdict for any other text is rejected.

**D8. One checker executable, two subcommands.** `featherweight prove` (note 32) and `featherweight validate` are in one binary, one pin (ledger row 11), one verdict directory per build. Shared: the JSON reader, the hash binding, the report format.

**D9. Target agnostic.** The checker takes the target triple from L. Windows x64 and Linux emit the same templates apart from the target-specific runtime entry points (`kernel32` and the Linux syscall layer), which are op-table entries per target. A target with no `Llvm.Sem` ABI facts is not validated and is reported as such.

**D10. Mutation sensitivity is a gate, as in ledger row 10.** An emitter mutant set (below) is defined first; a checker that accepts a mutant is incomplete as a bug-finder even if its proofs hold.

## The certificate

`bin/<name>.cert/` holds, for the unit:

```
codegen.json   { "format": "brava-codegen-cert/1",
                 "llSha256", "coreSha256", "oirSha256", "target": "<triple>",
                 "functions": [ { "name": "brava_Pkg_f",
                     "core": "Pkg.f", "oir": 17,
                     "blockMap": [ {"oir": 0, "ll": "entry", "range": [0, 9]}, ... ],
                     "varMap":   [ {"oir": 3, "kind": "reg" | "slot", "ll": "%5"} ],
                     "stmtMap":  [ {"oirBlock": 2, "corePath": [3, 1]} ],
                     "joins":    [ {"oirBlock": 4, "relation": [ {"core": "i", "oir": 6}, ... ]} ] } ] }
verdict.json   { "format": "brava-codegen-verdict/1", "checker": "<build id>",
                 "functions": [ {"name": "...", "validated": true} | {"validated": false, "at": "block 4, instr 7", "why": "..."} ],
                 "opTable": "<sha256 of the table>", "residual": ["RuntimeRefines"] }
```

The OIR is the existing Lean-fragment export (`oir/export.go`) extended with the op names and operand modes the table needs; the core term is the `--emit-core` JSON of note 32.

## What is trusted after row 3

1. LLVM `opt` and `llc`, `lld-link`, the object-file writer and the OS loader (rows 13 to 16).
2. The Lean machine model `Llvm.Sem` and its parser for the emitted subset: that the text the checker reads means to LLVM what the model says. Narrowed by a round trip over the whole corpus on every CI run (`llvm-as` then `llvm-dis` of L, parsed again by the checker's parser, instruction-for-instruction equal), and by the subset being small.
3. The op table and the runtime it describes (`RuntimeRefines`): each entry names the runtime function and the core primitive; the runtime function is Brava, so as the runtime is translated to core (ledger rows 1 and 4) its entries are discharged by the same validator (the runtime unit validated as a unit with `RuntimeUnit` set); entries implemented with raw-memory intrinsics keep a fixture-per-entry (L1) and a Lean statement of the intended function, until then.
4. The AST-to-core translation (note 32).
5. The oracle premise (R-16-TRUST-1) and Lean itself (row 17).

Removed from the trusted base: the OIR builder and inserter, the OIR emitter and every `lower/*.go` instruction template, for the validated functions.

## Cost per compile

Parsing L is linear in its size; the symbolic comparison is linear in instructions with hash-consed terms, with the join relations checked once per join. L for the examples is one to a few thousand lines per unit; `opt -O2` and `llc` on the same text dominate the compile today (a measured `-oir=auto` compile spent 1.3 s in the OIR, of which 0.5 s validating). The checker runs after emission and in parallel with `opt` (it needs only L), so on a multi-core machine it adds to the wall time only when it is slower than `opt`. Stage 2 measures it; the gate is wall-time overhead at or below 25% of the compile on the corpus, and a failed gate buys parallelism and caching by `llSha256` (an unchanged function's verdict is reused when the hashes and the op table match), never a weaker check.

## Staged plan

| Stage | Work | Gate | Fixtures and tools |
|---|---|---|---|
| 0. Inventory | A census tool: compile the corpus with `--stop-after-ir`, histogram every instruction, attribute, intrinsic and cast pattern of L per unit and per function; list the `nsw`/`nuw`/`undef`/`poison`/`ptrtoint`/`inttoptr` sites by emitter file | A recorded table: every L construct is in the subset or on a named gap list; the poison and cast sites each have a decision under D4, D5 | none |
| 1. Model and parser | `Llvm.Syntax`, `Llvm.Parse`, `Llvm.Sem` for the stage-0 subset; round-trip tool; emitter edits of D4 (drop undischargeable flags) with perf measured | Round trip equal on 100% of the corpus; every fixture still passes with the emitter edits; performance gate recorded | Parser unit fixtures, one per instruction kind; a fixture that must be rejected per forbidden construct (`freeze`, bare `undef`, unlisted cast) |
| 2. Scalar fragment end to end | V-A and V-B for functions over ranges, Integral, Boolean, enumerations, code points, with `if`, `case`, `while`, counted `for`, calls among such functions, checked arithmetic (the overflow edge to `RangeOverflow`), panics by return, `try` landing blocks; certificate and verdict; `bravac --validate-codegen`, `E_CODEGEN_CHECK` | The validated fraction is printed per unit; every function of the scalar fragment in the corpus validates; the checker adds at most the cost gate | Hand-written core programs in `verification/tests/` with their expected `validated: true`; the mutant set below, each rejected |
| 3. Flat aggregates and ownership | Records, groups, unions and options by value; counted references through `dup`/`move`/`drop`, joining `Counted/Sound.lean` (W4) with the memory model; `Releasable` handles and the owner table | Same gates; the owner-table end state compared in every refinement (T2 holds of the machine) | Fixtures for each aggregate form; a leaked-drop mutant must be rejected |
| 4. Collections, strings, closures | Runtime ops through the op table with one Lean statement and one fixture per entry; closures and function values as calls under the one convention | Every op-table entry has a fixture and a Lean statement; a missing entry makes the function unvalidated and is listed | Per-entry run fixtures; the table checked complete against the ops `lower` emits (tool) |
| 5. Gateways, tasks, runtime unit | `is external` calls as oracle steps (same position, arguments, log); tasks and channels once Concurrent is in the model (note 30, ledger row 4); the runtime unit validated | The unvalidated list of a release build is empty for user units; `RuntimeRefines` shrinks to the entries still on raw-memory intrinsics | Gateway fixtures, run on both targets |
| 6. On by default | `--validate-codegen` on in release and CI builds; `Verified` profile requires full validation; results page lists validated fractions | `ci.bat` green with the check on; reproducibility (row 11) regenerates the counts | The corpus |

**Emitter mutant set (gate for stages 2 to 5).** A hidden flag `--mutate-emit=<id>` applies one injected defect after lowering: swap `add` and `sub`; drop a range-check branch; invert a comparison predicate; branch to the wrong panic landing block; skip a `drop`; double a `dup`; off-by-one in a slot index; wrong enumeration constant; wrong operand order of a non-commutative op; a `phi` incoming from the wrong block. Each id is a fixture asserting `E_CODEGEN_CHECK` (or `validated:false` for that function). A mutant the checker accepts is a finding. The set grows with each new construct, as the proof mutants do (ledger row 10).

## Open questions, decided

| Question | Decision | Why |
|---|---|---|
| Validate before or after `opt`? | Before (D1) | After needs the target machine model; it is rows 13 to 15 and the same certificate shape carries over |
| Infer the maps in the checker? | No (D3) | Unproved search; adversarially slow; a certificate is checked, not trusted |
| Keep `nsw`, `nuw`, `undef`, `poison`? | Only if discharged or in a named pattern (D4) | A semantic model with poison costs a proof of every consumer; dropping a hint only changes what LLVM must re-derive |
| Reject programs whose functions do not validate? | No; report and, under `Verified`, refuse (D6) | A checker limit must not turn into a language rejection (rationale 31) |
| Validate the runtime too? | Yes, as a unit, as it reaches the fragment; until then `RuntimeRefines` is the named hypothesis | The runtime is Brava; the same tool covers it; an implicit assumption is never acceptable |
| One checker or two? | One binary, two subcommands (D8) | One pin, one build id, one verdict directory |
| Both targets? | Yes; target-specific entry points are op-table entries per target (D9) | The guarantee must not depend on the host |
