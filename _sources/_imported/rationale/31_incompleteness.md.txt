# 31. Incompleteness: what Brava accepts, and why

## The theorem, understood

Rice's theorem: no algorithm decides any non-trivial semantic property of programs, such as "this program never raises a logic panic". Every static checker therefore errs in one direction or the other. It either accepts some programs that violate the property (unsound) or rejects some programs that satisfy it (incomplete). There is no third option, and no later technique removes the trade-off.

## What Brava accepts

Brava is sound by rule, and incomplete by consequence.

- **Sound.** A program is accepted only if the proof of the property succeeds (R-00-VERIFY-2, R-00-VERIFY-4). An accepted program is guaranteed, within the stated model ([the claims document](../claims.md)). The proof layer's soundness is itself a theorem (T7, rationale 27 §8).
- **Incomplete.** A correct program whose correctness the prover cannot establish is rejected with `E_UNPROVEN`, naming the site. That cost is accepted deliberately: a rejected correct program is an inconvenience the author can resolve; an accepted incorrect program is the failure the language exists to prevent.

The decision is irreversible in one direction only. Guarantees never weaken to admit more programs; the set of provable programs only grows.

## What "do our best" means in practice

Doing our best is a standing obligation with concrete forms, not a sentiment:

1. **Grow the prover's power, never its leniency.** The analysis is extended construct by construct, each extension proved sound in Lean before it is used (the interval analysis, relational domain, loop invariants, call facts, presence and typed positions already are). Each unproven-but-correct program found in the field becomes a defect report and a candidate extension.
2. **Give the author a way through.** Every `E_UNPROVEN` says which site and what could not be bounded, and the language has forms that make the proof easy: range types, `require` and `ensure` clauses, loop `invariant` clauses, bounded `all` and `some`, `implies`, typed `Position`s (discharged by typing, §2.13), safe accessors that return `Result` or `NONE` (`get`, `try`), and narrowing by `if` and `case`.
3. **Never hide a limit.** Where the analysis stops, the limit is documented with its defined run-time outcome (R-00-VERIFY-1: a defined value or a panic, never undefined behaviour), and where a unit does not yet translate to the core the claims document says so. A bounded rejection is a defect to be closed, not an end state.
4. **Measure incompleteness.** The rate of correct programs rejected is tracked: the shipped examples and the corpus are the benchmark, a rejection that a competent author cannot resolve with the forms above is a defect, and the number is published with the claims.
5. **Keep the rejection side honest.** Because the analysis is allowed to be incomplete but never unsound, no feature is added to make programs "easier to accept" at the cost of a hole in the proof. Mutation tests of the proofs ([the mutation report](../../lean/featherweight/MUTATION_REPORT.md)) check that the proofs notice such a hole.

## What an outside reader should conclude

Brava does not claim to prove every correct program correct; that is impossible. It claims that every program it accepts is correct with respect to the properties it states, relative to the model it names, and that it works continuously to accept more. The same reasoning applies to specifications: a proof shows the program meets its contract, never that the contract says what was meant ([the claims document](../claims.md) §0).
