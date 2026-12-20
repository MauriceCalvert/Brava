# Featherweight Brava — specification for an independent review of the Lean model

## What you are reviewing

You are given two files:

1. **This file**: the specification. Part 1 is the Featherweight Brava design
   document (the core language, its evaluation, its checking rules and the
   theorems T1–T7). Part 2 is the text of every normative Brava rule that
   the Lean model cites by ID (`R-NN-NAME-N`), copied from the language
   specification. Part 3 is the text of the design rulings it cites (`Rnn`).
2. **`Review.lean`**: the Lean 4 (v4.35.0) model of Featherweight Brava, merged
   into one file, with **every theorem's proof replaced by `sorry`**. All
   definitions, inductive types, structures and instances are unchanged, and
   so is every theorem statement. In the original project every one of those
   proofs is complete and machine-checked: the theorems depend only on Lean's
   standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Because the proofs are checked by Lean's kernel, they need no review. What
Lean cannot check is whether the definitions and the theorem statements
mean what this specification says. That is the review.

## Rules checked before translation

`Check` (and so `accepts`) deliberately leaves these rules to the compiler;
the theorems hold for every program `Check` accepts and rely on none of
them (Part 1 §8, "Code points"):

- `CodePoint`'s names and glyphs (R-02-CODE-1, R-02-GLYPH-*): compile-time
  spellings of a number, which the translation resolves; their static
  rules reject source text. The member set is the core's: `CodePoint`
  is the range `0..0x10FFFF except 0xD800..0xDFFF` (`codePointTy`,
  R-02-CODE-2, R-02-EXCEPT-1), checked at every binding, and a string
  iterates as the `List(CodePoint)` of its code points (R-03-STRING-1).

Do not report these as missing from `Check`; do report any other rule
of Part 1 §6 that `Check` does not enforce. `try` exhaustiveness
(R-15-TRY-3) is in `Check` (`tryCovers`). Part 1 §8 ("Not yet covered by
the Lean core") lists where the core is narrower than §2–§6 (among them
the translator's map steps on a lent `Releasable` map): report an
item there only if the reason given is wrong. The proof layer's
relational facts (Part 1 §8, "Relational facts in the proof layer") come from `require`, invariants, `if` and `while`
conditions, a loop's failed condition and declarations and assignments,
and are consulted at every primitive application, binding and `if`
branch and by a loop's invariants on entry and after an iteration
(`provenF`) and by a callee's `require` at a call,
renamed through the arguments that are caller variables (`proveRequiresAt`); they are linear over variables, field paths and the lengths
`count(p)` of variables and field paths (a subscript the facts bound is in range,
`relSubscript`), `xs = append(xs, v)` keeps the `count(xs)` facts
shifted by one (`growFacts`), `x = x ± c` keeps the facts over `x`
shifted by `c` (`shiftFacts`), the right operand of `and`/`or` knows the left one, and
`x = f(y1, …)` of a numeric result adds the callee's `ensure` facts renamed to `x` and the
argument variables (`callFacts`, `CallFacts.callFacts_sound`); a call nested in
an expression and a product of two variables are bounded by intervals alone . A pure call of a numeric result on variables is an atom (`callAtom`, `CallAgree` in
`PathAgree`, valued by `PureCall.call_det`), and so is a pure Boolean call in a
condition (`callAtomB`, 1 for `TRUE`, `atomNum`); a call atom renames through a call's
renaming when each argument's parameter type keeps the value (`Ty.confId`, `conform_id`), so a
guard discharges a `require` over the same call (`reqAt1_sound`). A call atom carries its
callee's `ensure` facts and, for a body `return c` with `c` linear in the call-free predicate
fragment, the facts `f(…) = c` (`bodyFacts`, `EnsCond.bodyFacts_hold`); a numeric field
path of an identically-binding parameter renames to the argument's; a call's own value is met
with those facts (`callFs`, `epost_relMeet_call`). A call into another package is no atom.

## Floats

A float (`digits N a..b`) is IEEE binary32 (`N` 1..6) or binary64 stored as
binary64 bits (Part 1 §3, §8 "Floats in the Lean core"). The arithmetic is
the core's own, defined on the bits in `Ieee.lean` (one round-to-nearest-even
rounding of the exact rational result, R-02-FLOAT-ROUNDING), not Lean's
`Float`; `IeeeSound.lean` and `FloatSound.lean` prove the facts the proof
layer's float intervals rely on. Agreement with the hardware's `double` and
`float` is tested (`featherweight ieee`), not proven: review whether
`Ieee.lean` is IEEE 754 rounding, and whether the float rules of `Eval`,
`Check` and `Proof` match the cited R-02-FLOAT rules.

## The trip-count rule

`Proof.lean` implements R-10-INVARIANT-1 for the counted loops the translation
emits (`countedLoop`, `tripHead`, `tripLeave`; soundness in `TripRun.lean`,
`NoExit.lean`). For a `for` over a collection the counts must come only from
the function's `require count(c) <= N` / `>= M`, else `MAX_LENGTH` / 0
(`forEachSpec`): check that nothing else the analysis knows of `count(c)`
narrows them (R-00-VERIFY-7).

## What to report

1. **Rule by rule.** For each construct, evaluation rule and checking rule
   in Part 1 (§3–§7), name the Lean definition that encodes it and report
   anything missing, extra or different. Where the Lean cites a rule ID, check
   it against the text in Part 2.
2. **Theorem by theorem.** For each of T1–T7 in Part 1 §8, find the Lean
   theorem (`Core.t1`, `Core.t2`, `Core.t3`, `Core.t4` with `t4_noAlias`
   and `t4_send`, `Core.Deloan.t5` with `deloan_clean` and `cleanB_sound`
   (the executable `cleanB` decides T5's `Clean` premise), `Core.t6`,
   `Core.t7`, and `Core.t1_t7`, T7 together with T1) and say whether its statement claims what the document
   claims, no more and no less. List every hypothesis and say whether the
   document states or justifies it.
3. **Ways a correct proof could still be worthless.** Look specifically for:
   - a checker (`accepts`, `provenProgram`, the checking functions) that is
     so strict it rejects nearly every program, making the theorems empty;
   - stuck states defined too narrowly, so that cases which should be stuck
     silently continue or produce a value;
   - a fuel loophole: running out of fuel counted as success, or a theorem
     that holds only because fuel runs out;
   - hypotheses that can never all hold together;
   - a statement weaker than the document's T-n (for example "some run
     satisfies" in place of "every run satisfies");
   - trusted premises (the gateway and release oracle: `OracleTyped`,
     `OracleTrusted`, `OracleSound`; T5's `Clean`) that are stronger than
     the document allows.
4. **Non-emptiness.** Point to, or propose, small programs that the checker
   must accept, programs it must reject, and one program that evaluation
   must take to a stuck state or a panic. `Review.lean` contains the
   project's hand-written examples (`Examples.lean`) and random generator
   (`Gen.lean`); say whether they cover these.

Classify each finding as **mismatch** (Lean differs from the specification),
**gap** (the specification is silent or ambiguous and the Lean made a choice)
or **question**. Give the Lean declaration name and the section or rule ID
for each. Report only what you can tie to the text; say so where you are
unsure.

---

# Part 1 — Featherweight Brava (design document, rationale 27)

