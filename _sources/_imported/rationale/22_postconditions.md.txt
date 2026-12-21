# 22. Postconditions, not docstrings

The question this chapter answers is small but loaded: how should
Brava handle documentation of public APIs? The conventional answer
across modern languages is "doc comments" — a structured comment
form (Java's `/** */`, Rust's `///`, Python's docstrings,
TypeScript's TSDoc) attached to each public declaration, ideally
mandatory for libraries. Brava rejects this answer and instead adds
`ensure` clauses to the language. This chapter explains why.


## 1. The problem

A reader of a public function — a caller writing new code, a
reviewer of someone else's, a future maintainer — needs answers to
several questions: what does this function do, what are its
preconditions, what does it guarantee on return, what can it fail
with, what does its result mean.

The conventional answer is to require each public declaration to
carry a doc comment. Tooling parses the comments to produce
reference documentation; humans read them to understand the API.
The mechanism is universal: every modern language has it.

It also has a universal failure mode: the comments lie.


## 2. Why doc comments rot

A doc comment is free-form text adjacent to a piece of code. The
two have no enforced relationship. A function's signature might
change while the comment doesn't. A parameter might be renamed.
A behavioural guarantee might be added or removed. The comment
was correct at the moment the author wrote it; nothing notices
when it stops being correct.

Three observable consequences in real codebases:

**Drift.** Comments accumulate inaccuracies as code evolves. A
review of any old codebase finds comments that contradict the
code they describe. The author who introduced the discrepancy is
usually long gone; the comment looks authoritative; the next
reader trusts it and is misled.

**Empty calories.** Mandatory-comment policies produce comments
written to satisfy the policy rather than to inform. `# gets the
user` immediately above `function get_user(...)` adds no
information that the signature didn't already convey, but it
satisfies any "every public function must have a comment" rule.
Tooling-enforced minimum-character counts produce padding rather
than content. Tooling-enforced parameter listings produce
mechanical repetition of the signature in prose.

**No checking surface.** Even when comments are accurate at write
time and serious in content, no compiler can tell. A claim like
"returns the average of the input list" is unverifiable text. It
might be true, might be false, might have been true once. The
documentation framework has no way to know.

The conventional response is "discipline". Code review catches
drift; style guides forbid empty comments; reviewers check claims.
This works on small codebases with engaged reviewers. It does not
scale. Every large codebase in every language with mandatory doc
comments has thousands of inaccurate, useless, or actively
misleading comments — and no tool can flag them because the
mechanism is, by design, unchecked.


## 3. What other languages do

**Java's javadoc.** Optional, conventionally mandatory in
libraries. Tooling parses `/** */` blocks and produces HTML
reference. Drift is ubiquitous. The Oracle JDK itself ships with
javadoc that is wrong in places.

**Rust's `///` and `//!`.** Optional, encouraged. Doc tests inside
doc comments are run by the test harness — examples in
documentation are mechanically verified. Doc tests are a real
improvement: at least the *examples* in the documentation cannot
silently lie. Prose claims still can. Many crate authors omit doc
tests and rely on prose; coverage of public APIs is uneven.

**Python's docstrings.** Convention, sometimes enforced by tools
like `pydocstyle`. Sphinx, mkdocs, and other tools parse them.
Doctests are available but not heavily used outside the standard
library. Quality varies wildly across the ecosystem.

**TypeScript's TSDoc.** Optional. Tooling for IDE hover and
generated docs. Same drift profile.

**Eiffel's contracts.** A different lineage. Eiffel has `require`
(precondition), `ensure` (postcondition), and `invariant` (class
invariant) as first-class language features. Each is an executable
expression evaluated at runtime; the runtime panics on violation.
Eiffel's documentation tooling extracts these into reference docs
because they are part of the formal contract — not free-form text
attached to a function but a verifiable claim about its behaviour.

The Eiffel approach has been re-discovered partially in many
places: D's `in`/`out` blocks, Ada's `Pre`/`Post` aspects,
JML for Java, Code Contracts for C# (deprecated), Spec# (research).
The pattern is robust because the documentation it produces *is*
the executable spec. The compiler runs the postcondition; the
postcondition cannot drift from the code without being detected.

The pattern is also rare in mainstream practice. Most languages
opt for the easier free-form-comment approach and accept the
drift.


## 4. The chosen solution

Brava's documentation strategy is structural where it can be and
absent where it cannot.

**Structural documentation.** What a public function does — what
it accepts, what it returns, what it requires of inputs, what it
guarantees on outputs, what it might panic with — is a property
of the function the compiler can check or generate from declared
information.

| What the reader needs to know | How Brava expresses it |
|---|---|
| What to pass in | Parameter names + types (incl. range types) |
| What comes back | Return type(s); `f'result(n)` in `ensure` |
| Preconditions | `require` clauses (existing) |
| Postconditions | `ensure` clauses (new in v2.2) |
| What can fail | Inferred panic union + `Result(T, E)` returns |
| What it looks like in use | `example` form (deferred) |

Every row is machine-checked. The compiler enforces parameter
types. Range types restrict input domains. `require` is proven at
every call site and `ensure` (this chapter's contribution) from the
body and its `require`s; a program where either could fail is
rejected (spec R-11-ENSURE-5). Inferred panic unions are computed from the call
graph. `Result` returns are exhaustively dispatched in `case`.

A reader looking at a public Brava function reads exactly the
information they need to use it correctly. The information is
guaranteed not to lie because it is the spec the compiler
enforces.

**Public-surface documentation is structural.** Types, ranges,
`require`, `ensure`, the inferred panic union, and `Result(T, E)`
returns carry the information a caller needs; the compiler
enforces every one of them. Plain `#` comments stay legal inside
function bodies for implementation commentary.

**Free-form prose elsewhere: rationale chapters.** Design context,
historical background, comparative notes ("use `fast_X` for the
hot path"), regulatory references ("rounds half-to-even per Swiss
banking convention") — none of this fits at a function declaration.
It fits in `docs/rationale/` chapters, where prose is appropriate
because the topic is genuinely prose-shaped: explanation rather
than specification.

A function whose contract is too subtle for `require`/`ensure`/
type signature is either a function whose design needs revisiting,
or a function whose context belongs in a rationale chapter for
the package it lives in.


## 5. Documentation lives at the structural surface

Three properties of the surface above make it the right place for
documentation.

**The compiler keeps it honest.** Types, ranges, `require`, and
`ensure` are checked at every call. A signature that drifts from
its body fails to compile; so does one whose `ensure` cannot be
proven. The
documentation cannot silently disagree with the code because the
documentation *is* part of the code the compiler runs.

**It survives policy.** A team that wants enforceable
"every public function is documented" maps that rule onto
"every public function has an `ensure` clause or a contract that
makes one trivially `true`" — a check the compiler can apply.
Structural documentation gives the policy something real to
require; chapter 15 §7.8 records the mandatory free-form
doc-comment forms that were considered, each of which satisfied
the policy with presence checks rather than content.

**Brava's existing rigour does the rest.** Naming conventions
(Chapter 08) carry kind. Range types restrict inputs. Contracts
express interfaces. `require` states preconditions. The remaining
gap, before this chapter, was postconditions, which `ensure`
closes with a verifiable claim.


## 6. ensure clauses

The new language feature in v2.2. `ensure` mirrors `require` and
appears in the same position, between the function signature and
the `is` keyword.

```brava
type Amount is -1_000_000..1_000_000

function divide(a: Amount, b: Amount) return Amount, Amount
    require b <> 0
    ensure  divide'result(1) * b + divide'result(2) == a
    ensure  divide'result(2) >= 0
is
    return Math.quotient(a, b), Math.remainder(a, b)
end divide
```

**Form.** `ensure expr` where `expr` is a pure Boolean expression
over the function's inputs and results. Multiple `ensure` clauses
are allowed; each is checked independently. The result is
`f'result` — `f'result(1)`, `f'result(2)`, … for multiple returns —
and a `mutable` parameter's entry value is `p'old` (spec §11.1.4,
following Ada 2012's `Post`). `result` stays an ordinary identifier, and functions have no
named return values: one spelling, attached to the function name, so
it cannot collide with a local and is unambiguous among overloads.

**Checking.** Every `ensure` is checked at every normal return,
after the return values are computed and the function's own `with`
releases have completed, and never on a panic exit. Failure is an
`AssertError` of kind `Postcondition` — the function's bug, as a
failed `require` (kind `Precondition`) is the caller's. Both are
logic-class panics: the compiler proves a callee's `ensure` from
its `require` and each `require` at its call sites, as SPARK does,
or rejects the program. A check that is proven costs nothing; the
entry value behind `p'old` is kept only where a check remains. There
are no debug-only checks: what the contract says holds in every
build. The superseded "debug builds check, release builds may
elide" position, and the `result`/`result1` names, are in
[chapter 15](15_what_was_rejected.md) §9.13.

**Slots and externals.** An `is separate` slot's `ensure` binds
every provider (proved when the provider is compiled), so no
provider can bypass it. An `is external` function's `ensure`
cannot be proven; it is checked on return from foreign code, and a
violation is a `ForeignFault` — the foreign code broke its
promise.

**Mandatory pair on the shipped surface, optional elsewhere.**
Functions in shipped Brava environment paths — the standard
library, the runtime, spec/rationale/book code blocks, the test
corpus — must carry an explicit contract pair; the minimum is
`require none` and `ensure none` between the signature and `is`
(R-11-CONTRACT-1). A function lacking both is rejected with
`E_FUNCTION_NO_CONTRACT`. User-program functions (one-off scripts
outside those paths) keep `require`/`ensure` optional: a function
without `ensure` clauses is a function whose only spec is its
signature, which is fine for trivial functions whose behaviour is
self-evident from the name and types. The explicit `ensure none`
on shipped surface is the point — silence is a statement, not an
omission.

**Pattern.** A function whose name and signature already communicate
its contract — `function double(x: Coord) return Coord` — needs
no `ensure`. A function whose contract has subtleties that types
don't capture — division returning quotient *and* remainder with a
specific Euclidean property — gets `ensure` clauses to capture
the contract verifiably.

**Compiler treatment.** Identical to `require`: a pure expression
whose meaning is a check at the boundary, and which the compiler must
discharge statically (a violation would be a logic panic). No new compiler infrastructure beyond
`require`'s.


## 7. The example form (deferred)

A natural companion to `ensure` is a named-example form: declare,
at the function definition, examples that the compiler runs at
compile time using the existing CTE engine.

```brava
function manhattan(a: Cell, b: Cell) return Offset
    example unit = manhattan(Cell(row = 0, col = 0), Cell(row = 1, col = 0)) == 1
    example diagonal = manhattan(Cell(row = 0, col = 0), Cell(row = 3, col = 4)) == 7
    require none
    ensure  none
is
    ...
end manhattan
```

(The example keys off a discrete result deliberately — `==` is a
compile error on approximate types, so an `example` over a
`digits` result would use `Real.is_close`.)

Examples are pure Boolean expressions over the function's API.
Compiler runs them at compile time using the existing CTE engine;
a failed example is a compile error. They are simultaneously
documentation, regression test, and existence proof that the
function works for *some* inputs. Doctest in essence; bolted into
the language rather than parasitic on comment syntax.

This is deferred. The use case is clear in principle but
the design wants to be settled when the doc generator is also
being designed — examples are most valuable when the doc generator
can render them as part of the API reference, and that question
isn't on the table yet.


## 8. Where free-form explanation lives

Brava has three places for prose that is real and valuable but does
not fit at a function declaration.

**Package-level rationale or README.** Cross-references between
related APIs — "use `fast_path_X` for the hot loop", "this is the
deprecated form, prefer `Y`", "see also `unsafe_Z`" — live in the
package's documentation. A reader looking for "which function
should I use" reads the package-level documentation; a reader who
already knows the function reads its contract (signature +
require + ensure).

**Rationale chapters in `docs/rationale/`.** Design context and
regulatory references — "this rounds half-to-even because of EU
directive XXXX/YYYY" — live in the rationale chapter for the
relevant subsystem. The function itself implements the contract;
the rationale chapter explains why the contract is what it is.

**Tutorial prose.** Multi-paragraph walkthroughs showing how three
functions compose live in a tutorial or in a package-level explainer.

A paragraph of prose at a function declaration is a signal that
either the contract needs more `require`/`ensure`/type work, or the
prose belongs in one of these three places.


## Summary

| Concept | Mechanism | Spec |
|---|---|---|
| Preconditions | `require expr` (existing) | §11.1.1 |
| Postconditions | `ensure expr`; `f'result`, `p'old`; proven, never debug-only | §11.1.4 |
| Inputs | Parameter names + types + ranges | §2 |
| Outputs | Return types; `f'result(n)` in `ensure` | §11.1.4 |
| Failure modes | Inferred panic union + `Result(T, E)` | §15 |
| Examples | `example name = expr` (deferred) | — |
| Free-form prose at API surface | Not in the language | — |
| Free-form prose for context | `docs/rationale/` chapters | — |
| `#` comments | Implementation commentary inside bodies only | §1.2 |
