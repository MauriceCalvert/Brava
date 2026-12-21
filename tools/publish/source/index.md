# Brava

Brava is a universal programming language in the Wirth / Ada
lineage, designed by Maurice Calvert. Programmers state intent — value
ranges, decimal precision, collection kinds, contract conformance — and
the compiler picks bit‑widths, memory layout, in‑place vs persistent
data, monomorphisation, and parallelisation. Whole bug classes are
eliminated by construction: shared mutable state is impossible
(mutables can't escape a function), out‑of‑range assignment panics,
null deref is impossible (`NONE` only inhabits `@T` and is `?`-guarded),
resource leaks are impossible (`with` is mandatory for `Releasable`),
and iterator invalidation is impossible (collections are values).

Impurity lives only in `gateway` blocks; everything reachable from
there is marked impure, everything else is pure and may be reordered,
memoised, parallelised, or offloaded. Verifiability beats cleverness:
no shadowing, no lambdas, every block uses `header / body / end KIND`,
fixed precedence, no comparison chaining, no per‑module operator
overrides. The worked examples are compiled with `bravac`, the
LLVM-based compiler, and CI checks their output.

For a dense single‑page reference, read the
[**TLDR**](_imported/tldr.md).

```{toctree}
:caption: Brava
:maxdepth: 2
:hidden:

_imported/tldr
_imported/rationale/index
_imported/spec/index
_imported/examples/index
```

```{toctree}
:caption: Verification and process
:maxdepth: 1
:hidden:

_imported/claims
_imported/tightness
_imported/engineering_laws
_imported/style
```
