# 21. Floating-point semantics

Brava's commitment to reproducibility is uncompromising for exact
arithmetic: `delta D` types are bit-exact across platforms by spec
and `0.1 + 0.2 == 0.3` is guaranteed. This chapter records the
parallel commitment for *approximate* arithmetic — the IEEE 754
floating-point types `digits N` (N 1..15). Brava chooses
absolute strictness with no escape hatch. Reproducibility wins; the
cost is real and is accepted.


## 1. The problem

IEEE 754 specifies the format and the basic operations precisely
enough that two conforming implementations agree on the result of
any single operation. What it does *not* specify is what compilers
are allowed to do with sequences of operations, with intermediate
precisions, with rounding modes, or with operations that produce
NaN.

Real-world FP behaviour in most languages is the result of
implementation choices in three areas:

- **Reordering and reassociation.** `(a + b) + c` is not equal to
  `a + (b + c)` in floating point. Compilers that exploit
  associativity (almost all of them, at high optimisation levels)
  produce different results from the source-order computation. The
  classic optimisation `x / c` → `x * (1/c)` for constant `c`
  changes results too — the reciprocal isn't representable
  exactly.
- **Fused multiply-add (FMA).** `a * b + c` can lower to a single
  FMA instruction with one rounding step instead of two. The
  result is *more accurate* than the unfused version, but *not
  the same number of bits*. Code compiled on a machine with FMA
  produces different results from code compiled without it.
- **NaN handling.** What does `NaN < 1.0` return? IEEE 754 says
  false (every comparison with NaN except `!=` is false). What
  about `min(NaN, 1.0)`? IEEE 754 has both `minNum` (returns 1.0)
  and `minimum` (returns NaN); languages disagree on which to
  expose. What about `==`? Always false, even `NaN == NaN`. These
  are specified by IEEE; many languages add their own semantics on
  top.

The cumulative effect: the "same" numerical computation produces
different results across compilers, optimisation levels, hardware
generations, and source-code refactorings. For application code
this is usually invisible noise. For science, finance, regulatory
calculations, certification, and reproducible builds, it is a
correctness problem.


## 2. What other languages do

**C / C++ at default optimisation.** Mostly IEEE-conformant for
basic operations; some reordering allowed even at `-O2` if the
compiler considers it benign; FMA generation typically off but
sometimes on for specific architectures.

**C / C++ with `-ffast-math`.** Reordering, reassociation, FMA
insertion, denormal flush-to-zero, NaN-as-no-op, infinity-as-no-op
all enabled. Numerical results are no longer guaranteed bit-stable
even between compiles with the same compiler. Used heavily in
scientific computing for the speed-up; rarely in correctness-
sensitive code.

**Java.** Originally specified strict IEEE 754 semantics. The
performance cost on Pentium-era hardware was so high that Java 1.2
introduced `strictfp` (opt-in to the original semantics) and made
default behaviour implementation-defined. As of Java 17, `strictfp`
is the only mode again — but for two decades the language had two
modes and the non-strict one was the default.

**Python.** IEEE 754 semantics by reference to the C runtime; no
language-level guarantees about what the C compiler did, but in
practice nothing reorders pure-Python expressions because there is
no compilation pass that would. NumPy is a different story: vector
operations may use FMA, may reorder reductions, and produce
hardware-dependent results.

**Ada.** `Strict_Mode` pragma controls reordering. Default is
strict; opt-in to relaxed for performance-sensitive code.

**Rust.** Default is strict; explicit `f32::mul_add` for FMA;
`fast_math` is unstable and gated. The closest-in-spirit precedent
to Brava's chosen position.

The pattern across the field: most languages give programmers a
*knob* — strict by default, fast on opt-in, or fast by default,
strict on opt-in. The knob exists because the trade-off is real:
strict semantics cost performance, and some users will not pay
that cost.


## 3. The chosen solution

Brava's approximate arithmetic is absolutely strict:
round-to-nearest-even, source-preserved evaluation order, and no
operation that could produce NaN or ±∞ is accepted by the compiler. The same baseline holds
in every Brava expression, every function, every package. Programmes
that want `-ffast-math` semantics reach for C through a gateway and
accept the consequences at the boundary (chapter 15, *What was
rejected*, records the relaxations considered and rejected).

The strict baseline:

- **NaN is proven absent.** Any FP operation that could produce a
  NaN is rejected at compile time (`E_UNPROVEN`); the math functions
  state their domains as `require` clauses. NaN never flows through
  Brava expressions. See §4.
- **±∞ is proven absent.** Approximate types declare a range
  (mandatory, §2.4.2 of the spec); every binding is proven inside it,
  and an intermediate whose worst case could reach ±∞ is rejected
  (`E_FLOAT_CEILING`, the analogue of the 128-bit integer ceiling).
  Infinity is an overflow indicator, not a value.
- **One zero.** No stored value is `-0.0`: a negative zero is
  normalised to `+0.0` wherever a value is bound (assignment, return,
  conversion), alongside the range and NaN checks. The approximate
  domain is the reals (spec R-00-DOMAIN-1) and representation is
  unobservable (R-00-REPR-1), yet `-1.0 * 0.0` yields `-0.0`, which is
  not a real and was observable through formatting, the sign of results
  near zero, and sign-inspecting functions such as `atan2`. Intermediates
  may carry the sign as IEEE requires; the cost is one instruction on
  the binding path. The math functions are specified on the real domain
  (`atan2(0, x)` for `+0.0` only), and `-0` never prints.
- **Denormals supported.** No flush-to-zero. Subnormal finite
  results retain their meaning even though they cost more on most
  hardware.
- **Round-to-nearest-even**, the IEEE 754 default. Not configurable
  at runtime. This is the float model's own arithmetic rounding;
  conversions and decimal arithmetic never round implicitly — they
  name a mode with `round` (spec §2.10).
- **Source-observable FP order is preserved.** The compiler keeps
  the operations the source code writes, in the order it writes
  them, with the rounding each step would have in isolation.
  Specifically:
  - Associativity follows source: `(a + b) + c` is computed
    left-to-right.
  - Strength reductions stay off: `x / c` for constant `c` remains
    a division; the compiler does not substitute `x * (1/c)`.
  - Constant folding is bit-identical: a constant expression is
    folded only if the folded result matches the runtime
    computation exactly.
  - `a * b + c` lowers to a multiply followed by an add, two
    rounding steps. FMA insertion is reserved for the explicit
    intrinsic (§5).
- **FP error conditions are compile errors.** NaN, overflow to ±∞
  and division by zero are logic failures proven absent; the
  diagnostic points at the operation that could produce them, before
  the program runs. The hardware's sticky exception-flag set
  (overflow, underflow, inexact, invalid, divide-by-zero) is not part
  of Brava's surface.


## 4. NaN and infinity are proven absent

The decision: every FP
operation that could produce NaN, and every intermediate that could
reach ±∞, is a compile error; there is no run-time NaN or ∞ check and
no `NanProduced` panic.

**Locality of blame, moved earlier.** IEEE 754 specifies NaN/∞
propagation — once produced, the sentinel flows silently until
something checks it, and the diagnostic at the check site is poor.
The earlier Brava answer was to panic at the producer (kept in
[chapter 15](15_what_was_rejected.md) §9.16). Proof moves the same blame to the
same operation, but at compile time: the error names the operation
and the operand ranges that allow the NaN.

**Consistency with integers.** Integer bindings are proven in range,
and integer intermediates beyond 128 bits are rejected (spec §2.1).
Floats follow the same rule: bindings proven inside the declared
finite range, intermediates whose worst case could reach ±∞ rejected
(`E_FLOAT_CEILING`). A finite intermediate outside the declared range
stays legal — only the binding is checked (R-02-ARITH-5).

**Domain limits are contracts.** `sqrt`, `ln`, `log10`, `log2`,
`asin`, `acos` and `power` carry `require` clauses stating their
domains; each call site proves them (spec §17.4). A run-time NaN
check behind the `require` would be dead code in an accepted program,
so there is none: no backstop.

**Where NaN can still appear.** Only as a raw `Hardware.Float32` /
`Float64` bit pattern inside a gateway. It leaves the gateway only
through `T'try(x)`, which yields `NONE` for NaN and ±∞ (spec
R-16-EXT-3), so the absent value is handled by ordinary code.

**Equality stays a compile error.** `==` and `<>` on approximate
remain compile errors (existing rule §2 of the spec). Since NaN
cannot be in flight in Brava code, the question of NaN equality
is moot, and ordered comparison has no NaN case to handle.

**The cost.** Much float code with division, or with products of
full-range operands, is rejected until a guard, a `require` or a
narrower declared range bounds it. That is the same trade as for
integers: the remedy is visible in the source.


## 5. Multiply-add rounds twice; explicit `fma` is a primitive

The lowering for `a*b + c` is two rounding steps: a multiply followed
by an add, each rounded to nearest-even independently. The compiler
never fuses them (R-02-FLOAT-STRICT). A program that wants the
single-rounding fused multiply-add asks for it by name: `fma` is an
allowlisted intrinsic, legal in pure packages (spec R-16-INTR-PURE-3).

**Reproducibility across hardware.** On targets with hardware FMA
(x86 FMA3, ARM64) `fma` is one instruction; on targets without it the
runtime supplies a correctly rounded software implementation. Both
round once, so the result is bit-identical everywhere. The software
path is slow, but it is only taken where the hardware lacks the
instruction, and the program asked for the fused result explicitly.

**The door stays shut on compiler fusion.** The question that once
kept `fma` out — "if FMA can be a primitive, why not let the compiler
insert it for `a*b+c`?" — has a direct answer: source order is
observable order. A fused result differs from the unfused one, so a
compiler that fused silently would change what the program computes.
An explicit call is the programmer's decision, visible in source; a
silent fusion is not. The superseded "FMA stays behind the gateway"
position is in [chapter 15](15_what_was_rejected.md) §9.12.


## 6. Cost accepted

Strict FP semantics is slower than aggressive FP semantics. By how
much depends on the workload.

For typical application code — counting, aggregating, formatting,
single arithmetic expressions — the cost is invisible. Modern CPUs
execute strict FP at full speed; the strictness costs performance
only when the *compiler* would otherwise have done something
faster. The added NaN check per FP op is a single FP-class
instruction on x86 (`vfpclassps`) and ARM equivalents; on
hardware that lacks the dedicated instruction it folds into the
range check that approximate types already require.

For numerically-intensive kernels — matrix multiplication, FFT,
convolution, ODE solvers — the cost is real:

- **5-15%** is typical when the strict rule prevents algebraic
  reassociation that would have helped vectorisation.
- **20-30%** when the strict rule prevents FMA generation on
  hardware that would have used it.
- **Nothing** for NaN and ∞ checks: they are proven absent at
  compile time (§4), so no run-time check remains.
- **More, per call, for the elementary functions**: correct rounding
  by exact integer arithmetic is slower than a tuned polynomial (§8).
- **Occasionally more** on hand-tuned numeric code that the strict
  rule prevents from auto-vectorising at all.

These numbers are estimates. They depend on hardware, on the
specific workload, and on what the C `-ffast-math` baseline was
doing in the first place. The pattern is consistent: strict FP
costs a real fraction of peak FP performance.

Brava accepts the cost. The reasoning is the same as the
reasoning that makes exact decimal arithmetic the default for
financial values, that makes range bindings proven at compile time, and
that makes `==` a compile error on approximate types: the price of
a verifiable behaviour is sometimes performance, and Brava's target
is the kind of programme where verifiability is worth the price.

Programmes for which it is *not* worth the price — game engines,
real-time DSP, ML inference at scale, simulation-heavy scientific
computing — are not Brava's target domain. Brava can call into C
libraries through gateways for those workloads. The numerical core
runs in C with `-ffast-math`; the orchestration runs in Brava with
strict semantics. The boundary is the gateway.


## 7. The escape valve is the gateway

Programmes that want `-ffast-math` semantics reach for C through a
gateway; the boundary is visible in source. The gateway is the
standard Brava answer for "I want behaviour the language doesn't
provide" — OS access, hardware access, and C interop all run through
the same surface.

```brava
gateway FastMath is
    use Hardware
    function fast_dot_product(a: VecFloat64,
                              b: VecFloat64,
                              n: Hardware.Int64) return Hardware.Float64
        require none
        ensure  none
        is external "libfastmath" "dot"
end FastMath
```

The C library compiled with `-ffast-math` provides the fast
implementation. Brava calls it through the gateway. The
reproducibility of the gateway-bounded operation is the C
compiler's problem, not Brava's. Brava's role is to be honest
about which side of the gateway each operation lives on.

A user-visible benefit of this discipline: a Brava codebase has a
clear boundary between strict-reproducible numerical code and
fast-but-implementation-defined numerical code. The boundary is
gateway calls. A reviewer scanning a function knows whether it
calls into a `FastMath` gateway or stays in pure Brava; if pure
Brava, the result is reproducible by spec.

This pattern is the same one Brava uses for OS access, hardware
access, and C library interop: the language has clean semantics,
the messy world goes through gateways, the boundary is visible in
source.


## 8. Correctly rounded elementary functions

**The problem.** IEEE 754 makes `+ - * /` and `sqrt` correctly
rounded, but not `sin`, `exp` or `ln`. Brava's first answer
(R-02-FLOAT-REPRO-2 as of 2026-06) was a hand port of FDLIBM: the same
bits on every target, faithfully rounded (typically within 1 ulp), with
correct rounding "a future option". Faithful rounding allows either
neighbour of the true value, so two conforming implementations may
legally differ in the last bit; the specification fixed reproducibility
only by fixing one particular implementation.

**The chosen solution**. Every elementary function is
correctly rounded — nearest, ties to even — for every input in its
domain, rounded once at the target width, over the whole domain
(no large-angle threshold), computed in pure Brava by exact multi-word
integer arithmetic on four wide-word primitives (§17.4a) with rigorous
error bounds and a precision fixed by published worst-case searches,
so each function has a proven worst-case cost. Domain limits are
`require` clauses proven at the call site; there is no run-time
backstop (the decision's "`NanProduced` and `RangeOverflow` remain
the runtime backstops" contradicted proven ranges and was not landed).

**Why.** *Correct rounding is the only rule with a unique answer*: it
puts the bits in the specification, where Brava puts every other
guarantee. *Testing becomes exact*: conformance is bit equality against
a trusted oracle, with no tolerance (§9). *Properties come free*:
monotonicity, `sin(−x) = −sin(x)` and `|sin x| <= 1` follow from correct
rounding; under faithful rounding each needs its own rule and proof.
*It completes IEEE 754*: IEEE 754-2008 §9 recommends correctly rounded
functions; Brava requires them. *The precedents fall short*: Ada (RM
G.2.4) allows several model epsilons and leaves large-angle
trigonometry implementation-defined; Java's `StrictMath` reproduces
FDLIBM's bits — reproducible, not correct. *The audience wants it*:
safety engineers need determinism, proof and a bounded worst case,
not peak throughput.

**The cost is accepted.** The integer method is slower than a tuned
polynomial. A later two-phase design (a fast path with a proven
rounding test, falling back to full precision) may cut the average
cost; it never changes a result bit, and the published worst case
remains the slow path. A separately named faithful variant was
considered and not adopted: it would reintroduce two answers.

**The trusted base is four one-line lowerings**. The integer method needs
double-width multiply, add with carry, subtract with borrow and
leading-zero count on 64-bit words — the canonical set of Go's
`math/bits`, Rust and Zig. Brava provides exactly these, total and
value-returning (no flags, no hidden state), each defined by an exact
`ensure` identity (spec R-17-BITS-3). Everything above them is Brava,
proven by Brava's prover and by Lean; each lowering compiles to one or
two instructions on x86-64 (`MUL`, `ADC`, `SBB`, `LZCNT`) and is tested
against its identity on every target. They are compiler built-ins
rather than `is intrinsic` bindings because the double-width multiply
has no LLVM intrinsic; the word type is an ordinary named range
(`Bits.Word64`), not `Hardware.Uint64`, so the primitives stay usable
outside gateways.

The superseded FDLIBM position is kept in [chapter 15](15_what_was_rejected.md)
§9.17.


## 9. Verifying the maths functions

**The problem.** "Correctly rounded" is a claim about every input of
every function. A single reference library is not a guarantee: mpmath
promises no correct rounding; MPFR is documented and heavily
scrutinised but not formally proven, and has had bugs. And the claim
must hold for what ships — the compiled executable — not for a model
of it.

**The chosen method**:

1. **A proven oracle.** A reference oracle computes each expected
   result with exact integer arithmetic and rigorous interval bounds,
   raising precision until both bounds round to the same float. Its
   correctness rests only on series remainder theorems and big-integer
   arithmetic.
2. **Proof in Lean 4.** The oracle is proven against Mathlib's real
   functions — every returned interval contains the true value — and
   agreement of the rounded bounds is proven to imply correct rounding,
   using a Flocq-style IEEE model (FloatSpec).
3. **An independent accepted oracle.** MPFR cross-checks the proven
   oracle. Both claim correct rounding, so a disagreement is a bug in
   one of them, never a legitimate difference; it is flagged for
   inspection, never resolved automatically.
4. **Oracles are tools, not Brava.** Oracles run outside Brava and
   produce data files only; Brava test code reads bit patterns and
   compares them, and never links an oracle. Under R-00-NOC-1 "no C" applies to shipped artefacts: MPFR (C on GMP) and Lean's
   compiled big integers (GMP) are qualification tooling run as
   separate processes whose output is checked, so they are acceptable.
5. **Tool qualification.** Each oracle is a verification tool in the
   manner of DO-330 TQL-5: its requirement is stated (correctly rounded
   results), its evidence is agreement with the other oracle and with
   the published worst-case tables, and its configuration (versions,
   binding, platform) is recorded.
6. **Vectors are data.** Test vectors are committed files of
   hexadecimal bit patterns — input, expected result, and the oracle
   configuration that produced them; never decimal. Regenerating a file
   is an explicit, recorded event.
7. **Exhaustive binary32.** Every one-argument binary32 function is
   tested on all 2^32 inputs, on the compiled executable of each target
   for which the claim is made (on the target, or on a qualified
   simulator of it).
8. **binary64 coverage.** binary64 functions are tested on the
   published worst-case inputs (Lefèvre–Muller and successors),
   argument-reduction stress cases, special values, and random inputs
   sampled uniformly over exponents.
9. **Bit equality.** A result passes only if its bits equal the
   expected bits; there is no tolerance.
10. **Proof of the implementation.** Each function's error budget —
    argument reduction, approximation, arithmetic — is proven. Testing
    confirms the proof; it does not replace it.

**Why.** *No single oracle is a guarantee*: two independent oracles,
one of them proven, leave a disagreement as the only way an error can
hide. *The remaining assumptions are explicit and shared*: every claim
rests on the proof checker's kernel, the IEEE 754 model, the compiler
and the hardware — the same stack as Harrison's HOL Light proofs and
CompCert, so Brava's claim fails only if theirs does. *Testing the
binary removes the compiler from the binary32 claim*: exhaustive
testing of the shipped executable checks exactly what ships, LLVM
included; the functions use integer arithmetic (§8), so the
floating-point unit is not trusted either. *The safety community
expects this evidence*: proofs count as verification evidence under
DO-333, and a qualified oracle with a recorded configuration answers a
reviewer's first questions before they are asked.

The method is verification, not language: nothing here is a rule of
the specification beyond R-02-FLOAT-REPRO-2's result requirement. The
open choices (an oracle also in Go, GMP in Lean's vector generation,
Lean or Rocq for the error-budget proofs, sweep scheduling) are still
open.


## Summary

| Concept | Mechanism | Spec |
|---|---|---|
| Default semantics | Strict IEEE 754, no compiler reordering | §2.4.2 |
| NaN production | Proven absent; else `E_UNPROVEN`; domain limits are `require`s | §2.4.2, §17.4 |
| ±∞ production | Proven absent; intermediates `E_FLOAT_CEILING`, bindings `E_UNPROVEN` | §2.4.2 |
| Approximate range clause | Mandatory; `digits N` without range is illegal | §2.4.2 |
| Signed zero | `-0.0` normalised to `+0.0` at binding; never stored or printed | §2.4.2 |
| Denormals | Supported; no flush-to-zero | §2.4.2 |
| Rounding mode | Round-to-nearest-even, not configurable | §2.4.2 |
| `==` and `<>` on approximate | Compile error | §2.4.2 |
| Ordered compare with NaN | Cannot arise — NaN is proven absent | — |
| FMA insertion by compiler | Forbidden | §2.4.2 |
| `fma()` primitive | Explicit, allowlisted; software fallback, bit-identical | §16.9.9 |
| Elementary functions | Correctly rounded over the whole domain, pure Brava, published worst-case cost | §2.4.2, §17.4 |
| Maths verification | Proven Lean oracle + MPFR cross-check; hex bit vectors; exhaustive binary32, worst cases for binary64; bit equality | — (§9 above) |
| Escape hatch | None inside Brava; gateway to C with `-ffast-math` | §16 |
| Cost vs `-ffast-math` C | Typically 5-30% slower on numerical kernels | — |
| FP exception flags | Not exposed | — |
