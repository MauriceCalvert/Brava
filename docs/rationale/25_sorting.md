# 25. Sorting

How `List.sort` is implemented, why it is shaped that way, and the
evidence that it is correct. This chapter is design discussion and a
verification record, **not** specification — the normative library
surface in [spec chapter 17](../spec/17_library.md) makes no promise about the
algorithm, its stability, or its complexity, deliberately, so the
implementation stays free to change. What follows is the reasoning
behind the implementation that exists today.

## The problem

`order_by` originally lowered to an **inline bubble sort** emitted as raw
LLVM IR by the Go lowerer (`query.go`). It was O(n²) in comparisons,
re-extracted the key twice per inner iteration (O(n²) key calls), and the
scalar key path mis-ordered `Real64`/`delta` keys by truncating them
through `widenToI64`. The job was to replace a bad implementation behind a
good API — not to add a missing feature.

Two false starts are worth recording because they bound the design (see
also chapter 15, *What was rejected*):

- **Hand-emitting the sort as LLVM IR strings in Go.** A correct adaptive
  merge sort came to ~290 lines of `l.b.Emit(...)` with manual SSA register
  numbering and basic-block labels. It worked, but it is the highest-risk
  way to ship a sort: sorts are notoriously easy to get subtly wrong, and
  the IR is unreadable and untestable. Rejected once the equivalent Brava
  kernel was shown to compile to the same machine code (see *Codegen*).
- **Timsort's run-length stack.** The classic three-run invariant shipped
  *broken* in Java and Python for years (de Gouw et al., 2015, found the
  stack invariant was violated). We do not reproduce it.

## Cost model

On Brava's substrate the two classic sort costs are lopsided:

- A **move** is a single i64 slot copy — nearly free.
- A **comparison** is, for a callback key (String/List), an indirect call;
  for a scalar/real key it is one inlined `icmp`/`fcmp`.

So the regime is **minimise comparisons**, and cycle-shaving the move loop
buys little. This is the same split Java draws — primitives (cheap inlined
compare) → quicksort; object references (`compareTo` callback) → Timsort.

## The substrate

One `List` representation: a contiguous growable array. Header
`[length@0, capacity@8, data_ptr@16]`; `data_ptr` → `capacity * 8` bytes,
one **unboxed i64 slot per element**. `order_by`/`sort` already hand the
kernel an owned copy (persistence is copy-on-write of the flat array), so
the kernel sorts that buffer **in place**. Elements are one i64 slot,
contiguous — ideal for a cache-friendly merge.

Two safety taxes are escapable at the runtime layer:

| Check | Naive Brava | Kernel uses |
|-------|-------------|-------------|
| Bounds (`panic_index_out_of_range`) | `seq_at`/`seq_set` | `ptr_add` + `load_i64`/`store_i64` — one LLVM instruction, no check |
| Arithmetic (`RangeOverflow`) | `i+1`, `i*8` on `Count` | `raw_add`/`raw_shift_left` intrinsics — bare `add`/`shl i64` |

The no-overflow obligation is discharged by construction: every index is
`≤ length ≤ capacity`, and `i*8` overflows i64 only past length 2⁶⁰.
These hatches are runtime-internal (chapter 16, *Safety by construction*;
chapter 23, *Runtime IL emission*), so using them here is idiomatic, not a
workaround.

## The design

A single adaptive **stable merge sort** behind the unchanged
`order_by`/`sort` surface, specialised by the *compile-time* element type
and adaptive to the *run-time* element count.

**Specialisation (chosen in the lowerer from the element `TypeInfo`).** The
comparison is the axis:

| Element kind | Comparator | Cost |
|--------------|-----------|------|
| Integer / Count / Byte / enum / range | inline `icmp slt i64` | call-free |
| `Real64` | inline `fcmp olt double` (via `raw_real_lt`) | call-free |
| String | `string_lt` | one call per compare |
| List(scalar / String / List) | `seq_lt` / `seq_lt_str` / `seq_lt_nested` | one call per compare |
| `delta` element | its stored i64 slot, `icmp` (kind 0) — exact within the storable range | call-free |
| `delta` key (`order_by`, from a group/class field) | `raw_delta_lt` on boxed i128 keys (kind 6) | call-free (inline signed `icmp slt i128`) |
| group / class with `<` (derived or user-defined) | function-pointer comparator, `seq_sort_cmp` / `seq_sort_keyed_cmp` | one indirect call per compare |

`Real64` uses `fcmp olt`, an *ordered* predicate: it is false whenever
either operand is NaN, so a NaN key compares "not less than" everything and
the sort stays total and terminating — NaN keys take an undefined-but-stable
relative position, never a loop or crash.

**Adaptivity to count (Timsort minrun).** `minrun ∈ [32,64]` is derived from
the length; each run shorter than `minrun` is built by a stable insertion
sort (the base case — a short list is one insertion pass with zero merges),
then a bottom-up merge combines runs. We use **plain bottom-up merge over
fixed-width runs**, *not* a run-length stack: there is no fragile invariant
to get wrong, which is the whole point after the Timsort history above.

**Stability** is held by the `≤`-takes-left discipline: insertion shifts
only strictly-greater elements, and the merge emits the right run only when
its key is *strictly* less — equal keys keep source order. (For natural-
order value sorting this is moot, since equal elements are identical; it
matters for keyed `order_by`.)

## The kernel

Lives in `llvm_compiler/runtime/sequences.brava` as ordinary Brava in
`package Runtime`. The comparator dispatch:

```brava
function seq_less(a: Count, b: Count, kind: Count) return Boolean
    require none
    ensure  none
is
    if kind == 0
        return a < b                       # integer scalar: icmp
    end if
    if kind == 5
        return raw_real_lt(a, b)           # Real64: bitcast + fcmp olt
    end if
    if kind == 6
        return raw_delta_lt(a, b)          # delta: signed i128 on boxed keys
    end if
    return seq_less_ptr(a, b, kind)        # String/List: comparator call
end seq_less
```

A group/class element does not go through `seq_less` at all: the
lowerer resolves the element type's `<` (the derived `_lt` of a
`Comparable` contract, or a user-supplied free `function "<"`) to its
mangled name and passes it as a function pointer to the `_cmp` kernel
siblings (`seq_sort_cmp`, `seq_sort_keyed_cmp`), which call it
indirectly per comparison. The inline kind dispatch stays
the fast path for scalar/real/delta/String/List.

The sort itself (abridged — full source in `sequences.brava`):

```brava
public function seq_sort_minrun(s: @Byte, key_kind: Count, minrun_in: Count)
    require none
    ensure  none
is
    length: Count = load_i64(s)
    if length < 2
        return
    end if
    minrun: Count = minrun_in
    if minrun < 1
        minrun = 1
    end if
    buf:     @Byte = load_ptr(ptr_add(s, 16))
    scratch: @Byte = heap_new(raw_shift_left(length, 3))   # the one alloc
    # phase 1: stable insertion sort of each minrun-sized block
    # phase 2: bottom-up merge, width = minrun, doubling, via scratch
    free(scratch)
end seq_sort_minrun

public function seq_sort(s: @Byte, key_kind: Count)
    require none
    ensure  none
is
    seq_sort_minrun(s, key_kind, seq_minrun(load_i64(s)))
end seq_sort
```

The lowerer (`lower/call_map.go` `lowerListSort` + `sortKeyKind`) computes
the `key_kind` discriminant from the element type and emits one call to
`@brava_rt_seq_sort`. The only allocation is a single O(n) merge scratch;
everything else is in place.

**`order_by`/`then_by`** share the engine through a *keyed* variant,
`seq_sort_keyed(payload, keys, key_kind, descending)`: it sorts the `keys`
buffer and permutes `payload` in lockstep (decorate–sort–undecorate); the
`descending` flag swaps the comparator operands so a stable descending
order falls out without reversing the output. `lowerOrderBy`
(`lower/query.go`) does a single O(n) pre-pass — `copySeqToFresh` copies
the payload, `sortLevel` extracts each element's key *once* into a
parallel keys list — then calls the kernel, replacing the former inline
O(n²) bubble sort that re-extracted the key twice per inner-loop
iteration. The `key_kind` comes from `seqOrderComparator` via
`orderByKeyKind`. The key representation is no longer lossy: a `Real64`
key is stored as the double's bit pattern and ordered under kind 5 /
`fcmp` (an earlier `fptosi` truncation of such keys is gone),
a `delta` (i128) key is boxed and ordered under kind 6 (`raw_delta_lt`;
full-i128-correct for a key read from a group/class field, bounded
by the i64 element slot for a bare `List(delta)` key), and a
group/class key goes through the function-pointer kernel
`seq_sort_keyed_cmp` with the key type's own `<`. `then_by` is
lowered by `lowerThenBy`: it fuses the
`order_by(k0).then_by(k1)…` chain and applies the levels least-significant
first — because the keyed kernel is stable, sorting by k1 then k0 yields
lexicographic (k0, k1) order with source order as the final tiebreak,
reusing the single-level kernel with no multi-key machinery.

## Codegen: the Brava kernel *is* the IR

The reason the readable Brava kernel was chosen over hand-emitted IR is that
they compile to the same thing. The `is intrinsic` helpers lower 1:1 to one
LLVM instruction with no call, even at `-O0`:

```
brava_rt_seq_length:  %0 = load i64, ptr %s   ; load_i64(s) — the whole body
                      ret i64 %0
```

`seq_less` *is* a real function and is a `call` at `-O0`:

```llvm
; -O0: one call per comparison
%17 = call i1 @brava_rt_seq_less(i64 %7, i64 %16, i64 %kind)
```

At `-O2` (which `rt.bat` runs on the runtime) it is inlined everywhere
(0 call sites), and the scalar comparison becomes a single instruction:

```llvm
; -O2: the comparison, no call
%13 = icmp slt i64 %.09.i, %spec.store.select1
```

In x64, the insertion inner loop is:

```asm
.LBB104_14:
    movq    -8(%r13,%rbp,8), %r14    ; load_i64(ptr_add(buf,(j-1)*8)) — one load,
                                     ;   scale-8 + (-8) displacement folded in
    cmpq    $5, %rsi                 ; key_kind == 5 (Real)?   ┐ two loop-invariant,
    je      .LBB104_18               ;                          │ perfectly-predicted
    testq   %rsi, %rsi               ; key_kind == 0 (scalar)? │ dispatch branches
    jne     .LBB104_17               ;   → seq_less_ptr (call)  ┘
    cmpq    %r14, %rbx               ; v < buf[j-1] ?   ← the compare, no call
    jl      .LBB104_19
.LBB104_19:
    movq    %r14, (%r13,%rbp,8)      ; store_i64 — one store
    decq    %rbp
```

Two honest caveats about codegen:

1. `-O2` did **not** unswitch the `key_kind` dispatch out of the loop. The
   scalar path is call-free, but two loop-invariant compares
   (`cmpq $5` / `testq`) remain per element. They are perfectly predicted
   (the value never changes during a sort), so on real hardware they are
   effectively free — but they are in the instruction stream, not gone. To
   erase them one would monomorphise per element type at the lowerer
   (`kind` becomes a constant); that trebles the kernel for an unmeasured
   gain, so it is deferred. The genuinely unpredictable branch is the
   *data-dependent* compare, not the dispatch — that is where a branchless
   merge would help if a profile ever justified it.
2. `llc` auto-vectorised the copy-left-run-into-scratch step (an SSE
   `vector.body`) — a bonus from staying in normal LLVM.

## Correctness argument

The kernel is plain bottom-up merge, so correctness reduces to three
independently standard facts plus a schedule:

- the two-way merge is the textbook stable merge (copy left to scratch,
  `≤`-takes-left), so it is order-preserving and permutation-preserving;
- the insertion base case is the textbook stable insertion sort;
- the doubling schedule `width = minrun, 2·minrun, …` pairs and covers every
  run.

There is no run-length stack invariant — the de Gouw failure mode does not
apply. Termination is immediate: every loop counter is monotone and bounded;
`width` doubles. Memory: scratch is `length` slots and every copied run is
`< length`; one `alloc`, one `free`.

## Verification

Behaviour beyond the argument is checked by build-and-run, not by trusting
the listing.

**The minrun knob.** Below length 64, `seq_minrun` returns the whole length,
so production `sort()` never merges short inputs — the merge would be
untestable at small N. `seq_sort` therefore delegates to
`seq_sort_minrun(s, kind, minrun)`; an **internal, unsupported** hook
`sort_minrun(list, run)` (not part of the public API, not specified) lets a
harness force `minrun = 1` so the full merge tree runs on short inputs and
becomes exhaustively checkable.

**Exhaustive.** Every sequence
over the alphabet `{0,1,2}` of length 0..9 — `Σ 3^L = 29 524` sequences —
sorted three ways (`sort_minrun(1)` = full merge tree, `sort_minrun(2)`,
production `sort()`), each checked **non-decreasing** *and* **multiset-
preserved** (counts of 0/1/2 unchanged). For inputs this size that is a
complete proof of both the merge and the insertion code, across every tie
pattern.

```
EXHAUSTIVE total=88572 fails=0
```

**Large-N differential.** Kernel
output compared **element-wise to a reference insertion sort** (trivially
correct) across seven adversarial patterns at N=1500 — random, all-equal,
sorted, reverse, organ-pipe, few-unique, sawtooth — under both production
`sort()` (real minrun 32–64) and `sort_minrun(7)` (forced small runs,
deep merge), plus a 20 000-element sort checked for sortedness + sum
preservation.

```
LARGEN patterns_ok=14 patterns_bad=0 big_ok=TRUE
```

**What this establishes — and does not.** To proof strength for bounded
inputs and high confidence beyond: sortedness, permutation, termination, no
out-of-bounds, for the scalar `Count`/`Val` path. The `Real64` `fcmp` arm
and the String/List callback comparators are covered by functional demos,
not the exhaustive run; the conformance fixtures add compile-and-run
coverage for the group-comparator and keyed `Real64` paths. This is **not** a machine-checked end-to-end proof
through `bravac`/`opt`/`llc` — that would mean verifying the toolchain,
which is disproportionate. The credible meaning of "defect-free" here is
bounded-exhaustive + differential + the structural argument above.

A real bug *was* caught while writing the harness — in the harness, not the
kernel: a non-`mutable` accumulator makes `append` resolve to the persistent
form (returns a new list, silently discarded), so the builder returned an
empty list. Accumulators must be `mutable`, and a `mutable` local cannot be
returned directly (bind an immutable alias first). A useful reminder that
the test apparatus needs the same scrutiny as the code.

## Future work

**Correctness — "sort anything by anything" — landed.**
When this chapter was first written, the kernel dispatched only to a *fixed*
comparator set (`icmp`/`fcmp`/`string_lt`/`seq_lt*`): `delta` (i128) keys
were truncated, `Real64` in the `order_by` *key* path was
`fptosi`-truncated, `List(Comparable group).sort` failed loudly, and
`then_by(field)` was a compile error (`E_UNRESOLVED_IDENTIFIER`). The fix
proposed here — a **general comparator**: resolve the key type's `"<"` and
pass it as a function pointer the kernel calls, the inlined comparators
staying as the fast path, plus untruncated key representation and composite
keys for `then_by` — was implemented in full: a function-pointer
comparator for `sort(List(group))`; `Real64` `order_by` keys
un-truncated (kind 5); group and class `order_by` keys via
`seq_sort_keyed_cmp`; `then_by` composite keys as
least-significant-level-first stable passes; `delta` i128 keys boxed
(kind 6), with the underlying storage truncation fixed; a stable
`order_by_descending`; and the Core `Comparable` types verified as
keys. A separate basic-access defect that surfaced while probing —
`list[i].field` on a list of records panicking `IndexOutOfRange` — was
fixed first, because the verification depended on it. The design
sections above describe the post-fix state.

**Performance** — none needed for correctness; each waits for a benchmark:

- **Monomorphise per element type** at the lowerer, folding the `key_kind`
  dispatch to a constant and dropping the dead comparator arms from each
  specialised kernel. The clean fix for the residual dispatch branches.
- **Branchless merge** (compute both candidates, `cmov` the winner) to kill
  the data-dependent mispredict on random data.
- **Integer LSD radix** (zero comparisons, distribution) for the
  integer-family path — stable by construction, but needs bucket
  allocation, so it trades the in-place property.

## See also

- [spec chapter 17](../spec/17_library.md) — the normative (promise-free) library surface.
- [Chapter 15, *What was rejected*](15_what_was_rejected.md) — bubble sort, Timsort run-stack, hand-IR.
- [Chapter 16, *Safety by construction*](16_safety_by_construction.md) — why the runtime may shed the checks.
- [Chapter 21, *Floating point*](21_floating_point.md) — the `Real64` / NaN semantics.
