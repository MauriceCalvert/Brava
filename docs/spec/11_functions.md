# 11. Functions

*Normative specification. For design rationale, see [`rationale/05_functions.md`](../rationale/05_functions.md).*

<!-- R-11-PURITY-1, normal -->
Purity is computed by the compiler (§0.2). There is no keyword
to mark a function declaration's purity; a function type states the
purity of its values (`impure`, R-11-FNTYPE-1).

<!-- R-11-PURITY-2, normal -->
The impure leaves of that computation are listed in R-00-PURITY-1; the
gateway functions (§16) and the `is separate` functions (§11.1.3) are the
first of them. An `is separate` function is impure by its form (§0.2,
R-00-PURITY-3); a build never changes it.

## 11.1 Basic syntax

<!-- R-11-SYN-1, robust, E_FUNCTION_FORM -->
A function declaration has the form
`function name(params) return T is body end name`. The trailing
`end name` must repeat the function name. End-name mismatch
emits `E_FUNCTION_FORM`.

A function declaration is either *bodied* (`is body end name`) or
*bodyless*. The only legal bodyless forms are `is external` and
`is intrinsic` (gateway-only, §16) and `is separate` (§11.1.3). A
bodyless declaration that is none of these three — a bare signature
that ends after its return type or contract clause with no `is`
clause at all — is malformed and rejected with `E_FUNCTION_FORM`.

```brava
function distance(a: Vector, b: Vector) return Coordinate
    require none
    ensure  none
is
    DX: Coordinate = b.dx - a.dx
    DY: Coordinate = b.dy - a.dy
    return DX * DX + DY * DY
end distance
```

<!-- R-11-SYN-2, normal -->
A function body is a single sequence of declarations and
statements between `is` and `end name`. There is no separator
between a declaration section and a body section: declarations
appear at the point of first use and are valid wherever a
statement is valid. See section 11.3 for the full scoping rules.

### 11.1.1 Preconditions

<!-- R-11-REQUIRE-1, normal -->
A function may declare preconditions with `require`. Each
`require` clause states a condition that must hold on entry.

<!-- R-11-CONTRACT-1, robust, E_FUNCTION_NO_CONTRACT -->
Functions defined in shipped Brava environment paths
(`standard_source/`, the runtime, the spec / rationale / book /
notes Brava-fenced code blocks, the shipped tools, and the test
corpus under `verification/tests/`) must carry both contract
clauses. The minimum is `require none` and
`ensure none` immediately after the signature, before `is`. A
constructor takes `require` only and is exempt from the `ensure`
half: its result is the new value, whose invariants are its type's. A
function lacking both clauses is rejected at compile time with
`E_FUNCTION_NO_CONTRACT`. User-program functions (one-off
scripts outside these paths) keep `require`/`ensure` optional —
the rule is a documentation discipline for shipped surface, not
a language-wide invariant.

<!-- R-11-REQUIRE-2, robust, E_UNPROVEN -->
If any precondition is false at runtime, the function panics
before the body executes, with an `AssertError` of kind
`Precondition` — a logic panic, so each call site must prove it
(R-11-ENSURE-5).

```brava
function divide(a: Currency, b: Currency) return Currency
    require b <> Currency(0.0)
    ensure  none
is
    return a / b
end divide
```

<!-- R-11-REQUIRE-3, normal -->
Multiple preconditions are listed separately:

```brava
function substring(s: String, start: Integral, length: Integral) return String
    require start < count(s)
    require start + length <= count(s)
    ensure  none
is
    return s[start..start + length - 1]
end substring
```

<!-- R-11-REQUIRE-4, robust, E_TYPE -->
Precondition expressions must be pure. They may reference only
the function's parameters and package-level constants.

<!-- R-11-REQUIRE-5, robust, E_UNPROVEN -->
A violated precondition would panic with a message identifying the
function, the condition, and the parameter values; as a logic panic
it is proven absent at every call site (R-11-ENSURE-5), so in an
accepted program it never occurs. This is
equivalent to an `if not condition then panic ...` at the
start of the body, but the `require` form is declarative: it
documents the contract in the signature rather than burying it
in the implementation.

<!-- R-11-REQUIRE-7, robust, E_UNPROVEN -->
**Calls the program does not write.** Every `require` has someone to
prove it. A function invoked by a construct is called by that
construct, which proves its `require` like any call site: `next` by a
`for` loop, `to_string` by an f-string, a key projection by `==` and
`<`, an operator function by its operator. A function invoked by the
implementation or by foreign code has no call site in the program, so
it is a function value in the sense of R-11-FNTYPE-5, and its `require`
must hold for every argument of its parameter types: `main`, a task's
entry function, a registered sink, a `release` function, an exported
gateway function.

*Non-normative status note.* The current compiler checks `main`'s
`require`, the `require` of `to_string` behind an f-string, the key
projections and operator functions behind `==`, `<` and an operator, the
`require` of a `release` function and that of an exported gateway
function (each at its declaration, for every argument of its parameter
types; a generic function or one with a `mutable` parameter is not yet
checked). It checks the `require` of a user iterator's `next` at the `for`
loop that calls it (an iterator declared in the same unit), with what the
`next`'s `ensure` says of the iterator after each trip (an `ensure` that reads
`'result` is not modelled). A `require` that reads a field of the iterator is
rejected, as at any call site: a class's fields are opaque to the prover.

<!-- R-11-REQUIRE-6, normal -->
**Preconditions are proof assumptions.** Inside the body, the prover
assumes every `require` clause of the function (R-00-VERIFY-5); at
each call site it must prove them (R-00-VERIFY-6). A `require` is also
the only place a length bound is stated: `require count(c) <= N`
bounds the trip count of a loop over `c` (R-10-INVARIANT-1) and every
reduction over it (R-17-QUERY-32). Ordinary collection types carry no
capacity (R-07-COLL-6).

```brava
type Percent is 0..100
type Score   is 0..10_000
function tally(marks: List(Percent)) return Score
    require count(marks) <= 100
    ensure  none
is
    total: Score = 0
    for m in marks
        total = total + m        # proven: 0 + 100 * (0..100) = 0..10_000
    end for
    return total
end tally
```

### 11.1.2 Assertions

<!-- R-11-ASSERT-1, normal -->
The `assert` statement checks a condition inside a function
body. If the condition is false, the function panics with an
`AssertError` carrying the supplied message:

```brava
assert count > 0, "count must be positive"
```

<!-- R-11-ASSERT-2, normal -->
The compiler rewrites the statement to `panic AssertError(...)`.
The message is a compile-time string. Assertions express
invariants in the function body, whereas `require` (§11.1.1)
expresses preconditions in the signature. `AssertError` is a logic panic: the compiler proves every
`assert` condition true (R-00-VERIFY-4) and may then assume it, or
rejects the program with `E_UNPROVEN`. A stop the program means to
take at run time is an explicit `panic` with its own payload.

See §17 for `AssertError`.

### 11.1.3 Separate bodies (`is separate`)

<!-- R-11-SEPARATE-1, normal -->
A function may defer its body to a build-selected provider with
`is separate`:

```brava
function now() return Timestamp panics none require none ensure none is separate
```

`is separate` is a bodyless form (R-11-SYN-1): the declaration
carries no body and no `end name`. The signature it fixes here —
name, parameters, return types, and `require`/`ensure` clauses — is
the contract a provider must fill (§12.14). `is separate` is legal
in a package or a gateway.

<!-- R-11-SEPARATE-2, normal -->
An `is separate` function is **impure**. It is an impure leaf in the
call-graph purity computation (§0.2, R-00-PURITY-3), exactly like a
gateway function: its body is supplied at link and reaches the outside
world, so the declaration is impure regardless of which provider a
build binds. Impurity propagates to every caller by the normal analysis.
The purity is fixed by the form, not inferred — there is no per-build
purity and no purity annotation. A consequence (R-11-REQUIRE-4): because
a `require` / `ensure` condition must be pure, no contract condition may
call an `is separate` slot.

<!-- R-11-SEPARATE-3, robust, E_PANICS_CLAUSE -->
An `is separate` declaration states its panic set in a mandatory
`panics` clause, written after the return type: `panics none`, or
`panics A | B | …` listing catchable panic types — resource-class
catalogue groups (R-15-CAT-6) and user payload types. A logic-class
or fatal-class group may not be listed; a missing clause, or a
`panics` list on any function declaration that is not `is separate`,
is `E_PANICS_CLAUSE` (function *types* take the clause too,
R-11-FNTYPE-1; `panics any` is legal only there). The clause is part of the slot's contract: every
call to the slot contributes exactly that set to panic inference
(R-15-TRY-8), and a provider may raise only a subset of it
(R-12-IMPL-7). `panics none` on an exported gateway function (§16.8)
is the empty case of the same clause.

<!-- R-11-SEPARATE-4, robust, E_SEPARATE_GENERIC -->
An `is separate` slot is monomorphic: it takes no type parameters and
names no generic placeholder of an enclosing generic package
(R-12-IMPL-8).

```brava
function read_sensor(id: SensorId) return Reading
    panics SensorOffline | AllocationFailure
    require none
    ensure  none
is separate
```

### 11.1.4 Postconditions

<!-- R-11-ENSURE-1, normal -->
A function may declare postconditions with `ensure`, between the
signature and `is`, after its `require` clauses. Each `ensure` clause
states a condition that must hold when the function returns
normally; several clauses are checked independently, as if joined by
`and`. `ensure none` states that there is none. A condition is a pure
Boolean expression (R-11-REQUIRE-4) over the parameters, package-level
constants, the function's result (`f'result`) and the entry values of
its `mutable` parameters (`p'old`). Because conditions are pure,
checking one can stop execution but never change it (R-00-PURITY-3). At `return e` of a `Boolean` result
with `e` a computed condition, each `ensure` is proven separately for
the result `TRUE` under the condition `e` and for `FALSE` under `not e`
(R-00-VERIFY-5), so `ensure (not f'result) or x` is proven by
`return x and y`.

```brava
type Amount is -1_000_000..1_000_000
type Magnitude is 0..1_000_000

function divide(a: Amount, b: Amount) return Amount, Amount
    require b <> 0
    ensure  divide'result(1) * b + divide'result(2) == a
    ensure  divide'result(2) >= 0
is
    return Math.quotient(a, b), Math.remainder(a, b)
end divide

function push(mutable s: List(Amount), x: Amount)
    require none
    ensure  count(s) == count(s'old) + 1
is
    s = append(s, x)
end push
```

<!-- R-11-ENSURE-2, robust, E_ATTR -->
**Results.** `f'result` denotes the value the function `f` returns;
for multiple return values, `f'result(1)`, `f'result(2)`, … (1-based)
denote each. `f` is the name of the function whose `ensure` it is, so
the form is unambiguous among overloads; `'result` anywhere else, or
with another function's name, is `E_ATTR`. There are no named return
values: `result` is an ordinary identifier.

For the prover (R-00-VERIFY-5) the several results of a call are one value of
a record type with a field per result: a relation the callee's `ensure` states
between `f'result(i)` and `f'result(j)` holds between the names the call
destructures into (`low: T, high: T = f(...)`), when each name's type holds every
value of the corresponding result type. A name of a narrower type is taken at
its declared type, with no relation to the other results.

<!-- R-11-ENSURE-3, robust, E_ATTR -->
**Previous values.** `p'old` denotes the value of parameter `p` on
entry. It is legal only in an `ensure` clause and only on a `mutable`
parameter (`E_ATTR` otherwise): every other parameter is immutable, so
`'old` would be redundant.

<!-- R-11-ENSURE-4, normal -->
**Snapshots.** The compiler keeps the entry value of `p` only where an
`ensure` names `p'old` and the check is not proven away. The no-copy
guarantee of `mutable` (R-00-MUTABLE-18) covers the function body,
not contract checking.

<!-- R-11-ENSURE-5, robust, E_UNPROVEN -->
**Timing and failure.** Postconditions are checked at every normal
return, after the return values are computed and the function's own
`with` releases have completed; never on a panic exit. A violation is
an `AssertError` whose `kind` is `Postcondition` (a violated
`require` is `Precondition`): a failed `ensure` is the function's bug,
a failed `require` the caller's. Both are logic panics (R-15-CAT-6):
the compiler proves a callee's `ensure` clauses from its `require`
clauses and each `require` at its call sites, or rejects the program,
so in an accepted program neither fails.

<!-- R-11-ENSURE-6, normal -->
**Separate slots and externals.** The `ensure` clauses of an
`is separate` slot (§11.1.3) bind every provider: they are a proof
obligation of the provider's body, discharged when the provider is
compiled against the slot (R-12-IMPL-2), and its consumers and their
callers rely on them, so no provider can bypass them. The `ensure`
clauses of an `is external` function (§16.1) cannot be proven: they
are checked on return from the foreign code, and a violation means
the foreign code broke its documented promise — a `ForeignFault`
(R-15-CAT-7, R-16-TRUST-1).

<!-- R-11-ENSURE-7, robust, E_FUNCTION_FORM -->
**Yield functions** take only `ensure none` (§11.8): a generator has
no single return at which a postcondition could be checked.

## 11.2 Multiple return values

<!-- R-11-RET-1, normal -->
A function may return a single value, a group, or multiple
values.

### 11.2.1 Returning a group

<!-- R-11-RET-2, normal -->
A function may return a group, bundling named fields.

```brava
function midpoint(a: Vector, b: Vector) return Vector
    require none
    ensure  none
is
    return Vector(dx = (a.dx + b.dx) / 2.0,
                  dy = (a.dy + b.dy) / 2.0)
end midpoint
```

<!-- R-11-RET-7, normal -->
**A returned group keeps the facts about the group it copies.** A group
a function returns is, field by field, the group it copies: `return s`
of a group variable `s` is `T(from s)` (R-04-TEMPLATE-1), which returns
every field of `s`, and `T(from s, f = e)` returns every field of `s`
but `f`; a group-typed field is copied whole (`inner = s.inner`). The
analysis (R-00-VERIFY-5) reads each copied numeric field `result.p`
(`p` a field path, `result.inner.keep` among them) as equal to `s.p`,
so every fact the contract and the body give about the numeric fields
of `s` holds of the same fields of the result: a bound (`s.now <= N`),
a relation between two fields (`s.keep < s.top`), the same through a
nested group (`s.inner.keep < s.inner.top`). An `ensure` that restates
the fact over `f'result` is proven. A field the return sets to another
expression is known from that expression alone. A copied `Boolean` or
enumeration field of the group itself (not of a nested group) is read
as in R-00-VERIFY-5: each value the field can take is analysed on its
own.

```brava
type Tick is 0..1_000_000
type Pair is group keep: Tick; top: Tick end Pair
type Deadline is group inner: Pair; alarm: Boolean end Deadline

function renew(p: Pair) return Pair
    require p.keep < p.top
    ensure  renew'result.keep < renew'result.top
is
    return p                      # every field of p, so its relation too
end renew

function stamp(d: Deadline) return Deadline
    require d.inner.keep < d.inner.top
    ensure  stamp'result.inner.keep < stamp'result.inner.top
is
    return Deadline(from d, alarm = FALSE)   # inner copied whole
end stamp
```

<!-- R-11-RET-8, normal -->
**A predicate over a group that holds a group.** A function whose
body is one `return` of a condition and whose parameter types bind
without changing the value (ranges, `Integral`, decimals, `Boolean`,
and groups of those, a group field that is itself such a group
included, to any depth) is a predicate (R-11-REQUIRE-1). `require
ok(c)` gives the body the facts the condition of `ok` states of every
field it reads, `c.cfg.keep <= 5` through the nested group `cfg`
among them, as the same condition written in the `require` does. The
condition of a predicate reads fields of its parameters (see
R-11-RET-9 for the calls it may make).

```brava
type Clock is group now: Tick; cfg: Pair end Clock

function clock_ok(c: Clock) return Boolean require none ensure none is
    return c.now <= 990_000 and c.cfg.keep <= 5
end clock_ok

function advance(c: Clock) return Tick
    require clock_ok(c)
    ensure  none
is
    return c.now + 10 + c.cfg.keep      # at most 990_015
end advance
```

<!-- R-11-RET-9, normal -->
**Predicates that call predicates, field-path arguments, enumeration
literals.** The condition of a predicate (R-11-RET-8) may call another
predicate and compare to an enumeration literal. A call is read as the
callee's condition with the arguments substituted when each argument is
a parameter, a field path of one (`cfg_ok(s.cfg)`), or a literal
(`permitted(s.role, ArchiveLog)`), the callee is a
predicate with no `ensure` clause other than `none`, and the nesting is
at most five calls deep. A call outside these bounds, a self-calling
predicate included, gives no facts: the proof then rests on the other
conjuncts. An enumeration literal in a comparison (`s.mode == Run`) is
a fact about the enumeration field, and an enumeration parameter binds
without changing the value, so it may be a predicate parameter.

```brava
function st_ok(s: State) return Boolean require none ensure none is
    return s.now <= 990_000 and cfg_ok(s.cfg)
end st_ok
```

<!-- R-11-REQUIRE-8, normal -->
**A disjunctive `require` is analysed alternative by alternative.** A
`require` whose condition combines `or`, `and` and `not` over comparisons
(through predicate calls, R-11-RET-9, so an `invariant` clause is covered,
R-04-INV-3) holds in one of its alternatives, and the body is proven once from
each, with the narrowing and the relational facts that alternative states
(`s.latch == Locked` in the first, `s.now < s.latch_deadline` in the second),
for every `require` of the function in turn. Every alternative proof has to
discharge the obligations of the body, so a result proven on each is proven on
all. The analysis tries the joined entry first, then the alternatives with a cap of 8
(a `require` that would pass 8 alternatives is split no further), then, if the body is still
unproven, the alternatives with a cap of 64: a function whose invariant has up to six
disjunctive clauses is carried, and a function that needs no more pays the cost of the
first cap only. A `require` that passes the second cap is split no further, which loses
precision and never soundness. A negated comparison of an enumeration field
(`not (s.entry == Halted)`) narrows the field to the other literals of its enumeration
in the alternative that holds it, and the alternatives joined at the entry keep the
enumeration. The copy `S(from s, …)` of a group and `return s` carry the facts of each
alternative to the result (R-11-RET-7), so a disjunction over the fields that
the body preserves holds of the result.

<!-- R-11-REQUIRE-9, normal -->
**An early `return` under `and` / `or` is analysed per way the condition fails.** In a block
`if A and B <body ending in return> end if; rest`, the rest runs where `A` is false or
where `A` is true and `B` false; the analysis proves it once for each of those ways
(`and` and `or` short-circuit, so the program is the same: `if A then (if B then body else rest)
else rest`), so a disjunction the negated condition states (`latch == Locked or later <
deadline` from `not (latch == Unlocked and later >= deadline)`) holds of the rest. The split
makes at most three copies of the rest and of the body, and at most 120 statements are added
to a function; a condition past those bounds is analysed as a whole, which loses precision
and never soundness.

```brava
function step(s: Station) return Station require s.latch == Locked or s.now < s.latch_deadline
    ensure step'result.latch == Locked or step'result.now < step'result.latch_deadline
is
    later: Tick = s.now + 1
    if s.latch == Unlocked and later >= s.latch_deadline
        return Station(from s, now = later, latch = Locked)
    end if
    return Station(from s, now = later)   # latch Locked, or later < deadline
end step
```


```brava
function note(s: Station) return Station
    require s.latch == Locked or s.now < s.latch_deadline
    ensure  note'result.latch == Locked or note'result.now < note'result.latch_deadline
is
    return Station(from s, alarm = TRUE)    # both alternatives are carried over
end note
```

<!-- R-11-REQUIRE-10, normal -->
**The rest of a block after a call is analysed per alternative of the callee's `ensure`.** After
`x = f(args)` or `x: T = f(args)`, the clauses of `f`'s `ensure` of the shape `g(f'result)`, a call
of a predicate on the result alone, are facts about `x` (`g(x)`), read as the `require` of
R-11-REQUIRE-8 is: the predicate's disjunctive condition (R-11-RET-8, R-11-RET-9) is split into its
alternatives, and the rest of the block is proven once from each, with the facts of the clauses
added to the state as those of a `require` are. The analysis tries the rest from the
joined state first and splits only when that does not prove it, so a block that proves without the
split is analysed from the joined state alone. The clauses are used only when the result type of `f` and the type of
`x` bind a value unchanged (every scalar but a float, and lists and records of such types), so `x`
holds the value `f` returned. The alternatives are carried through the following statements and joined
at the next call that adds clauses and at the end of the block, so the cost grows with the number of
calls, not with its power; the split has the cap of 64 alternatives of R-11-REQUIRE-8, a state that
would pass it is left unsplit, which loses precision and never soundness. The alternatives must end
in states of one shape (the same names and types), or the block is unproven; a `move` statement after
a split is unproven.

```brava
function tick(s: Station) return Station require ok(s) ensure ok(tick'result) is
    return Station(from s, now = s.now + 1)
end tick

function record(s: Station) return Station require ok(s) ensure none is
    return Station(from s, alarm = TRUE)
end record

function step2(s: Station) return Station require ok(s) ensure none is
    t: Station = tick(s)       # ok(t) holds: t.latch == Locked or t.now < t.latch_deadline
    return record(t)           # require ok(t) is discharged
end step2
```

### 11.2.2 Returning multiple values

<!-- R-11-RET-3, normal -->
A function may return multiple values by listing the types
separated by commas. The `return` statement provides a
matching list, or one call of a function with as many results,
whose results it returns as its own (`return divide(a, b)`).
Each value, or each result of that call, binds to the declared
result in its position as a declaration binds its value: no
implicit conversion (R-02-CONV-1), range-checked
(R-02-ARITH-4).

```brava
function divide(a: Integral, b: Integral) return Integral, Integral
    require none
    ensure  none
is
    return Math.quotient(a, b), Math.remainder(a, b)
end divide
```

<!-- R-11-RET-4, robust, E_TYPE -->
The caller must destructure the result into named variables.
A new variable in a destructuring is declared with its type,
like any declaration (R-04-ANNOT-1); a bare name is an
assignment to an existing variable. The two may be mixed, one
choice per target. There is one target per result, `_` for a
result not kept, and each result binds to its target as a
declaration or an assignment binds its value (R-02-CONV-1,
R-02-ARITH-4); a different count or a result that does not
bind is `E_TYPE`.

```brava
quotient: Tally, remainder: Tally = divide(17, 5)   # declares both
quotient, remainder = divide(23, 4)                 # assigns both
roll: DieFace, gen = next_roll(gen)                # declares roll, assigns gen
```

<!-- R-11-RET-5, normal -->
The destructured variables follow normal naming rules:
lowercase names are variables that may be reassigned;
uppercase names are constants.

<!-- R-11-RET-6, robust, E_FUNCTION_FORM -->
Parentheses are never used around multiple return values,
either in the type signature, the return statement, or the
destructuring site. Emits `E_FUNCTION_FORM`.

## 11.3 Local constants and variables

<!-- R-11-LOCAL-1, normal -->
Uppercase names are single-assignment constants. Lowercase
names are variables that may be reassigned within the
function.

<!-- R-11-LOCAL-2, normal -->
A local declaration is valid anywhere a statement is valid.
Each local is visible from its declaration to the end of its
enclosing block — the function body, or a loop / if / case
arm in which the declaration appears. A local declared at
function-body level is visible until `end name`; a local
declared inside a loop is visible only until the matching
`end while` / `end for`.

```brava
function search(items: List(Point),
                target: Point,
                limit: Coordinate)
    return @Integral
    require none
    ensure  none
is
    position: Quantity = 1                         # visible to end of function
    total: Quantity = count(items)                 # precomputed from parameter
    while position <= total
        gap: Coordinate = distance(items[position], target)  # visible only in this loop
        if gap < limit
            return position
        end if
        position = position + 1
    end while
    return NONE
end search
```

### 11.3.1 No shadowing

<!-- R-11-SHADOW-1, robust, E_SHADOW -->
A local declaration must not reuse a name that is already
visible in any enclosing scope — function parameters, outer
block locals, or the declaration section. The compiler rejects
any shadowed name as a compile error. In a constructor body the
class's fields are in scope, so a parameter or local named like a
field is shadowing too (R-07-CTOR-8). A private class function with
the same name and parameter types as a visible package function shadows
it and is rejected likewise (R-07-STRUCT-9).

```brava
function reset(start: Integral) return Integral
    require none
    ensure  none
is
    start: Quantity = 0              # compile error: start is a parameter
    ...
end reset

function scan() return Integral
    require none
    ensure  none
is
    seen: Quantity = 0
    for item in items
        seen: Quantity = 1          # compile error: seen declared in outer scope
    end for
    ...
end scan
```

<!-- R-11-SHADOW-2, robust, E_SHADOW -->
**Type parameters.** A type parameter is a single capital letter and
every type name has two or more characters (R-01-IDENT_CASE-13), so a
type parameter never hides a type. Inside a generic class, group or
type, a letter the enclosing declaration lists denotes that parameter
in every function declared there; a letter it does not list is a fresh
parameter of the function (R-11-TYPEPARAM-3). A `type` parameter
(R-11-TYPEPARAM-1) may not re-introduce a letter the enclosing
declaration lists: that is `E_SHADOW`.

```brava
class Box(T) is
    item: T

    function item_of(b: Box(T)) return T            # T is Box's parameter
        require none
        ensure  none

    function wrap(b: Box(T), other: U) return Box(U) # U is wrap's own
        require none
        ensure  none

    function cast(b: Box(T), to: type T) return T    # compile error:
        require none                                 #   T is Box's parameter
        ensure  none
end Box
```

### 11.3.2 Type annotations on declarations

<!-- R-11-ANNOT-1, normal -->
Every local declaration has the form `name: Type = expression`.

<!-- R-11-ANNOT-2, robust, E_UNRESOLVED_IDENTIFIER -->
The type annotation is required, without exception (§4.7). A
constructor call on the right-hand side does not exempt it.

```brava
seen: Quantity = 0                # valid: Quantity is explicit
gap: Coordinate = distance(a, b) # valid: Coordinate is explicit
leaf: TreeNode = TreeNode(value = 1, left = NONE, right = NONE)
                               # valid: annotated
leaf = TreeNode(value = 1, left = NONE, right = NONE)
                               # compile error unless leaf is already declared
seen = 0                          # compile error: not a declaration (no colon),
                               #   and not an assignment (seen not declared)
```

<!-- R-11-ANNOT-3, normal -->
`for` loop variables are the one exception. Their type is
inferred from the iterable (see section 10.3) and no
annotation is needed or permitted. `with` bindings
(R-15-WITH-23) and `select` branch bindings (R-13-SELECT-6) are
annotated like every other declaration.

## 11.4 Named arguments

<!-- R-11-ARGORDER-1, normal -->
**Argument expressions are evaluated in source order.** The arguments of a
call are evaluated left to right as written at the call, whatever order of
parameters their names bind them to: in `combine(second = mark(2), first =
mark(1))`, `mark(2)` runs first. The values are then bound to parameters by name.
When several argument expressions panic, the panic is the first one in source
order.

<!-- R-11-NODEFAULT-1, robust, E_FUNCTION_FORM -->
**No parameter defaults.** A parameter declaration has no `= value`,
in functions and constructors alike; every call supplies every
parameter. A shorter call is an overload whose body calls the fuller
one, so the default value is visible code. Many optional settings are
passed as one group whose members have defaults or are `@T = NONE`
(R-04-DEF-2, R-04-OPT_NONE-1); group member defaults stay, since group
construction always names its members (R-04-NAMED-1).

```brava
function log(message: String, level: Severity)
    require none
    ensure  none
is
    ...
end log

function log(message: String)              # the shorter call
    require none
    ensure  none
is
    log(message, Info)
end log

group ConnectOptions is
    timeout: Seconds = 10
    retries: Attempts = 3
    tls: Boolean = FALSE
end ConnectOptions

connect("host", ConnectOptions(timeout = 30))
```

<!-- R-11-ARITY-1, robust, E3001 -->
**Call arity.** A call supplies exactly one argument per parameter of
the function it selects. The method form `x.f(args)` is `f(x, args)`,
so its receiver is the first argument and `args` supply the
remaining parameters. A call whose argument count matches no overload
of the name it calls is a compile error, in the bare, package-qualified
and method forms alike.

<!-- R-11-NAMED-1, normal -->
Named arguments allow supplying parameters in any order.
Positional arguments come first, named arguments after. In overload
resolution a named argument matches the parameter of that name: an
overload without such a parameter is not a candidate.

```brava
log("disk full", level = Warning)   # named
log("disk full", Warning)           # positional
log("started")                      # the one-parameter overload
```

<!-- R-11-TYPEPARAM-1, normal -->
**Type parameters as arguments.** A parameter written `name: type T`
(optionally `name: type T: Contract`) takes a type, not a value; the
call passes a type name, positionally or by name, and `T` is bound to
it for the signature and body. This is how a function whose result
type is chosen by the caller is declared:
`round(x: T: Numeric, to: type U: Numeric, mode: Rounding) return U`,
called `round(a * b, to = Currency, mode = HalfEven)`;
`Discrete.val(of: type T: Discrete, n: Integral) return T`, called
`val(Suit, 2)`.

<!-- R-11-TYPEPARAM-3, robust, E_UNRESOLVED_IDENTIFIER -->
**Introduction by spelling.** A single capital letter in a function
signature is a type parameter of that function, introduced by writing
it (R-01-IDENT_CASE-13), unless an enclosing generic class, group or
type lists it (R-11-SHADOW-2); every occurrence in the signature and
body denotes the same parameter, and a contract is written at its first
occurrence (`List(T: Comparable)`, `x: T: Comparable`, R-07-PARAM-5).
A function has no type-parameter list of its own. Every
type-category name — two or more characters — must name a visible type:
an unknown one is an undeclared-name error, `E_UNRESOLVED_IDENTIFIER`,
never a placeholder, so a misspelt type name cannot silently make a
function generic and no import can change what a signature means. The type arguments are never written at a call: they
are inferred from the arguments (R-07-PARAM-5), so
`first(names)` instantiates `T` from `names`. A type that no
parameter's type mentions is chosen by the caller and is a `type`
parameter instead (R-11-TYPEPARAM-1).

```brava
function first(items: List(T)) return T
    require count(items) >= 1
    ensure  none

function largest(items: List(T: Comparable)) return T
    require count(items) >= 1
    ensure  none

function total(amounts: List(Ammount)) return Integral   # compile error:
    require none                                         #   Ammount is undeclared
    ensure  none
```

<!-- R-11-TYPEPARAM-4, robust, E_TYPE -->
**Type parameters are rigid.** A generic body is type-checked once, for
the parameter itself: it must be valid for every type the parameter's
contract admits and may use only what that contract provides
(R-07-PARAM-5); an unconstrained parameter supports only what every
type does (binding, passing, returning, holding in a collection). A
body that type-checks only by fixing the parameter to a particular type
is rejected with `E_TYPE`. Range proofs still see each
instantiation's bounds (R-00-VERIFY-4, §17.4).

```brava
function doubled(x: T: Comparable) return T
    require none
    ensure  none
is
    return x + x               # compile error: Comparable provides no "+"
end doubled

function shout(x: T) return String
    require none
    ensure  none
is
    return x & "!"             # compile error: valid only if T is String
end shout
```

<!-- R-11-TYPEPARAM-5, robust, E_UNIT_MISMATCH -->
**Units of type parameters.** A type parameter has a unit (§2.14),
fixed and unknown throughout the declaration that introduces it; in a
unit expression a type parameter denotes its unit, and in an expression
`U'unit` is the quantity one of it (R-02-UNIT-12). Where the
parameter's contract is written (R-11-TYPEPARAM-3), the contract may be
followed by `unit U`, which requires the unit of the type argument to
be `U`; `U` is a unit expression (R-02-UNIT-4) and may name type
parameters introduced earlier in the signature. The body is checked
once, at its definition, with each parameter's unit as stated, or
unknown where nothing is stated (R-11-TYPEPARAM-4), and each call
checks the stated units against its type arguments, with the
diagnostics of a binding (R-02-UNIT-8). A function whose result has the
unit of its argument needs no clause: `T + T` is in the unit of `T`
whatever that is, and the literal zero is in every unit
(R-02-UNIT-6).

```brava
function mean(a: T: Approximate, b: T) return T
    require none
    ensure  none
is
    return (a + b) / 2.0       # T + T is in the unit of T, and so is T over a plain number
end mean

function kinetic_energy(mass: M: Approximate, speed: V: Approximate,
                        to: type E: Approximate unit M * V ** 2) return E
    require none
    ensure  none
is
    return 0.5 * mass * speed ** 2
end kinetic_energy

energy: Joules = kinetic_energy(mass, speed, to = Joules)    # kg · (m/s)² is the joule: accepted
power:  Watts  = kinetic_energy(mass, speed, to = Watts)     # compile error: E_DIMENSION_MISMATCH

function wrapped(angle: T: Approximate unit Radian) return T   # held to one unit: degrees need not apply
    require none
    ensure  none
```

*Non-normative status note.* Implemented for functions; a `unit`
clause on a group's or a class's type parameter is rejected (`E_TYPE`)
until it is implemented.

<!-- R-11-POSPARAM-1, robust, E_TYPE -->
**Dependent parameters and results.** A parameter may have the type
`Position(p)` or `@Position(p)` (§2.13) where `p` is an earlier
parameter of the same function of a `List` type, ordinary or `mutable`.
Inside the body such a parameter is a position of `p`'s value: `p[i]`
needs no proof, and element updates `p[i] = v` of a `mutable` `p` keep
it live, while any other assignment to `p` kills it (R-02-POS-6). A
result type (or a yield element type, §11.8) may be `Position(p)` or
`@Position(p)` for a parameter `p`. At a call, the argument for a
`Position(p)` parameter must be a position of the variable passed for
`p` — the same binding, live (R-02-POS-6) — else `E_TYPE`; a position
result is a `Position(ys)` when the argument for `p` is the variable
`ys`, and widens to `Integral` (R-02-POS-2) for any other argument
expression. A loan of `ys` still kills the caller's positions of `ys`
after the call, whatever the callee does (R-02-POS-6).

```brava
function swap(mutable xs: List(T), i: Position(xs), j: Position(xs))
    require none
    ensure  none
is
    held: T = xs[i]               # no proof needed
    xs[i] = xs[j]                 # element updates keep i and j live
    xs[j] = held
end swap

function largest_at(xs: List(T: Comparable)) return @Position(xs)
    require none
    ensure  none
is
    best: @Position(xs) = first_position(xs)
    if not best?
        return NONE
    end if
    top: Position(xs) = best
    for i in xs'range
        if xs[top] < xs[i]
            top = i
        end if
    end for
    return top
end largest_at

mutable cards: List(Card) = deal()
spot: @Position(cards) = largest_at(cards)     # a position of cards
front: @Position(cards) = first_position(cards)
if spot? and front?
    swap(mutable cards, front, spot)           # spot and front die here
end if
```

## 11.5 Recursion

<!-- R-11-RECUR-1, normal -->
Functions may call themselves.

```brava
function factorial(n: Integral) return Integral
    require none
    ensure  none
is
    if n == 0
        return 1
    end if
    return n * factorial(n - 1)
end factorial
```

<!-- R-11-RECUR-2, robust, E_RECURSION -->
Under the certified no-allocation profile (§14.5), the call graph of
the steady state must be acyclic: a cycle reachable from the
steady-state function or from a task body is rejected with
`E_RECURSION`, so each task's worst-case stack is computable
(R-14-NOALLOC-9).

## 11.6 Nested functions

<!-- R-11-NEST-1, normal -->
Functions may be defined inside other functions. The inner
function is visible only within the enclosing function. Nested
functions can see the enclosing scope (parameters and locals),
which allows them to capture context without explicit parameter
passing.

<!-- R-11-NEST-2, robust, E_TYPE -->
Nested functions are downward-only: they may be passed as
arguments to other functions. They may not be returned, stored
in a variable, stored in a field, or placed in a collection. The
nested function is guaranteed to die with the enclosing stack
frame, which is suspended for the whole of any call that receives
it.

```brava
function length(v: Vector) return Coordinate
    require none
    ensure  none
is
    function square(n: Coordinate) return Coordinate
        require none
        ensure  none
    is
        return n * n
    end square
    LEN: Coordinate = square(v.dx) + square(v.dy)
    return sqrt(LEN)
end length
```

Nested functions that capture enclosing scope may be passed as
arguments:

```brava
function plan_path(grid: Grid,
                   start: Cell,
                   goal: Cell,
                   terrain: TerrainMap) return Path
    require none
    ensure  none
is

    # Captures 'terrain' and 'grid' from enclosing scope.
    function cost(origin: Cell, to: Cell) return Cost
        require none
        ensure  none
    is
        SLOPE: Coordinate = slope_at(terrain, to.position)
        if SLOPE > MAX_SLOPE
            return MAX_COST
        end if
        return Cost(SLOPE * SLOPE_FACTOR)
    end cost

    # Captures 'goal' from enclosing scope.
    function heuristic(origin: Cell) return Cost
        require none
        ensure  none
    is
        return Cost(distance(origin.position, goal.position))
    end heuristic

    # Nested functions passed to generic A*. Legal: loan semantics.
    return astar(grid, start, goal, cost, heuristic)
end plan_path
```

<!-- R-11-NEST-3, robust, E_TYPE -->
The compiler enforces the loan rule: a nested function may
appear as an argument in a call expression, but nowhere else.

```brava
stored: CostFunction = cost                     # compile error: cannot store nested function
return cost                                 # compile error: cannot return nested function
callbacks: List(CostFunction) = List(cost) # compile error: cannot store in collection
```

<!-- R-11-NEST-4, normal -->
Top-level and package-level functions have no restrictions —
they can be passed, returned, and stored freely because they
capture no enclosing scope.

<!-- R-11-NEST-5, robust, E_IMMUTABLE -->
Capture is read-only. A nested function may read the enclosing
parameters and locals it names; assigning to a captured variable
is a compile error. Passing `cost` to `astar` therefore cannot
change `plan_path`'s locals.

<!-- R-11-NEST-6, normal -->
A captured variable's value is the one it holds when the nested
function is called or passed. The enclosing function is suspended
during that call, so the value cannot change mid-call.

```brava
function demo() return Total
    require none
    ensure  none
is
    level: Total = 1
    function read_level() return Total
        require none
        ensure  none
    is
        return level
    end read_level
    first: Total = apply(read_level)      # read_level sees level = 1
    level = 2
    second: Total = apply(read_level)     # read_level sees level = 2
    return first + second        # 3
end demo
```

<!-- R-11-NEST-7, robust, E_MUTABLE_ESCAPE -->
A nested function may not capture a `mutable` local or parameter
(the no-alias rule, R-00-MUTABLE-4). Pass it as an argument
instead: read it through an ordinary parameter, or lend it to a
`mutable` one.

<!-- R-11-NEST-8, robust, E_RELEASABLE_MOVED -->
Capturing a `with` binding (or a borrowed `Releasable` parameter)
is a read-only borrow (R-15-WITH-16, R-15-WITH-17): the binding
may not be moved anywhere in the nested function's body. The
enclosing function may move it after the call that received the
nested function returns; a later call or pass of that nested
function then reads a dead binding and is a compile error
(R-15-WITH-4).

A function that must carry data takes it as an explicit group,
passed alongside a top-level function; nested functions carry
none beyond the call that receives them.

## 11.7 Functions as arguments

<!-- R-11-FNARG-1, normal -->
Top-level and package-level functions may be passed as
arguments to other functions.

```brava
function apply(f: function(Coordinate) return Coordinate,
               v: Vector) return Vector
    require none
    ensure  none
is
    return Vector(dx = f(v.dx),
                  dy = f(v.dy))
end apply
```

<!-- R-11-FNARG-2, normal -->
**Top-level function values are first-class.** A top-level or
package-level function may be passed, returned, stored in a variable,
a field or a collection, and registered with a runtime package (for
example `Panic.register(deliver)`, §15.9.1). Its type is a function
type `function(T, …) return R`, with its effects
(§11.7.1); it captures nothing, so it carries no state. A call through
it is an ordinary typed call: there is no untyped code address, no
run-time contract dispatch and no vtable (contracts are compile-time
only, §6). Nested functions remain downward-only (R-11-NEST-2).

### 11.7.1 Effects in function types

<!-- R-11-FNTYPE-1, normal -->
**A function type states its effects.** After the return type it may
say `impure` and give a `panics` clause: `panics none`, `panics A | B
| …` (catchable panic types, as for `is separate`, R-11-SEPARATE-3) or
`panics any` (every catchable panic). Omitted, a function type is the
strictest: pure and `panics none`.

```brava
handler:  function(Event) return Action                        # pure, panics none
reader:   function(Path) return Text impure panics FileFailure
reporter: function(PanicRecord) return SinkResult impure panics any
```

<!-- R-11-FNTYPE-2, robust, E_FUNCTION_EFFECTS -->
**Checked where the value is created.** Naming a function where a
function type is expected — an argument, an initialiser, a field or
element, a return value, a registration — creates a value of that type,
and the function's inferred purity and panic set (§0.2, R-00-PURITY-5)
must fit the type: an impure function only where the type says
`impure`, and every catchable panic it may raise listed or covered by
`panics any`. A value of one function type is accepted where another
is expected when the parameter and return types are the same and its
effects fit: pure fits `impure`, a smaller set fits a larger, every set
fits `panics any`. The resource panics any call may raise —
`StackExhausted`, `AllocationFailure` and `TaskCancelled` (R-15-CAT-4) —
belong to every call, so a `panics` clause need not list them and `panics
none` means no payloads beyond those. Otherwise the program is rejected with
`E_FUNCTION_EFFECTS`. The check is local to the creating unit, so a
value arriving from a package compiled later still has the effects
its type states.

```brava
function launch_time() return Timestamp               # pure: a package constant
    require none
    ensure  none
is
    return LAUNCH
end launch_time

function current_time() return Timestamp              # impure: reads the clock
    require none
    ensure  none
is
    return Clock.now()
end current_time

fixed:   function() return Timestamp = launch_time          # valid
reading: function() return Timestamp = current_time  # E_FUNCTION_EFFECTS: impure
clock:   function() return Timestamp impure = current_time  # valid
```

<!-- R-11-FNTYPE-3, normal -->
**Calls are precise.** A call through a function-typed parameter of
the enclosing function takes the purity and panic set of the function
passed at each call site (R-00-PURITY-5, item 1); the declared effects
bound what may be passed. A call through any other function value —
read from a field or a collection, or returned by a call — has exactly
the declared purity and panic set (R-00-PURITY-5, item 2). Only a type
declaring `panics any` contributes an open set to a `try` union
(R-15-TRY-8).

<!-- R-11-FNTYPE-4, normal -->
**Effects only.** A function type carries purity and a panic set, not
retention or allocation: a call through a function value that is not a
parameter counts every collection or class parameter as retaining
(R-00-MUTABLE-22), and in the certified profile it stays rejected in
the steady state, its callee and frame being unknown (R-14-NOALLOC-6).

<!-- R-11-FNTYPE-5, robust, E_UNPROVEN -->
**Preconditions of function values.** A function type states no
precondition, so the type of a function value promises its caller
nothing beyond the parameter types, and that type is all a caller knows
(R-11-FNARG-2, R-00-VERIFY-5). The `require` of the function called is
still a logic panic when false (R-11-REQUIRE-2). A function therefore
becomes a value — as an argument, an initialiser, a field or element, a
return value or a registration (R-11-FNTYPE-2) — only where its
`require` holds for every argument of its parameter types; otherwise
the program is rejected with `E_UNPROVEN` at that place. A call through
a function value then has no precondition left to prove: it binds its
arguments to the parameter types like any call (R-00-VERIFY-4). Like
the effects check, this one is local to the creating unit, so a value
arriving from any package can be called on the strength of its type.
A function that will be a value states its limits as parameter types.

```brava
type Percent is 0..100

function small(k: Integral) return Integral require k <= 100 ensure none is
    return k * 2
end small

function tiny(k: Percent) return Integral require none ensure none is
    return k * 2
end tiny

function apply(f: function(Integral) return Integral, k: Integral)
    return Integral require none ensure none is
    return f(k)
end apply

function scale(f: function(Percent) return Integral, k: Percent)
    return Integral require none ensure none is
    return f(k)
end scale

# small(5)          valid: a call by name proves small's require for 5
# apply(small, 5)   E_UNPROVEN: small's require does not hold for every Integral
# scale(tiny, 5)    valid: tiny's limit is its parameter type
```

## 11.8 Yield

<!-- R-11-YIELD-1, normal -->
A function using `yield` produces an Iterable sequence.
`yield` suspends the function, delivering one element. The
next iteration resumes after the `yield`. The function
terminates by reaching `end` — no more elements.

A yield function's contract is `require …` and `ensure none` only
(R-11-ENSURE-7).

<!-- R-11-YIELD-12, normal -->
Laziness is normative. A yield function is a coroutine: each
`next` on one of its iterators runs the body to the next `yield`
and no further. In the core a generator is an iterator whose state
is its locals plus a resume point (the standard state-machine
translation). An implementation that runs the body ahead of the
consumer — materialising the sequence eagerly — does not conform:
it can loop forever on an infinite generator, panic on an element
the consumer never requests, and perform an impure generator's
effects before the consumer's loop body runs (see §11.8.5).

```brava
type FibValue is 0..1_000_000_000_000

function fibonacci() yield FibValue
    require none
    ensure  none
is
    current: FibValue = 0
    upcoming: FibValue = 1
    while TRUE
        yield current
        temp: FibValue = current
        current = upcoming
        upcoming = temp + upcoming
    end while
end fibonacci
```

```brava
for n in fibonacci()
    exit when n > 1_000_000
    Io.print_line(f"{n}")
end for
```

### 11.8.1 Multi-value yield

<!-- R-11-YIELD-2, normal -->
A yield function may declare more than one element type,
separated by commas. Each `yield` then supplies the same
number of values, in the same order, and consumers in `for`
loops bind matching variables.

```brava
type Price is delta 0.01 0.0..1_000_000.0

function consecutive_days(prices: List(Price))
    yield Position(prices), Price, Price
    require none
    ensure  none
is
    for i in prices'range
        before: @Position(prices) = previous(i)
        if before?                       # narrowed to Position(prices)
            yield i, prices[before], prices[i]   # proven by type (R-02-POS-5)
        end if
    end for
end consecutive_days

for day, prev, curr in consecutive_days(closing_prices)
    Io.print_line(f"day {day}: prev {prev}, curr {curr}")
end for
```

<!-- R-11-YIELD-3, robust, E_TYPE -->
The arity of every `yield` statement must match the number of
declared yield types. The arity of every `for` binding must
match too: a 3-value yield iterator can only be consumed by
`for a, b, c in …`, not by `for x in …`. Multi-value yield is
the iterator analogue of multi-value `return` (§11.2.2).

### 11.8.2 Yield from

<!-- R-11-YIELD-4, normal -->
`yield from` delegates to an inner iterable, delivering all
of its elements as if they were yielded individually.

```brava
type NodeValue is 0..1_000_000

group TreeNode is
    value: NodeValue
    left:  @TreeNode
    right: @TreeNode
end TreeNode

function traverse(node: @TreeNode) yield NodeValue
    require none
    ensure  none
is
    if node?
        yield from traverse(node.left)
        yield node.value
        yield from traverse(node.right)
    end if
end traverse
```

<!-- R-11-YIELD-5, normal -->
Each element is delivered in O(1) amortised time regardless
of nesting depth.

<!-- R-11-YIELD-6, robust, E_TYPE -->
`yield from` accepts any expression of Iterable type. It may
appear anywhere `yield` may appear.

<!-- R-11-YIELD-11, normal -->
The compiler transforms yield functions into Iterator
implementations, which follow the `Iterator(T)` contract of
§6.4.1: each `next(mutable it)` advances the iterator by
loan. Yield functions are pure if their body is pure. Query chain operations are defined in terms of yield
internally.

### 11.8.3 Mutable parameters and captures forbidden on yield functions

<!-- R-11-YIELD-7, robust, E_TYPE -->
A yield function must not declare any parameter as `mutable`,
and must not capture any `mutable` local from an enclosing
scope.

Both rules follow from the same reasoning: the linear loan
model requires a bounded, predictable loan duration — the
caller's variable is suspended until the callee returns. A
yield function suspends at each `yield` and returns control to
the caller, stretching the loan across an indeterminate number
of yield points.

The parameter case:

```brava
type WindowSize is 1..1024

# compile error: mutable parameter on yield function
function sliding_window(mutable data: List(Byte),
                        size: WindowSize) yield List(Byte)
    require none
    ensure  none
is
    ...
end sliding_window
```

The capture case:

```brava
type SampleCount is 0..1_000_000

function example()
    require none
    ensure  none
is
    mutable thresholds: List(SampleCount) = List(50)

    function gen() yield SampleCount
        require none
        ensure  none
    is
        produced: SampleCount = 0
        while TRUE
            if produced >= thresholds[1]  # compile error: captures mutable local
                yield produced
            end if
            produced = produced + 1
        end while
    end gen
    ...
end example
```

<!-- R-11-YIELD-8, normal -->
Capture of immutable locals, parameters, package-level
constants, and collection values is unaffected — these cannot
change between yield resumptions, so no aliasing hazard
arises.

The rule is symmetric with §13.2.1 spawn capture. Both
constructs suspend execution and resume later, both create
observability of state across the suspension boundary, and
both close that observability by forbidding mutable capture.

<!-- R-11-YIELD-9, robust, E_TYPE -->
The rule extends to query chains (§9.5), which are defined
internally in terms of yield (§11.8.2): a query-chain
predicate may not capture a `mutable` local.

### 11.8.4 Cleanup on early termination

<!-- R-11-YIELD-10, normal -->
When a consumer abandons a yield function before it completes
— by `exit`, `return`, or `panic` in a `for` loop — the yield
function's state machine is destroyed. The compiler must
inject cleanup code that runs the `release` call for every
active `with` block in the suspended coroutine, in reverse
order of acquisition.

```brava
function read_lines(path: String) yield String
    require none
    ensure  none
is
    with file: File = open_file(path)
        while TRUE
            line: @String = read_line(file)
            exit when not line?
            yield line
        end while
    end with
end read_lines

# Consumer abandons early:
for line in read_lines("data.txt")
    exit when line == "STOP"
end for
# Compiler ensures file is released here, even though read_lines
# never reached 'end with'.
```

The mechanism: each state in the yield state machine knows
which `with` blocks are active. The destructor of the state
machine calls `release` for each active resource. This is
deterministic — resources are released at the point the
consuming loop exits, not at some later GC sweep.

<!-- R-11-YIELD-13, robust, E_RELEASABLE_LEAK -->
A yield function whose body can be suspended while holding a
resource — a `yield` (or `yield from`) inside a `with` block, or a
`yield from` a resource-holding generator — produces **`Releasable`
iterators**. Each such iterator owns the suspended `with`
resources; it is move-only under §15.4.1, and its `release` runs
the suspended `with` cleanups (R-11-YIELD-10). The Iterable the
function returns holds no resource — the body has not started — and
copies freely; the resource belongs to each iterator obtained from
it (R-06-ITER-2). A `for` loop owns the iterator through its hidden
binding, which is then a `with mutable` binding (R-10-LOOP-4,
R-15-WITH-16), so ordinary use is unchanged. Copying such an
iterator would duplicate the file handle of `read_lines` above
(double release) and share its file position; R-15-WITH-3 rejects
it.

<!-- R-11-YIELD-14, normal -->
Every other generator's iterators copy freely, including impure
ones that hold no resource; each copy performs its own effects
when advanced (R-06-ITER-5).

### 11.8.5 Implementation status

*Non-normative status note.* The LLVM backend lowers a yield function
as a coroutine (LLVM's switched-resume lowering), which delivers
R-11-YIELD-12. A call of the generator checks its `require` and
captures its arguments in the Iterable value; nothing of the body runs
then. Each iteration of that value (a `for` loop, an `Iterator(T)` from
`iterator()`, `yield from`) starts its own coroutine frame, and each
step runs the body to the next `yield` and no further. This holds
wherever the value goes: returned from a function, stored in a record
field, passed to another function, or copied (each copy iterates
independently, R-11-YIELD-14). An infinite generator is consumed one
element at a time. A panic past the prefix the consumer requests is
never raised; a panic of the body is raised at the step that resumed
it, with the same panic and handlers as a call raising there. An exit,
return or panic of the consumer releases the iteration, which destroys
the suspended frame: the active `with` bindings are released in reverse
order (R-11-YIELD-10), the frame's values are released, and no further
producer code runs. Copies of an `Iterator(T)` share the elements
produced so far, so each keeps its own position (R-06-ITER-5) while
the producer runs only as far as the furthest copy has asked.

A generator its consumer can fuse (a qualified direct consumer) is
inlined into the consumer's loop, with the same behaviour. An
operation that reads an Iterable as a whole (a query or List method,
`count`, a Core function taking a List, a List or Set it is bound to)
runs one complete iteration.
`yield from` resumes each nested producer in turn, so the cost of an
element grows with the depth of delegation (R-11-YIELD-5 asks for
constant time).

Some generators use an eager accumulator, where the body appends
every element to a List before the consumer starts: a nested yield
function, a generic one, one with an owned or function-typed
parameter, one yielding more than eight values, and one whose argument
or element does not fit one machine word (a 128-bit or range value, an
optional scalar, a bounded collection, a group held inline, a
Releasable object). For those, the eager lowering diverges from
R-11-YIELD-12 as follows: an infinite generator never returns, a panic
beyond the consumer's early `exit` is raised, and the effects of an
impure generator, and every `with` block of a resource-holding one,
run before the consumer sees any element.

## 11.9 Function overloading

<!-- R-11-OVERLOAD-1, normal -->
Functions in the same scope may share a name if they differ
in the number or types of their parameters. The compiler
resolves calls by matching argument types. A package's overload set
includes the public functions of the classes it declares
(R-07-STRUCT-8); a class's private functions overload with it only
inside that class body (R-07-STRUCT-9).

```brava
function format(n: Integral) return String
    require none
    ensure  none
function format(c: Coordinate) return String
    require none
    ensure  none
function format(d: Date) return String
    require none
    ensure  none
```

<!-- R-11-OVERLOAD-2, robust, E_NAME_AMBIGUOUS -->
Any possible ambiguity is a compile error. This includes:

- Two overloads differing only in return type.
- Two functions of one package with the same name and parameter
  types, whether free or public in any of its classes (R-07-STRUCT-8).
- Subtype relationships creating overlap.
- Any call site where the compiler cannot select exactly one overload.

<!-- R-11-OVERLOAD-3, robust, E_NAME_AMBIGUOUS -->
**Contracts tell overloads apart.** Two functions of one name whose
parameter lists are the same except that corresponding placeholders
(`x: T: C`, or `to: type U: C`, R-11-TYPEPARAM-1) have different contracts,
or one has none, are overloads exactly when no type satisfies both
contracts. `Approximate`, `Exact` and `Discrete` are pairwise disjoint: a
type is a `digits` type, a `delta` type or a discrete type and nothing
else, and each of the three contracts is satisfied by one of those kinds
(R-06-STD-3). Every other contract overlaps another (`Numeric` holds for
all three kinds' members, `Modular`, `Cyclic`, `Equatable`, `Comparable`,
`Formattable` and every user contract for types of any kind), and a
placeholder without a contract overlaps every contract. Two overloads
whose contracts can all hold together are `E_NAME_AMBIGUOUS` at the later
declaration, whatever a call would pass; another parameter of a different
type already tells them apart (R-11-OVERLOAD-1). A call takes the one
overload whose contracts the argument types, or the type named by `to =`,
satisfy; when none does it is `E_CONTRACT_MISSING` (R-07-PARAM-3). In a
generic body the type named is a type parameter: it satisfies its own
contract and the contracts that contract implies (`Approximate`, `Exact`
and `Discrete` each imply `Numeric`; `Comparable` implies `Equatable`), so
`pick(to = U)` with `U: Approximate` takes the `Approximate` overload at
every instance, and a body whose contract implies none on offer
(`U: Equatable`) is `E_CONTRACT_MISSING` at the call. No call is resolved
by the order of declarations.

```brava
function kind(value: T: Approximate) return String ...   # a digits type
function kind(value: T: Exact) return String ...         # a delta type: distinct
function kind(value: T: Numeric) return String ...       # compile error: E_NAME_AMBIGUOUS,
                                                         # a digits type satisfies both
function pick(to: type U: Approximate) return String ... # distinct from the Exact one
function pick(to: type U: Exact) return String ...       # pick(to = Altitude) takes it
```

## 11.10 Return and panic on all paths

<!-- R-11-RETPATH-1, robust, E_FUNCTION_FORM -->
The compiler verifies that every execution path through a
function with a return type either reaches a `return`
statement or a `panic`.

<!-- R-11-RETPATH-2, normal -->
A `return` statement always takes a value expression. A
function with no return type has no `return` statements — it
runs to `end`.

## 11.11 Discarding return values

<!-- R-11-DISCARD-2, robust, E_DISCARDED_RESULT -->
Discarding the result of a pure call is a compile error: the call
has no observable effect, so writing it as a statement is a
mistake. A call is pure when everything it reaches is pure (§0.2),
including the functions passed to it as arguments. `_ = validate(input)` is
the deliberate form (e.g. to provoke a panic, R-01-DISCARD-1). This
generalises R-00-MUTABLE-16, the collection-operation case. A call
that reaches an impure leaf may appear as a statement, discarding
its result.

## 11.12 No lambdas

<!-- R-11-NOLAMBDA-1, robust, E_LEX_RESERVED -->
Brava does not have anonymous function syntax. `function`
is reserved for top-level declarations and surfaces as
`E_LEX_RESERVED` when written inline. For cases
requiring a function that captures local context, use a
nested function and pass it as an argument (see section
11.6).

## 11.13 Kernels

A kernel is an ordinary pure function that also runs on a GPU, once
per pixel (§17.48). The compiler checks it against the rules of this
section — the rules a GPU adds to those every pure function already
meets — and translates it to WGSL (§16.13).

<!-- R-11-KERNEL-1, robust, E_KERNEL_NOT_STATIC -->
**Where.** `Kernel.shader(f)` is legal only as the initialiser of a
package constant, and `f` is the name of a top-level function (not a
parameter, a local, a field, a constant holding a function value, or a
nested function); else `E_KERNEL_NOT_STATIC`. The compiler checks `f`
against R-11-KERNEL-2..7 at that call and translates it there; the
constant is an immutable immortal object (R-12-CONST-12).

<!-- R-11-KERNEL-2, robust, E_KERNEL_SIGNATURE -->
**Signature.** `f` has exactly two parameters, `(PixelPoint, K)`, and
returns `Pixel`; it is pure and `panics none` (the effects of the
expected function type, R-11-FNTYPE-1/2); neither parameter is
`mutable`. Else `E_KERNEL_SIGNATURE`.

<!-- R-11-KERNEL-3, robust, E_KERNEL_TYPE -->
**Types.** Every value in the kernel — `K`, every parameter, local,
member and intermediate of every function it reaches — has an eligible
type: `Boolean`; an integer range type; a `delta` type (a scaled
integer); an enumeration; a group whose members are eligible; a union
whose variants carry eligible data; `BoundedList(T, N)` with `T`
eligible and `N <= MAX_TABLE`; and `Raster`, only as a direct member of
`K` (a texture), at most `MAX_TEXTURES` of them. Not eligible, with the
reason the diagnostic gives (`E_KERNEL_TYPE`): `digits` types (GPU
floating point is not correctly rounded); `String`, `List`,
`Set`, `Map` and the other growable collections (they allocate); `@T`;
classes other than `Raster`; function values; channel ends, tasks and
every `Releasable` type; `Integral` (it has no storage).

<!-- R-11-KERNEL-4, robust, E_KERNEL_CALL -->
**Calls.** A kernel calls top-level functions whose bodies are
themselves eligible (checked transitively) and the operations of the
kernel library (R-17-KERNEL-8). It does not call a function value, a
nested function, a gateway function, an `is separate` slot or an `is
external` binding, and has no call statement (a kernel function has
no effects): `E_KERNEL_CALL`, naming the chain of calls from `f`.

<!-- R-11-KERNEL_ACYCLIC-4, robust, E_KERNEL_RECURSION -->
**No recursion.** The call graph from `f` is acyclic; else
`E_KERNEL_RECURSION`. WGSL has no recursion, and an acyclic graph has a
static stack bound.

<!-- R-11-KERNEL-5, robust, E_KERNEL_WIDTH -->
**Width.** Every sub-expression's interval (the values its operands'
types allow, §2, R-02-ARITH-5) and every stored value's type lies
within `-2^31 .. 2^31 - 1` or within `0 .. 2^32 - 1`; else
`E_KERNEL_WIDTH`, naming the expression and its worst case. A `delta`
type is measured by its scaled integer. The program fixes it by
narrowing a type or splitting an expression.

<!-- R-11-KERNEL-6, robust, E_KERNEL_LOOP -->
**Loops.** A kernel's loops are `for` loops over a range whose bounds
are static or bounded by eligible types, with a static non-zero step,
or over the elements of a `BoundedList`; `while` and `loop` are not
allowed, nor labelled loops and exits (`E_KERNEL_LOOP`).

<!-- R-11-KERNEL_WORK-6, robust, E_KERNEL_WORK -->
**Bounded work.** The compiler computes a static bound on the
operations one call of `f` performs (trip counts multiplied through
nesting and calls; `exit when` and `next when` do not lower it) and
rejects a bound above `MAX_STEPS` (`E_KERNEL_WORK`). A kernel can
therefore never trip a GPU driver's timeout through a runaway loop, and
its CPU cost per pixel is bounded too.

<!-- R-11-KERNEL-7, robust, E_KERNEL_CALL -->
**Totality.** Logic panics are proven absent in every accepted unit
(R-00-VERIFY-4); R-11-KERNEL-2 excludes explicit panics; R-11-KERNEL-3
excludes allocation, so `AllocationFailure` cannot occur;
R-11-KERNEL_ACYCLIC-4 bounds the stack, so `StackExhausted` cannot
occur. A kernel is therefore total: for every input it returns a pixel.
`say`, the compiler's debugging builtin, has no kernel translation: a
kernel that calls it is `E_KERNEL_CALL`.
