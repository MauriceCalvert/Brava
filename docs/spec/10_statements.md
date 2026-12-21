# 10. Statements

*Normative specification. For design rationale, see [`rationale/07_syntax_and_operators.md`](../rationale/07_syntax_and_operators.md) and [`rationale/15_what_was_rejected.md`](../rationale/15_what_was_rejected.md).*

## 10.1 If

<!-- R-10-IF-1, normal -->
The `if` statement has the form
`if cond ... [elsif cond ...]* [else ...] end if`.

```brava
if condition
    ...
elsif other_condition
    ...
else
    ...
end if
```

<!-- R-10-IF-2, robust, E_TYPE -->
`if` is a statement only. It does not have an expression form.

<!-- R-10-IF-3, normal -->
**A plain `if` is a guard.** An `if` with no `elsif` arm needs no
`else`.

<!-- R-10-IF-4, robust, E_IF_NOT_TOTAL -->
**Chains are total.** An `if` with one or more `elsif` arms is a
multi-way choice. It ends with `else`, or the compiler proves by
R-10-IF-5 that its conditions cover every value of the tested
variable. Otherwise the chain is rejected with `E_IF_NOT_TOTAL`. In
particular a chain whose conditions mix variables or call functions
needs an explicit `else`.

<!-- R-10-IF-5, normal -->
**Decidable coverage.** When every condition of a chain compares one
and the same variable (a local, parameter or field path) with
compile-time constants — by `<`, `<=`, `>`, `>=`, by `==` / `<>` on a
non-float type, or by range membership, possibly combined with `and`,
`or` and `not` — coverage is decided by interval arithmetic over the
variable's declared range. Approximate (`digits`) and decimal
(`delta`) variables qualify, their ordering comparisons being total
(R-02-FLOAT-ZERO-1); `==` is not available on floats.

```brava
type Celsius is digits 6 -273.15..10_000.0

if t < 0.0
    state = Frozen
elsif t < 100.0
    state = Liquid
elsif t < 374.0
    state = Steam
end if                    # rejected (E_IF_NOT_TOTAL): 374.0..10_000.0 uncovered

if t < 0.0
    state = Frozen
elsif t < 100.0
    state = Liquid
elsif t >= 100.0
    state = Steam
end if                    # accepted: the conditions cover -273.15..10_000.0
```

<!-- R-10-IF-6, normal -->
**Unreachable is stated.** An `else` arm the programmer believes
unreachable says so with an explicit `panic` of the program's own
payload (§15.1), or with `assert` when the claim is to be proven
(a logic panic, R-15-CAT-6). There is no catalogue `LogicError`.

A chain whose conditions all test the same discrete expression
against constants is not an `if` at all: write `case` (R-10-CASE-3).
*Guidance (not a rule):* chains over continuous thresholds read
better as data — a constant table of bounds and labels and a lookup —
than as code. *Planned (not yet specified):* a standard-library
`classify` over such a table. A per-function limit on the number of
arms is review-tool policy, not a language rule.

## 10.2 Case

<!-- R-10-CASE-1, robust, E_CASE_NONEXHAUSTIVE -->
Exhaustive coverage is enforced. `case` operates on discrete
values and union types. Every value of the subject is covered by a
`when` choice or by `when others`, where it is permitted. The values
of a discrete subject are those of its type: the declared range of an
integer type, the members of an enumeration, of `CodePoint` or of a
subset (its `except` holes are no members). An arithmetic subject is
an exact intermediate (R-02-INT_RANGE-3): its values are the interval
its operands' declared ranges give (`case n + 1 is` for `n: Small`
covers `1..11`). A subject whose values no declared range bounds
(`count(xs)`, an `Integral`) is covered only by `when others`; to list
its values, bind it to a named range type first. A `case` missing a
value is rejected with `E_CASE_NONEXHAUSTIVE`. An optional `@T` is
neither a discrete value nor a union (`NONE` is a literal, not a type,
R-08-NONE-4): a `case` on it is `E_TYPE`; it is guarded with `?`, the
only test for `NONE` (R-08-CHECK-5), and the narrowed value is the
subject.

```brava
case value is
    when 0
        ...
    when 1..10
        ...
    when others
        ...
end case

case shape is
    when Circle
        ...
    when Square
        ...
end case
```

<!-- R-10-CASE-4, normal -->
**Glyph choices.** In a `case` over a glyph enumeration or
`CodePoint`, a `when` choice may be a one-glyph literal or a run of
them, typed by the scrutinee (R-02-GLYPH-4). A `case` over
`CodePoint`, a `code` enumeration, may close with `when others`
(R-02-CODE-5); over any other glyph enumeration every member is listed
(R-02-ENUM-4).

```brava
case c is                        # c: CodePoint
    when "a".."z" | "A".."Z"
        letter()
    when "0".."9"
        digit()
    when Space | Tab
        blank()
    when others
        other()
end case
```

<!-- R-10-CASE-5, robust, E_CASE_CHOICE_NOT_MEMBER -->
**Every choice is a member.** A `when` choice that names a
member of the subject's type must name one: on a union, one of its
member types (R-05-DISPATCH-1; after narrowing, of the narrowed
union, R-05-COMPOSE-2); on an enumeration, one of its literals; in a
`try` or `with … when panic` handler, a member of the inferred union
of `e` (R-15-TRY-3), which never holds a logic-class or fatal-class
group (R-15-TRY-4). On a discrete subject a value choice is one of
the subject's values (R-10-CASE-1), and a range choice `a..b` has two
of them as bounds and is not empty (a range always ascends,
R-09-RANGE-5); it covers the members between its bounds. Any other choice is
rejected with `E_CASE_CHOICE_NOT_MEMBER`: the arm could never match,
so it states an intent the program cannot have. `when others`, where
it is permitted, is not a named choice.

```brava
type Shape is Circle | Square
case shape is
    when Circle
        ...
    when Text            # rejected (E_CASE_CHOICE_NOT_MEMBER): Text is not in Shape
        ...
end case

type Small is 0..10
case n is                # n: Small
    when 0..2
        ...
    when 20              # rejected (E_CASE_CHOICE_NOT_MEMBER): 20 is not in 0..10
        ...
end case                 # rejected (E_CASE_NONEXHAUSTIVE): 3..10 uncovered
```

<!-- R-10-CASE-6, robust, E_CASE_CHOICE_OVERLAP -->
**Choices are disjoint.** Each value of the subject is covered by one
choice: a value, a member or a range choice that covers a value an
earlier choice of the same `case` covers is rejected with
`E_CASE_CHOICE_OVERLAP`, and so is a `when others` that covers no
value because the choices already cover them all. The order of the
arms then never decides which arm runs. In a `try` or `with … when
panic` handler, `when others` stays permitted after a full listing:
it also catches the payloads of later versions of the protected code
(R-15-TRY-4).

```brava
case day is
    when Monday..Wednesday
        ...
    when Wednesday | Thursday | Friday   # rejected (E_CASE_CHOICE_OVERLAP): Wednesday
        ...
end case
```

<!-- R-10-CASE-7, robust, E_CASE_CHOICE_NOT_STATIC -->
**Choices are static.** A value choice and each bound of a range
choice is a compile-time value: a literal, a named number or
constant, a static expression over them (`LIMIT + 1`), an enumeration
literal, a glyph or `T'code(n)`. A choice computed at run time (a
variable, a parameter, a call) is rejected with
`E_CASE_CHOICE_NOT_STATIC`: coverage and overlap are decided at
compile time. A comparison with a run-time value is an `if`.

<!-- R-10-CASE-2, robust, E_TYPE -->
`case` is a statement only. It does not have an expression
form.

<!-- R-10-CASE-3, robust, E_USE_CASE -->
**Use `case` where it fits.** An `if` with one or more `elsif` arms
whose conditions all test the same expression of a discrete type
(integer range, enumeration, `Byte`) or of a union type against
compile-time constants or union members is rejected with
`E_USE_CASE`; write the `case`, which is checked for exhaustiveness
(R-10-CASE-1). Adding a literal to an enumeration then breaks every
non-exhaustive `case` at compile time, where an `elsif` chain would
silently reach its `else`.

```brava
if light == Red              # rejected (E_USE_CASE)
    stop()
elsif light == Amber
    slow()
else
    go()
end if

case light is                # accepted
    when Red
        stop()
    when Amber
        slow()
    when Green
        go()
end case
```

## 10.3 Loop

<!-- R-10-LOOP-1, normal -->
Brava provides `while` and `for` loop forms:

```brava
while TRUE
    ...
    exit when condition
end while

while condition
    ...
end while

for i in 0..99
    ...
end for

for c in name
    # iterates over any Iterable type
end for
```

<!-- R-10-LOOP-2, robust, E_FOR_NOT_ITERABLE -->
The `for` loop requires the right-hand side to be an Iterable
type. Each `for` loop calls `iterator()` to obtain a fresh
iterator.

<!-- R-10-LOOP-4, normal -->
A `for` loop desugars to a hidden `mutable` iterator binding
advanced by loan (§6.4.1) plus `while`; ordinary code never names
the binding. For an element type `T`:

```brava
for element in source
    body
end for

# means
mutable hidden: Iterator(T) = iterator(source)   # not nameable
while TRUE
    item: @T = next(mutable hidden)              # not nameable
    exit when not item?
    element: T = item                            # narrowed by the guard
    body
end while
```

A multi-value `for` (`for k, v in m`, §11.8.1) destructures each
element the same way; over a `Map` the element is a `KeyValue(K, V)`
(R-17-MAP-9), whose `key` binds `k` and whose `value` binds `v`. When the iterator is `Releasable` (R-11-YIELD-13),
the hidden binding is a `with mutable` binding, so the iterator is
released when the loop ends by any path.

<!-- R-10-LOOP-3, robust, E_TYPE -->
The loop variable is declared implicitly — its type is the
element type of the iterable. No type annotation is needed or
permitted.

Over a literal range (`0..99`), whose element type is
`Integral` (§2.2), the loop variable is an `Integral`
with the range's bounds known to range analysis; binding it to storage
requires a named range type.

```brava
for i in 0..99                 # i is Integral, bounds 0..99
for item in items              # item is T (from List(T))
for key, value in scores       # destructured from Map
for c in name                  # c is String (from String's Iterable)
```

<!-- R-10-LOOP-5, normal -->
Over `xs'range` for a `List` (or `String`) binding `xs`, the loop
variable is a `Position(xs)` (R-09-RANGE-8, §2.13): `xs[i]` in the body
needs no proof, and an assignment to `xs` other than an element update
`xs[i] = v` kills `i` for the rest of the loop (R-02-POS-6). The
positions are those of the value `xs` holds when the loop is entered, so
an assignment to `xs` before the loop, in an earlier loop included, kills
no position of it. Over the
integer range `1..count(xs)` it is an `Integral` like any range variable,
and `xs[i]` is an integer subscript to be proven (R-09-RANGE-5). A `step`
applies to `xs'range` as to any range (`for i in xs'range step -1`
visits the positions from last to first, §10.3.1).

```brava
for i in lines'range           # i is Position(lines)
for i in 1..count(lines)       # i is Integral; lines[i] must be proven
```

### 10.3.1 Step

<!-- R-10-STEP-1, normal -->
The `step` keyword sets the stride for iteration over a
discrete range:

```brava
for i in 0..99 step 2
    # 0, 2, 4, ..., 98
end for

for i in 0..999 step 100
    # 0, 100, 200, ..., 900
end for
```

<!-- R-10-STEP-2, normal -->
`step` appears after the range expression and before the body.
The step value must be a non-zero integer; `step 1` is the default.
Its sign alone sets the direction: a positive step starts at the
range's `'first` and counts up; a negative step starts at the range's
`'last` and counts down. The range itself is always ascending
(R-09-RANGE-5): there is no bounds-order rule, and an empty range
iterates zero times whatever the sign of the step.

```brava
for i in 0..99 step -2
    # 99, 97, 95, ..., 1
end for

for i in 1..0 step -1
    # zero iterations: 1..0 is empty
end for
```

<!-- R-10-STEP-3, robust, E_RANGE -->
A step of zero is a compile error if the value is a constant. A
computed step must be proven non-zero (`StepZero` is a logic panic,
R-00-VERIFY-4); an unproven one is rejected with `E_UNPROVEN`.

<!-- R-10-STEP-4, normal -->
`step` works with any discrete range, including enumerations:

```brava
for d in Monday..Friday step 2
    # Monday, Wednesday, Friday
end for

for d in Monday..Friday step -2
    # Friday, Wednesday, Monday
end for
```

Enumeration ranges use declaration order (R-02-ENUM-2); the
enumeration need not be `Comparable`.

<!-- R-10-STEP-5, robust, E_STEP_ON_COLLECTION -->
`step` is not valid with collection iteration — it applies
only to discrete ranges. To skip elements in a collection,
use `.skip()` or `.where()` from the Query package.

### 10.3.2 Exit when

<!-- R-10-EXIT-1, normal -->
`exit when` breaks out of the enclosing loop.

```brava
while TRUE
    line: String = Io.read_line()
    exit when is_empty(line)
    process(line)
end while
```

### 10.3.3 Next when

<!-- R-10-NEXT-1, normal -->
`next when` skips the rest of the current iteration and
proceeds to the next. `next` is a contextual keyword
(R-01-CONTEXTUAL-1): it is this statement only as the first word of a
statement followed by `when` or by the end of the statement, so a call
`next(mutable it)` (§6.4.1) is an ordinary expression.

```brava
for s in students
    next when not is_valid(s)
    next when not has_score(s)
    process(s)
    update(s)
    log(s)
end for
```

<!-- R-10-NEXT-2, normal -->
`exit when` and `next when` are valid in all loop forms:
`while`, `for`.

<!-- R-10-EXIT-2, robust, E_EXIT_OUTSIDE_LOOP -->
`exit` and `exit when` appear only inside the body of a loop of the
same function; outside every loop they are rejected with
`E_EXIT_OUTSIDE_LOOP`. A nested function's body starts outside any
loop: an `exit` there never leaves a loop of the enclosing function.

<!-- R-10-NEXT-3, robust, E_NEXT_OUTSIDE_LOOP -->
`next` and `next when` likewise appear only inside a loop body of the
same function, or are rejected with `E_NEXT_OUTSIDE_LOOP`.

### 10.3.4 Loop bounds and invariants

Every binding inside a loop is proven like any other (R-00-VERIFY-4).
Two mechanisms bound what a loop can accumulate.

<!-- R-10-INVARIANT-1, normal -->
**Recurrences bounded by trip count.** In a `for` loop, an additive
update `acc = acc + e` (or `acc = acc - e`, an increment of `-e`) whose
increment lies in `lo..hi` gives `acc` a range after the loop computed
from `init`, its range on entry, and the least and greatest number of
times the update runs, `m` and `n`:

- lower bound `init + m * lo` when `lo >= 0`, else `init + n * lo`;
- upper bound `init + n * hi` when `hi >= 0`, else `init + m * hi`.

Each bound uses the count that makes it extreme: an iteration that does
not run adds nothing. The compiler derives this automatically
(induction-variable analysis). The greatest count `n` is the loop's
maximum trip count:

- for `for i in a..b [step s]`, `trips(a, b, s) = max(0, (b - a) div |s| + 1)`
  (`div` rounds toward negative infinity; `|s| = 1` without `step`): the
  number of values `a, a + |s|, ...` not past `b`, at its largest over the
  ranges of `a` and `b`; `for i in 1..10 step 2` visits 5;
- for `for x in c`, when `c` is a parameter of the enclosing function
  that is not `mutable`, the bound of a `require count(c) <= N` clause
  of that function (R-11-REQUIRE-6); otherwise, when `c` is of a
  bounded type (`BoundedList(T, N)`, `BoundedSet(T, N)`,
  `BoundedMap(K, V, N)`, `BoundedString(N)`, R-17-BOUNDED-1), its
  capacity `N`; otherwise `MAX_LENGTH` (R-07-COLL-6). A `require`
  states `c`'s length on entry, and only a parameter the body cannot
  rebind keeps it until the loop. A bounded value never holds more than
  its capacity (every growth is proven to fit, R-17-BOUNDED-3), so its
  capacity bounds the count wherever `c` comes from: a local, a field,
  a result, a `mutable` parameter; a parameter of a bounded type that
  is not `mutable` has `count(c) <= N` among its requirements
  (R-17-BOUNDED-2).

Only a collection (a `String` is a `List`) is counted. A `for` over a generator
call or over a value of an `Iterable` type has no maximum trip count:
`MAX_LENGTH` bounds what a collection holds (R-07-COLL-6),
not how many values a generator yields, and a generator may yield
without end. An accumulator in such a loop is bounded by an
`invariant` (R-10-INVARIANT-2) or not at all.

The least count `m` is the loop's minimum trip count when the update
runs on every iteration: the body has no `exit` or `exit when` of this
loop, and the update is not inside an `if` or `case` arm and not
preceded by a `next` or `next when`. That minimum is, for
`for i in a..b [step s]`, the same `trips(a, b, s)` at its smallest over
the ranges of `a` and `b` (`0` when the range may be empty), so `m <= n`
always (`for i in 1..10 step 2` adding `1` gives `5..5`), and for `for x in c` the bound
of a `require count(c) >= M` clause under the same condition on `c`,
or failing that `0`. Otherwise
`m` is `0`. So `for i in 1..10` adding `1` gives exactly `10..10`; the
same loop with an `exit when` in its body, or a loop over a `c` bounded
only by `require count(c) <= 10`, gives `0..10`.

So a sum of `Percent` values over any `List(Percent)` proves into a
range of `0..100 * MAX_LENGTH` without a `require`, and one of values
above `2 ** 31` does not prove into a 63-bit range without one.
Standard reductions carry the same computed range (R-17-QUERY-32).

**The accumulator against the length.** Besides that range, the prover
relates a counted `for x in c` or `for i in lo..count(c)` accumulator to the
length of `c`, so that
an `ensure` or a later proof can state `result <= k * count(c)`. When
every update of `acc` adds at most `k` (an increment whose range lies in
`..k`; a conditional update adds `k` or nothing), `acc` is at most its
value on entry plus `k` times the iterations completed, and the
iterations completed are at most `count(c)`. The prover states these two
linear facts for the loop's counter and for each such accumulator, at
the head of every iteration. Each is derived from the facts known before
the loop, and each is kept only where every iteration (including one left
by `next`) re-establishes it; an iteration that does not re-establish a
fact drops them all and the loop is analysed without them. Where the loop
ends by running out of elements the facts give `acc <= init + k * count(c)`,
with `count(c)` read from what is known of `c` at that point: a
`require` on a parameter, the length of a literal or a copy. The length of a
list or string parameter is known to be non-negative on entry. After a
loop left by `exit` the facts are those every ending path has
(R-10-INVARIANT-2). An accumulator whose increment has no upper bound
carries no such fact, and a body that changes the length of `c` ends the
facts about `count(c)`.

<!-- R-10-INVARIANT-2, normal -->
**Loop invariants on the header.** A `while` loop, a conditional
reset, a multiplicative update, or any accumulation the trip-count
rule does not cover is bounded by one or more `invariant <expr>`
clauses on the loop header, after the condition (`while`) or after
the range and `step` (`for`), before the body. `invariant` is a
contextual keyword (R-01-CONTEXTUAL-1). The expression is a pure
`Boolean` over the variables in scope. It must hold on entry to the
loop and be preserved by every iteration, including iterations left by
`next when`; the prover may then assume it at the top of the body, and after the loop
on the path that ends by the condition (with the negated condition, for
`while`) or by the range running out. An `exit` or `exit when` leaves with the
facts true at that statement: the guard is not assumed false and the invariant
is assumed only if it holds there (it need only hold at the next loop head).
The facts after the loop are the join of every ending path. This is
SPARK's `Loop_Invariant` on the header.
Each clause starts on the header line or on a line of its own directly
after it. The names in scope are those of the header: a `for` loop's
variable is bound by each iteration (its range is the trip-count rule's,
R-10-INVARIANT-1), so a `for` invariant is over the enclosing variables.

```brava
type Burst    is 0..1_000
type Reported is 0..999
function burst_level() return Reported
    require none
    ensure  none
is
    burst: Burst = 0
    while more_input() invariant burst <= 999
        if burst >= 900
            burst = 0
        end if
        burst = burst + next_increment()      # next_increment returns 0..100
    end while
    return Reported(burst)                # proven 0..999 from the invariant
end burst_level
```

<!-- R-10-INVARIANT-3, robust, E_UNPROVEN -->
An `invariant` clause that cannot be proven on entry or preserved by
an iteration is rejected with `E_UNPROVEN`, as is a loop binding
neither the trip-count rule nor an invariant bounds. The remedies are
an invariant, a `require` on the enclosing function, or a total
narrowing `T'try(x)` (R-02-ATTR-12).

## 10.4 No goto

<!-- R-10-GOTO-1, robust, E_GOTO_FORBIDDEN -->
Brava has no goto statement. Any attempt to introduce one is
rejected.
