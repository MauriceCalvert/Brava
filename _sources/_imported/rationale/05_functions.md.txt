# 05. Functions

Brava's function design optimises for readability at maintenance time
and verifiability at compile time. Every function has a name, every
call site is traceable, every local has an explicit type, every name
within a function refers to exactly one declaration, and every
function passed as an argument is named at its definition site. Brava
provides named nested functions with loan semantics, yield-based
iteration, mandatory destructuring of multiple return values, and an
`is … end name` frame around every declaration.


## 1. Named functions everywhere

**The problem.** Most modern languages provide anonymous function syntax
(lambdas, closures, blocks) for inline callbacks, event handlers, and
higher-order arguments. Lambdas are concise but create invisible control
flow: the body executes somewhere else, at a time the reader cannot
predict, capturing variables the reader must mentally trace.

**Alternatives considered.**

- **Full closures** (JavaScript, Python, Swift). Implicit captures may
  include mutable state. The compiler cannot easily verify purity
  because any closed-over mutable variable may be mutated from outside
  the closure. Escaped closures create lifetime hazards.
- **Capture-list closures** (C++, Rust). Explicit capture syntax reduces
  surprise but adds complexity. Rust's three closure traits (`Fn`,
  `FnMut`, `FnOnce`) and lifetime annotations are powerful but impose a
  learning curve that conflicts with Brava's readability goal.
- **Restricted lambdas** (expression-only, no capture). Too limited to
  be useful beyond trivial cases.

**The chosen solution.** Every function is named at its definition
site. Configured behaviour passes through nested functions with loan
semantics (§2 below); query chains use field names and expressions
directly (§9.6, Chapter 06).

**Why.** Named functions keep the call graph visible: the reader sees
where the body executes by following the name. Named functions also
keep purity analysis sound — a nested function captures its enclosing
scope under loan semantics, so the compiler verifies that no captured
mutable variable escapes the enclosing stack frame. Chapter 15 §1.1
records the full-closure designs that were considered.

The practical cost: an inline callback that other languages write as
a lambda becomes a named nested function definition plus a call. Query
chains (Chapter 06) recover most of the ergonomics for the collection
cases that otherwise reach for lambdas — `order_by(score * weight)` is
an element-bound expression, no function at all.


## 2. Nested functions with loan semantics

**The problem.** Without lambdas, there is no way to pass a "configured"
function — one that uses runtime values from the enclosing scope — to a
generic algorithm. Consider a generic A* pathfinder used by a robot
lawnmower:

```brava
function astar(grid: Grid,
               start: Cell,
               goal: Cell,
               cost: function(Cell, Cell) return Cost,
               heuristic: function(Cell) return Cost) return Path
    require none
    ensure  none
```

The cost function needs the terrain map, the mower's cutting width, and
the current task — context that `astar` knows nothing about. A top-level
function cannot access those. A class carrying all three as fields works
but is heavy for a two-line function.

**The chosen solution.** Nested functions see the enclosing scope
(parameters and locals) without explicit capture syntax. They may be
passed as arguments to other functions but may not be returned, stored,
or placed in a collection. Loan semantics: the callee borrows the
function for the duration of the call; then it is gone (§11.6).

```brava
function plan_mowing_path(grid: Grid,
                          start: Cell,
                          goal: Cell,
                          terrain: TerrainMap,
                          mower_width: Coordinate) return Path
    require none
    ensure  none
is

    # Captures terrain, mower_width, grid from enclosing scope.
    function cost(origin: Cell, to: Cell) return Cost
        require none
        ensure  none
    is
        slope: Coordinate = slope_at(terrain, to.position)
        narrow: Boolean = too_narrow(to, mower_width, grid)
        if slope > MAX_SLOPE or narrow
            return MAX_COST
        end if
        return Cost(slope * SLOPE_FACTOR)
    end cost

    # Captures goal.
    function heuristic(origin: Cell) return Cost
        require none
        ensure  none
    is
        return Cost(distance(origin.position, goal.position))
    end heuristic

    return astar(grid, start, goal, cost, heuristic)
end plan_mowing_path
```

The signatures match: `astar` expects
`function(Cell, Cell) return Cost` for the cost parameter, and `cost` is
exactly that. That `cost` internally uses `terrain` and `mower_width` is
invisible to `astar` — those values come from `plan_mowing_path`'s stack
frame, alive for the whole astar call.

**The rule.** A nested function identifier may appear only as an
argument in a call expression. Any other use is a compile error:

```brava
stored: CostFunction = cost                # compile error: cannot store
return cost                            # compile error: cannot return
cbs: List(CostFunction) = List(cost)  # compile error: cannot collect
```

Capture is read-only: assigning to a captured variable is a compile
error, so passing `cost` to `astar` cannot silently change
`plan_mowing_path`'s locals. A captured variable has the value it holds
when the nested function is called or passed — `x = 1; f(); x = 2;
f()` sees 1 then 2 — which is the Algol and Pascal nested-procedure
model. A nested function may not capture a `mutable` binding (the
no-alias rule of §0.3.1), and capturing a `with` binding is a read-only
borrow (§15.4.1).

**Why.** Loan semantics give configured-behaviour power with a
stack-frame guarantee: the captured variables live for the function's
entire callable lifetime, and the lifetime ends when the enclosing
frame returns. Because nested functions only travel downward, the value
at the moment of passing and the live value always agree, so
value-at-use matches intuition. The compiler enforces the rule with a
simple check — the same "one borrower, no escape" principle as mutable
parameter loans (§0.3.1) applied to functions. No annotations on
signatures; the rule is structural.

Nested functions also vanish from the core calculus. Under these rules
each nested function is rewritten mechanically as a top-level function
taking its captured variables as extra parameters — lambda lifting
(Johnsson 1985). The rewrite preserves meaning because the enclosing
frame is suspended for the whole call, so the core needs no closures;
the rewrite is a translation step to test, not a theory to prove.

Letting nested functions escape, capturing by copy, was considered and
rejected: a stored function would carry hidden data — it would keep
captured values alive invisibly, and its equality and formatting would
be opaque. Brava prefers that the data a function carries be visible,
as an explicit group passed alongside a top-level function. The one
exception the spec once made, nested functions stored in Sill
`Ui.Node(S)` values (former §11.6.1), was deleted rather than repaired:
its example used an anonymous `function(...)`, it listed value types
that no longer exist, and its reason for banning reference and
collection captures — that they might outlive the frame — cannot occur,
since captured values are immutable and reference-counted.

Top-level and package-level functions capture nothing and have no
restrictions. They can be passed, returned, and stored freely (§11.7).
A function type states the effects its values may have — `impure` and
a `panics` clause after the return type, defaulting to pure and `panics
none` (§11.7.1) — so a value stored in a field and called
later has exactly the purity and panic set its type promises, checked
where it was created.


## 3. Yield instead of manual iterators

**The problem.** Producing a sequence of values lazily — without
materialising an entire collection — traditionally requires an iterator
interface with `next()` and `has_next()` methods. Writing iterators by
hand is tedious and error-prone: the programmer encodes control flow as
a state machine, tracking where execution left off across calls.

**Alternatives considered.**

- **Iterator interface** (Java, C++). The programmer implements a class
  with explicit state. Boilerplate-heavy and inverts the natural flow.
- **Lazy lists** (Haskell). Elegant but requires garbage collection and
  a fundamentally different evaluation model.
- **Ranges / views** (C++20). Composable but complex type system and
  difficult to write correctly.

**The chosen solution.** A function using `yield` produces an
`Iterable`. `yield` suspends the function, delivers one element, and
resumes from the same point on the next iteration. The function ends by
reaching `end` (§11.8).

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

for n in fibonacci()
    exit when n > 1_000_000
    Io.print_line(f"{n}")
end for
```

**Why.** Yield lets the programmer write the natural top-down algorithm.
A tree traversal reads as a recursive function, not as a state machine.
The compiler transforms the yield body into an iterator automatically —
a well-understood transformation (C#, Python, Kotlin all provide it). A
yield function is pure if its body is pure, preserving Brava's purity
tracking. Query chain operations are defined in terms of yield
internally, so the entire query system composes from a single primitive.

Yield functions produce `Iterable(T)` values. Each iteration over the
result re-runs the yield from the start; a pure yield function is
idempotent under re-iteration, so the same elements are observed each
time. The cost of recomputation is the caller's. To amortise repeated
traversal, materialise by annotating the binding with a concrete
`List` — the target type directs the collect (§9.6).

Laziness is the meaning, not an implementation choice. Eager lowering
changes outcomes, not only cost: it loops forever on an infinite
generator, panics on an element the consumer never requests, and
performs all of an impure generator's effects before the consumer's
loop body runs. An implementation that lowers eagerly is therefore
non-conforming (§11.8.5).

A generator that can be suspended while holding a resource — a `yield`
inside a `with` — has `Releasable` iterators. Copying an iterator copies
its position (§6.4.1); for `read_lines`, suspended inside a `with`
holding a file, a copy would duplicate the handle (double release) and
share the file position. Making such iterators `Releasable` lets the
ownership rules of §15.4.1 forbid the copy, while a `for` loop, which
owns the iterator, works unchanged.

The same decision made a discarded pure result a compile error. Two
rules disagreed: discarding a pure call's result was a warning, while
discarding a collection operation's result was an error. A pure call
written as a statement has no observable effect, so it is always a
mistake; `_ = validate(input)` is the deliberate form.


## 4. yield from for O(1) delegation

**The problem.** Recursive yield functions that delegate to inner
iterables hit a quadratic wall. Without delegation syntax, each element
is manually forwarded through every recursion level:

```brava
for child in traverse(n.left)
    yield child
end for
```

This is O(N × depth). For a degenerate tree, O(N²) — each of N
elements passes through up to N recursion levels.

**The chosen solution.** `yield from` delegates to an inner iterable,
delivering all its elements as if yielded individually. The compiler
flattens the iterator state machines so each element is delivered in
O(1) amortised time regardless of nesting depth.

```brava
function traverse(node: @TreeNode) yield NodeValue
    require none
    ensure  none
is
    if node?
        # node is narrowed to TreeNode here — direct field access
        yield from traverse(node.left)
        yield node.value
        yield from traverse(node.right)
    end if
end traverse
```

**Why.** The transformation is well-understood (Python PEP 380 is the
canonical reference) and eliminates both the boilerplate and the
performance cliff. Without `yield from`, programmers who cared about
performance would write manual state machines, defeating the purpose of
having yield.


## 5. Multiple return values instead of tuples

**The problem.** Functions sometimes need to return more than one value.
Tuples, out parameters, and result objects each trade off naming, access
patterns, and type safety.

**Alternatives considered.**

- **Tuples with positional access** (Python, Rust). Opaque at use.
  `result.0` and `result.1` convey no meaning. Swapping two same-type
  fields is a silent bug.
- **Out parameters** (C#, Ada). Explicit but split the return — the
  caller declares variables before the call, and the function mutates
  them.
- **Always require a named group.** Sound but heavy: a `DivideResult`
  group for a utility function is overkill.

**The chosen solution.** A function may declare multiple return types
as a comma-separated list — parentheses are never used around multiple
return values, in the signature, the `return` statement, or the
destructuring site. The caller must destructure into named variables.
There is no anonymous tuple type — the multiple return values cannot be
stored as a single object, passed as a single argument, or accessed by
position (§11.2.2).

```brava
type Amount is 0..1_000_000

function divide_exact(a: Amount, b: Amount) return Amount, Amount
    require none
    ensure  none
is
    return Math.quotient(a, b), Math.remainder(a, b)
end divide_exact

quotient, remainder = divide_exact(17, 5)
```

**Why.** Lightweight syntax of tuples without the positional-access
problem. Mandatory destructuring forces the caller to name every returned
value at the point of use. No `.0` or `.1` — all access is by name,
consistent with Brava's principle that meaning comes from names, not
positions.

Functions can still return a group directly (§11.2.1):

```brava
function midpoint(a: Vector, b: Vector) return Vector
    require none
    ensure  none
is
    return Vector(dx = (a.dx + b.dx) / 2.0,
                  dy = (a.dy + b.dy) / 2.0)
end midpoint
```

The decision boundary is semantic identity. A `Vector` is a real concept
that gets stored, passed, and compared — it deserves a name. A quotient
and remainder are two unrelated values that happen to emerge from the
same computation — they get destructured and never travel together. If
you want to store or pass the multiple return values as a single object,
define a group.


## 6. Declarations at point of use

**The problem.** The Wirth/Ada tradition requires all declarations
before any statements in a function body. A declaration at line 3 and a
first use at line 27 forces the reader's eye to travel. In functions
with ten or more locals the declaration section becomes a forgotten
prologue, and meaning is reconstructed by cross-referencing.

**The chosen solution.** Declarations are valid anywhere a statement
is valid; they typically appear at the point of first use. Every
function frames its body with `is` on the header line and `end name`
at the end.

```brava
function process_order(order: Order) return Result(Receipt, Error)
    require none
    ensure  none
is
    if not is_valid(order)
        return Err(InvalidOrder)
    end if

    items: List(LineItem) = extract_items(order)
    total: Currency = sum_items(items)

    customer_tier: Tier = lookup_tier(order.customer)
    discount_applied: Boolean = FALSE
    if customer_tier == Premium
        discount_applied = TRUE
        total = apply_discount(total, PREMIUM_RATE)
    end if

    tax: Currency = compute_vat(total, order.region)
    final_price: Currency = total + tax
    return Ok(Receipt(items = items, total = final_price, tax = tax))
end process_order
```

Every function now has the same frame: `function name(params) return T is`
opens, `end name` closes, everything in between is the body.

**Why.** Declaration at point of use puts the type annotation where the
value is introduced, adjacent to the expression that produces it. It
removes the need to scroll back for "what type was x again?" and lets
the reader follow the function top-to-bottom as a narrative. Mutation
becomes visible where it happens: declared-and-initialised is one
pattern, declared-then-updated is the two-line idiom that flags "this
value changes".

This is a structural inversion of Pascal, Modula, Oberon, and Ada.
Brava reverses it because Brava's priority is readability at
maintenance time, not single-pass compilability (which modern
compilers no longer need). Declarations and statements interleave
freely within the body; the function header line and the `end name`
closer frame the body without an internal section marker. Chapter 15
§3.1 records the `begin` keyword that was considered.


## 7. Unique names within a function

**The problem.** When an inner scope declares a variable with the same
name as an outer variable, the inner declaration shadows the outer. The
outer becomes invisible inside the inner scope. A well-known bug
source: the programmer intends to use the outer variable but accidentally
creates a new one, or intends to create a new one but does not realise
the outer is now hidden.

**Alternatives considered.** Allow shadowing freely (Rust, Haskell);
convenient for rebinding but requires the reader to track which `x` is
alive at each point. Allow with a warning; routinely ignored. Forbid
entirely.

**The chosen solution.** Every name within a function refers to
exactly one declaration. A local declaration that reuses a name
visible in an enclosing scope — function parameters, outer block
locals, or the package's declaration section — is a compile error
(§11.3.1):

```brava
function reset(start: Score) return Score
    require none
    ensure  none
is
    start: Score = 0                # compile error: start is a parameter
    return start
end reset

function scan() return Score
    require none
    ensure  none
is
    seen: Score = 0
    for item in items
        seen: Score = 1            # compile error: seen is in scope
    end for
    return seen
end scan
```

**Why.** The cost is trivial: pick a different name. The benefit is
structural. Every occurrence of a name within a function body refers to
exactly one declaration. There is no "which `x`?" question. Code review,
debugging, and refactoring all become simpler because the name-to-
declaration mapping is globally unique within each function.

Combined with block-scoped locals (declarations are valid inside `if`,
`while`, `for`, `with`, `try`, `case` bodies, scoped to that body) and
the casing convention (Chapter 08), every name in a function is
self-locating and self-describing.


## 8. Group construction: named members only

**The problem.** Named-argument construction reads well for most types
but is friction for small, fixed-order value groups: `Vector(dx = 3, dy = 4)`,
`Coord(lat = 51.5, lng = -0.1)`, `Card(suit = Coeur, rank = As)`. A reader
who has just seen the group declared knows the field order.

**The chosen solution.** Group construction is
named-only (§4.1, R-04-NAMED-1). Members with defaults (including `@T`
members declared `= NONE`, §4.1.1) may be omitted. The positional form,
and the argument for it below, are recorded in [chapter 15](15_what_was_rejected.md)
§9.26.

```brava
group Vector is Equatable, Formattable
    dx: Coordinate
    dy: Coordinate
end Vector

arrow: Vector = Vector(dx = 3.0, dy = 4.0)          # named: the only form

group Payment is Equatable, Formattable
    amount: Currency
    currency: CurrencyCode
    recipient: Account
end Payment

payment: Payment = Payment(amount = 100, currency = CHF, recipient = alice)
```

**Why named only.** Named construction has three strong justifications:
refactor safety (reordering members never reshuffles call-site
semantics), self-documenting call sites, and defaults that cannot
interact with overloading (no default parameters, §11.4). With copy with
changes spelled `from` (§9), no positional element remains in group
construction at all.

**Rejected alternative: a `terse` modifier.** An earlier design gated
positional construction behind an opt-in `terse` marker on the group
(capped at four fields), making named construction the only default.
It was rejected: the marker added a keyword and a per-type decision
that the call site can make for itself, it split groups into two
construction dialects, and it broke the uniformity between constructor
calls and function calls. The word `terse` does not exist in the
language.


## 9. Copy with changes: `from`

**The problem.** Immutable-by-default means that modifying one field of
a group requires constructing a new value. Spelling this out with every
unchanged field named is noise:

```brava
# Noise: every unchanged field repeated at every update site.
return Hand(cards = remove(h.cards, c),
            team = h.team,
            bid = h.bid,
            marriage = h.marriage)
```

**The chosen solution**. `Group(from template, member = value, ...)`
(§4.1.2): the instance after `from` is the template, the named members
override, unlisted members are copied. At least one member is named. A
data-carrying variant takes the same form, and a class is copied through
a template constructor called with the same spelling (§7.4.2).

```brava
# Chibre: played card leaves the hand
function play(h: Hand, c: Card) return Hand
    require none
    ensure  none
is
    return Hand(from h, cards = remove(h.cards, c))
end play

# Chibre: score updated after a trick
function award(t: Team, points: TrickPoints) return Team
    require none
    ensure  none
is
    return Team(from t, score = t.score + points)
end award
```

This reads as "a `Hand` from `h`, with `cards` overridden". The
annotation on the left-hand side can be elided by §4.7's existing rule
when the result is bound directly.

**Why this shape.** One keyword now means one thing everywhere: start
from this instance and copy what is not stated. The earlier positional
form, `Hand(h, cards = …)`, let a positional first argument silently mean
"template", and once classes copied through `from`, it made two spellings
for one idea ([chapter 15](15_what_was_rejected.md) §9.26). `from` was already
reserved. Making a group a class with public fields, Ada's single-record
model, was rejected: classes would have gained public fields, field
defaults, contracts generated from fields and an implicit constructor,
blurring the plain-data versus abstract-type split of §7.6.

Classes copy only through a template constructor (§7.4.2, §9a above),
so their preconditions always run.


## 9a. Class construction: constructors

**The problem.** A class was built by an ordinary public function that
happened to call the class's internal field-list form
`Account(holder = h, balance = initial)`. Nothing in the declaration or
the call marked it as construction, class functions in one package could
collide with no qualified form to separate them, and the internal form
skipped every precondition.

**The chosen solution**. A class
is built only by `constructor Name(...) require ... is ... end Name`,
called by the class name (spec §7.4). The body assigns every field
exactly once, as top-level statements, and has no `return`: the instance
comes into existence at `end Name`, in one step. A template constructor,
`constructor Name(from old: Name, ...)`, copies the template and assigns
only what changes; it is called `Name(from t, ...)`, the same spelling as
a group copy.

**Why this shape.** The call says what it creates, and the class shows
what happens. Restricting field assignment to top-level statements makes
"exactly once" a count over straight-line text and fixes the release
order if the body panics. A constructor's postcondition would only
restate the assignments just made, so it takes `require` only. Barring
template constructors in classes with `Releasable` fields removes the
only way a copy could give a resource two owners.

**Rejected alternatives.** Factory functions by convention (construction
invisible at both ends); a public and an internal constructor sharing the
type name (`Thermometer(...)` inside a constructor would be ambiguous or
recursive); a reserved `new(...)` for internal construction (two ways to
build, one skipping the preconditions); fields assigned anywhere in the
body (flow analysis through branches and loops, and a half-built instance
to track on panic); returning a parenthesised aggregate (punctuation where
Brava uses words); a closing `fields` section (a new reserved word, and no
interleaving of resource acquisition with field assignment).


## 9b. Class functions live in the package

**The problem**. Class
functions were called unqualified, but nothing said which scope they
belonged to, so two classes in one package each declaring
`reading(x: Celsius)` was undefined.

**The chosen solution.** Public class functions are declared in the
enclosing package's scope and join its ordinary overload set; private
ones are scoped to the class body (spec §7.1 R-07-STRUCT-8/-9). Most
class functions take their class as a parameter, so overloading by
parameter types already separates them, and constructors removed the
main source of identical signatures. This is Ada's model: operations
belong to the package and are overloaded by type.

**Rejected: class scope with `Class.function`.** Unqualified calls would
then need lookup into the class from the argument types (C++'s
argument-dependent lookup); `Name.name` would gain yet another meaning
beside `Package.name`, `Union.Variant` and contract-qualified calls; and
every function would have two spellings. Private functions stay in the
class because they are invisible outside it, and a collision with a name
the user cannot see would be baffling.


## 9c. No default parameters

**The problem**. Defaults
and overloading both give a function several call shapes, and they
interfered: the overload rules needed a clause on defaults creating
overlap.

**The chosen solution.** Parameters have no defaults (spec §11.4). A
single trailing default costs one wrapper overload, and the default
becomes visible code rather than a value hidden in a signature. Several
optional settings — which overloads could not cover, since every subset
would need one — are a group of options: a value that can be stored,
passed along and copied with `from`, and that grows a field without
breaking a caller. Group member defaults stay, because group
construction always names its members.


## 10. Single definition per function

**The problem.** Ada's package-spec / package-body split requires every
public function to appear twice: as a signature in the spec and as a
definition in the body. This serves separate compilation from the spec
file alone. It also doubles the edit cost of every signature change.

**The chosen solution.** A function is declared once, with
its body, in the zone that controls its visibility (§12 — Packages).

```brava
package Math is
public
    function sqrt(x: Coordinate) return Coordinate
        require none
        ensure  none
    is
        ...
    end sqrt
    function abs(x: Coordinate) return Coordinate
        require none
        ensure  none
    is
        ...
    end abs
private
    function newton_step(x: Coordinate,
                         y: Coordinate) return Coordinate
        require none
        ensure  none
    is
        ...
    end newton_step
end Math
```

The compiler generates `.bravai` interface files automatically — one
per package (§12.11). Separate compilation works without the manual
split.

**Why.** The split served a specific problem (compilers that saw one
file at a time) that no longer exists. Keeping it would impose an edit-
doubling tax for a benefit Brava's order-free whole-package name
resolution (§12.7) and generated interface files already provide.


## 11. The function keyword is kept

Removing the `function` keyword was considered. Every other abstraction
in Brava is introduced by a keyword that names its kind — `type`,
`group`, `class`, `contract`, `package`, `gateway`. Removing `function`
alone would make callables the only declaration without an introducer,
breaking a clean rule:

> Every abstraction Brava declares is introduced by a keyword that names
> its kind.

The rejected separators (`then`, `=>`, `loop`, `do`, `begin`) are a
different category. Those were transition markers made redundant
by indentation. An introducer keyword is not a separator; it answers the
reader's first question ("what kind of thing is this?") at column 1,
and keeping it costs nothing.

`function` also appears in type-expression position for function-valued
parameter types: `function(Cell, Cell) return Cost`. Two roles, one
keyword, both active.


## Summary

| Decision | Mechanism | Spec |
|---|---|---|
| Named functions everywhere | Query chains + nested functions | §11.12, Chapter 06 |
| Configured behaviour | Nested functions, loan semantics | §11.6 |
| Lazy sequences | `yield`, `yield from` | §11.8 |
| Multiple results | Destructured return; named components | §11.2.2 |
| Local scope | Declarations at point of use | §11.3 |
| Unique names per function | Distinct-names rule | §11.3.1 |
| Group construction | Named arguments only (positional removed 2026-11-14) | §4.1 |
| Field revision | Copy with changes `Name(from base, field = value)` | §4.1.2, §7.4.2 |
| Ada-style splits | Single definition per function | §12.1 |
