# 06. Collections and iteration

Brava provides four collection classes — `List`, `Set`, `Map`, and
`PriorityQueue` — in the `Collections` package (`use Collections`;
they are not part of the implicit prelude). All of them are
parameterised classes in the standard library, not language primitives,
but the compiler knows about them intimately: it generates their hash
functions and applies dead-value liveness analysis to turn persistent
operations into in-place mutation when the old value is dead.
Iteration goes through one contract,
`Iterable(T)`. Calling `.iterator()` on any `Iterable(T)` source —
concrete collection, yield-function result, query pipeline — returns
a fresh iterator on every call; the cost of recomputing a lazy
source is local and explicit.


## 1. The core four

**The problem.** Every language needs collections. The question is how
many to provide and at what level of abstraction. Too few (just arrays)
and programmers reimplement hash tables everywhere. Too many (Java's
dozens of List/Map/Set variants) and the standard library becomes a
taxonomy exercise.

**The chosen solution.** Four compiler-aware types, each with a clear
identity:

- `List(T)` — ordered, 1-based indexed sequence (§17.1.1)
- `Set(T)` — unique values, ascending (§17.1.2)
- `Map(K, V)` — key-value mapping, ascending by key (§17.1.3)
- `PriorityQueue(T: Comparable)` — min-priority queue,
  mutable-only operations (§17.1.4)

There are no separate `SortedSet` / `SortedMap` classes: every `Set`
and `Map` is ordered. Elements and keys are `Equatable` and
`Comparable`, the compiler picks an ordered backing store by key type,
and iteration, range slicing and `keys(m)` (an ascending `List`) follow
that order (§7.8, §17.1.2, §17.1.3). Graphs and other cyclic structures are
not a collection class at all — they are the ID pattern over `Map`
(Chapter 04 §8).

**Why.** List / Set / Map cover the vast majority of application
collection use: ordered data, membership, key-value lookup.
PriorityQueue earns its place by carrying an ordering invariant no
List operation expresses. The ID pattern covers the cyclic tier without
adding a class.

By keeping the compiler-aware set small, the compiler stays simpler and
the semantics stay tight. The compiler's special knowledge (hash
generation, ordered-backing-store selection, dead-value optimisation)
applies to the four types above and nowhere else.


## 2. Fresh-iteration: the Iterable contract

**The problem.** `Iterable` in many languages tries to mean two
different things: "a concrete collection you can walk" and "a lazy
pipeline you can pull from once". The two behave differently. A
concrete list iterates over stored data, any number of times, with
fresh cursors each time. A generator function is exhausted after one
consumption. Languages that conflate them produce subtle bugs: code
that works on a list silently produces empty results on a generator.
Languages that *split* them (Iterable-vs-Multipass-style hierarchies)
move the bug to the type system: every signature has to choose,
every caller has to navigate, and the type discipline complicates
straightforward code.

**The chosen solution.** One contract. `Iterable(T).iterator()`
returns a fresh `Iterator(T)` on every call, positioned at the start.
For concrete collections (`List`, `Set`, `Map`), the fresh
cursor walks the stored data. For lazy sources (yield-function
results, query pipelines, Iterable-index slices), the fresh iterator
re-runs the underlying computation from the start. Pure yield-
functions and pipelines are structurally idempotent: they depend on
the source's value at the call, not on prior traversals, so each
re-iteration observes the same sequence.

```brava
# List: fresh cursor, re-walks the stored data.
items: List(Order) = ...
for o in items                      # first cursor
    log(o)
end for
for o in items                      # fresh cursor over the same list
    archive(o)
end for

# Yield function: fresh iterator re-runs the yield from scratch.
function stream_errors() yield ErrorRecord
    require none
    ensure  none
is
    ...
end stream_errors

errors: Iterable(ErrorRecord) = stream_errors()
for e in errors                     # runs the yield
    handle(e)
end for
for e in errors                     # runs the yield again, same elements
    notify(e)
end for

# Nested iteration is unrestricted; each inner loop starts fresh.
for outer in errors
    for inner in errors             # re-runs the yield from scratch
        cross_check(outer, inner)
    end for
end for
```

**Why.** Purity makes re-iteration *semantically* free — the elements
are determined by the source's value, not by mutable state in the
iterator chain. The cost is recomputation, which is local and
explicit: one call to the yield, one walk of the pipeline. When that
cost matters, the caller materialises by annotating the binding with a
concrete `List(T)` — the target type directs the collect (§9.6) — and
iterates the resulting `List`. The escape hatch is the same one a
single-pass discipline would have required anyway — and now it's the
*optimisation*, not a workaround for a panic.

The iterator itself is an ordinary value, advanced by a `mutable`
loan: `next(mutable cursor: Iterator(T)) return @T` returns the element and,
under copy-in/copy-out, leaves the caller holding the advanced iterator
(§6.4.1). The earlier contract, `next(i: Iterator) return T?` on an
immutable parameter, called the iterator "a stateful cursor" — but
under §0.3 two calls of `next(i)` on the same `i` must return the same
result, or a function's result would depend on how often it had been
called. Expressing the advance as a loan reuses the `mutable` model and
adds nothing to the proof; copying an iterator copies its position, and
a `for` loop hides the `mutable` binding from ordinary code.

Materialisation is target-type-directed: annotate `Iterable(T)` for
the lazy form, annotate the concrete collection type for the
materialised form. Writing an explicit terminal `.to_list()` where the
target type already directs the collect is rejected
(`E_REDUNDANT_MATERIALISER`, §9.4.1) — there is exactly one spelling
of each.

**Rejected alternatives.**

- **Two-tier contract hierarchy** (`Iterable` + `Multipass`). Splits
  the type system to carry a property — re-iterability — that the
  fresh-iteration rule makes universal.
- **Silent empty on second iteration.** A single-pass discipline
  with no detection produces a benign-looking code shape that yields
  empty results. Under fresh-iteration the case does not arise.


## 3. One persistent form; in-place by liveness

**The problem.** Collections need both functional style (return a new
value, old unchanged) and imperative style (modify in place for
performance). Most languages pick one and bolt on the other awkwardly —
Haskell has only persistent, Java has only mutable, Clojure has
persistent by default with transients as an escape.

**The chosen solution.** Every mutating operation has a single
value-returning form: it takes an immutable collection and returns a
new one, used by rebinding (§17.1, R-17-COLL-2). `items[index] = item` is
sugar for `items = set(items, index, item)`:

```brava
# Persistent form, used by rebinding.
names = append(names, "dave")
names = remove(names, 1)
```

The compiler emits in-place mutation wherever the dead-value liveness
pass proves the source value dead and unaliased after the call
(Chapter 03, §0.3.1), and a persistent copy otherwise. The common
rebinding pattern above is therefore zero-cost; only when a genuine
share exists does a copy actually happen — and in that case, the copy
is correct and necessary.

A handful of operations have no meaningful persistent form and take a
`mutable` parameter instead: `clear` (§17.1), the bulk-assignment
`"[]="`, `List.sort`, and `PriorityQueue`'s `enqueue`/`dequeue`
(§17.1.4). These mutate in place and return nothing; the `mutable`
binding rules (§0.3.1) confine the value to its owning function.

**Why.** One function name (`append`, `put`, `remove`), one form, one
semantics — value semantics — with performance recovered by analysis
rather than by a parallel imperative API. The programmer never chooses
between "fast but aliased" and "safe but copying"; the compiler proves
which one is available.

**Rejected alternative: paired overloads.** An earlier design gave
every mutating operation two overloads sharing a name — a persistent
form returning a new collection and a `mutable`-receiver form mutating
in place — resolved by whether the argument was declared `mutable`.
It was dropped: the dead-value pass already converts
the persistent form into in-place mutation in exactly the cases the
mutable overload covered, so the second form added API surface and a
resolution rule without adding capability.


## 4. & for concatenation — ordered sequences only

**The problem.** Every collection-manipulating language provides some
operator for "combine these two". Strings use `+` (Java), `..` (Lua),
`&` (Ada, Basic). Lists use `++` (Haskell), `+` (Python), a method
`addAll` (Java). Sets use `|` or `union`. The different spellings create
cognitive load — but so does one spelling stretched over operations
that are not the same operation.

**The chosen solution.** `&` means concatenation, and concatenation is
defined exactly where "a followed by b" is meaningful — on ordered
sequences:

- **`String`** — character concatenation.
- **`List(T)`** — sequence concatenation. `List(1,2,3) & List(4,5,6)` is
  `List(1,2,3,4,5,6)` (equivalent to `merge` on Lists, §17.1.1).
- **Parser sequences** — `a & b` in the Parse package means "a then b"
  (§17.22).

`Set` and `Map` combine through named functions instead (§17.1.2,
§17.1.3): `merge` (union for Set; for Map, a required resolver
decides each conflicting key), `intersect`, and `difference`.

**Why.** Concatenation preserves order and multiplicity; that is its
meaning. Set union discards duplicates and has no order; Map merge
needs a conflict policy. Spelling those `&` would make one operator
mean three different things, with the differences exactly where bugs
hide — `a & b == b & a` for sets but not for lists, element loss for
maps but not for strings. A named function carries the actual
semantics: `merge(defaults, overrides, resolve = keep_newer)` says
which value wins (§17.1.3) in a way `defaults & overrides` does not —
and since the resolver is required (chapter 15 §9.42), no
map merge loses a value without the program saying so.

`&` requires matching element types: `List(Byte) & List(String)` is a
compile error at the type-parameter level.

**Rejected alternative.** A single `Concatenable` contract spanning
String, List, Set, and Map — `&` as universal "combine", with `merge`
deleted. Rejected for the reason above: it optimises spelling
uniformity at the cost of semantic precision, and the uniform spelling
reads identically for operations that do not behave identically.


## 5. 1-based for positions, 0-based for values

**The problem.** C-family languages use 0-based indexing everywhere,
conflating two different concepts: a *position* ("the Nth thing in an
ordered set") and a *value* ("a raw numeric quantity, offset, or
address"). This produces a recurring off-by-one pattern: a loop bound
written `0..n-1`, a `length - 1` subtraction to access the last element,
a readme that has to explain what the first character is.

**The chosen solution.** Positions are 1-based; values are
0-based.

- **Collection indexing** — 1-based. `items[1]` is the first element;
  `items[count(items)]` is the last.
- **String character indexing** — 1-based. `"Alice"[4]` is `"c"`.
- **Enumeration ordinals** — 1-based. `Mon'ordinal` is 1, `Sun'ordinal`
  is 7. (The `pos` attribute was renamed `ordinal` at the same review.)
- **`Match.position`** — 1-based character position into the source
  string (amended in the same review).

Value-space stays 0-based because zero is the smallest non-negative
integer, not because zero is "the first":

- **`Byte'first`** is 0.
- **`Hardware.Uint32'first`** is 0.
- **`bit(word, 0)`** is the LSB (hardware convention).
- **File byte offsets** are 0-based.
- **Programmer-declared ranges** are whatever the programmer declared.
  `type Index is 0..999` still starts at 0 — the programmer chose it.

Loops become cleaner:

```brava
# Before: the idiomatic "-1 because 0-based"
for i in 0..count(items) - 1
    process(items[i])
end for

# After: no -1, and the subscript needs no proof: i is a
# Position(items) (chapter 02 §17)
for i in items'range
    process(items[i])
end for

# Best: when only the elements matter, skip positions entirely
for item in items
    process(item)
end for
```

**Why.** The 1-based / 0-based split matches how people actually talk
about data. "Which element is this?" is a 1-based question. "How many
bytes from the start?" is a 0-based question. The two have been
conflated since C, and the off-by-one bugs that come from the conflation
are a real cost. Brava separates them.

The 1-based decision applies only where the language itself chooses the
index space: `List`, `String`, `Set` and `Map` iteration order where
it has meaning, and enumerations. Everything else — bytes, pointers,
file offsets, bit positions within a word — is value-space and stays
0-based.


## 6. Set and Map keys are ordered

**The problem.** A `Set` or `Map` whose keys are merely `Equatable`
needs a hash, and its iteration order is then whatever the hash layout
gives — which can vary by compiler version, target or hash function.
A pure function that iterates such a map, returning its first key or
formatting it, then depended on hash layout, breaking "same inputs,
same output" and the bit-identical ethos of floating point. Insertion
order (Python's dicts, Java's `LinkedHashMap`) removes the layout
dependence but not the deeper fault: two *equal* sets could still
iterate differently (`first(s)` differed for `Set(1, 2)` and
`Set(2, 1)`), so equal values were distinguishable. That breaks
purity, substitution of equals for equals, memoisation, and proof.
And the "forgot to update hashCode when I changed equals" bug is a
classic of every language that makes users write both.

**The chosen solution.** Set elements and Map keys must be `Equatable`
and `Comparable`, with an ordering that is total and consistent with
`==`, and every `Set` and `Map` iterates in ascending order (§7.8).
Order then depends only on the contents. Insertion order is a property
of `List` alone. Enumeration keys are declared `Comparable`; `Boolean`
is not `Comparable`, so it is not a key type. `Set` and `Map` are
themselves `Comparable` when their contents are, so `Set(Set(T))`
works. Equal-priority `PriorityQueue` entries dequeue first-in
first-out, for the same reason. Hashing, where an implementation uses
it, is invisible and derived from the same key as equality. The
earlier positions — `Equatable` sufficient, then insertion order — are
recorded in [chapter 15](15_what_was_rejected.md) §9.8.

Generation rules (for implementations that hash internally):

- Primitive types — identity hash or splitmix64.
- String — FNV-1a or wyhash on byte content.
- Enumeration — ordinal.
- Group — combine field hashes.
- Class — the hash of its `equality_key` (or `order_key`) projection.
  A class never writes `==` or a hash; it gives a key, and equality,
  ordering and hashing all derive from it (spec §6.4.2).

```brava
# Colours in the same 16-wide bucket on every channel are equal;
# perceptual closeness is an ordinary function, not ==.
class Colour is Equatable, Comparable
private
    red: Byte
    green: Byte
    blue: Byte
public
    function order_key(c: Colour) return ColourBucket ... end order_key
    function similar(a: Colour, b: Colour) return Boolean ... end similar
end Colour
```

**Why.** Hashing is an implementation detail of the data structure, not
a semantic property of the type. From the programmer's perspective, the
question "can this value live in a set?" has one answer: "can I compare
and order it consistently?". Every built-in key type, every group with
a complete `Comparable` field list, and every class with one key
projection already can.

Custom equality is a key, not an operator. The worked example that
once justified hand-written `==` was wrong twice: "distance below 10"
is not transitive, so a `Set` of colours had insertion-order-dependent
contents, and its quantised `hash_fields` disagreed with its `==` (red
15 and red 17 were "equal" but hashed to buckets 0 and 1). Deriving
`==`, `<` and the hash from one key projection makes them agree by
construction — the key-extractor pattern of Java's
`Comparator.comparing` and Python's `key=`. The superseded design is
recorded in [chapter 15](15_what_was_rejected.md) §9.7.


## 7. LINQ-style query chains

**The problem.** Collection processing is the single largest source of
boilerplate in typed languages. "Find all orders placed this week with
value over 500 CHF, sorted by value, return the customer names" requires
a mutable accumulator, a loop, a conditional, a sort call, and a second
loop to project names. Each step is an opportunity for an off-by-one
error, a wrong variable name, or an accidental mutation.

**Alternatives considered.**

- **For-loop with accumulators.** The Pascal/Ada tradition. Maximally
  explicit but verbose, error-prone, and opaque to the compiler's
  optimiser (the intent is hidden inside an arbitrary loop body).
- **Comprehensions** (Python, Haskell). Compact for simple cases, nest
  poorly for multi-step filter-project-sort.
- **Method chaining with lambdas** (Rust, Kotlin, Swift). Powerful and
  composable, but each step introduces an anonymous closure with a
  parameter name the reader must track. Ruled out by Brava's no-lambda
  design.
- **SQL as a sublanguage.** Expressive for relational data, awkward for
  in-memory collections. Two type systems, two scoping rules.

**The chosen solution.** LINQ-style dot chaining (§9.6). Operations
like `where`, `select`, `order_by`, `any`, `count`, `sum` are chained
with dot notation on any `Iterable`. Underlying signatures live in the
`Query` package.

```brava
use Query

high_value_customers: List(String) = orders
    .where(placed >= start_of_week and total >= 500.0)
    .order_by(total)
    .reverse()
    .select(customer_name)
```

**Why.** LINQ chains compose (each step returns an `Iterable`), read
declaratively (the intent is visible without loop mechanics), and are
amenable to compiler optimisation — lazy evaluation, fusion, and even
SQL translation for database-backed sequences. Crucially they do not
require lambdas.


## 8. Implicit element access

**The problem.** Every LINQ-style system needs a way to refer to "the
current element" inside each chain operation. In C#, a lambda parameter:
`.Where(o => o.total > 500)`. In Rust, a closure: `.filter(|o| o.total > 500)`.
Both require naming the element, wrapping the expression in a function
literal, and maintaining that name across the chain.

**Alternatives considered.** Explicit lambda syntax (ruled out).
Placeholder syntax (`_`, `it`); ambiguous when nesting. Macro-based
expression rewriting; opaque, and Brava has no macro system.

**The chosen solution.** Implicit element access (§9.6.2). Inside a
query chain on an `Iterable(T)`, the field names of `T` are directly
visible. The compiler resolves bare identifiers against the element
type first, then against the enclosing scope.

```brava
# 'status', 'reason', 'placed', 'customer_name' resolve to the
# Order element's fields.
lost: List(String) = orders
    .where(status == Cancelled and reason == FraudSuspected)
    .order_by(placed)
    .select(customer_name)
```

**Why.** Implicit element access lets element field names stand in for
the element. Inside a chain on `List(Order)`, the compiler resolves
bare identifiers against `Order`'s fields first, then against the
enclosing scope. The field names *are* the vocabulary — zero naming
overhead — and the compiler generates a pure function from the
expression with no captured state. The resolution rule matches
intuition: on a list of orders, `total` obviously means the order's
total, not some local variable that happens to share the name.

A projection or predicate is always an element-bound *expression* — a
field, or a function applied to fields (`select(promote(name))`). A
bare function name as the argument (`students.select(promote)`) is
rejected (`E_QUERY_FUNC_PROJECTION`, §9.6.2): Brava has no
function-valued projections, so the element vocabulary stays
expressions over fields, never callables passed by name.


## 9. Lazy by default; aggregations are eager

**The problem.** A chain `.where(...).order_by(...).take(5)` could be
evaluated eagerly (build a filtered list, sort, slice the first five) or
lazily (pull elements through the pipeline one at a time, stopping at
five). Eager creates intermediate collections; lazy avoids them.

**The chosen solution.** Lazy by default (§9.6.4). Filtering, projection,
ordering, and extraction operations return `Iterable` and are lazy.
Aggregations (`count`, `sum`, `average`, `min`, `max`, `reduce`)
consume the pipeline and return a concrete value. Materialisation into
a concrete collection is target-type-directed: annotating the binding
`List(T)` (or `Set(T)`, …) collects the pipeline; no terminal
`.to_list()` is written where the target type already directs
(`E_REDUNDANT_MATERIALISER`).

```brava
# Lazy pipeline; the List(Order) target directs the collect.
top_five: List(Order) = orders
    .where(total >= 500.0)
    .order_by(total)
    .take(5)

# Eager: average consumes the full sequence.
mean: Currency = orders.select(total).average()
```

**Why.** Laziness is right for chains because most elements are
discarded. Short-circuiting operations (`take`, `first`, `any`, `all`)
are pointless under eager evaluation. No intermediate collections means
less allocation pressure.

The aggregation boundary is natural: `count` cannot return until it has
seen every element, so it must be eager. The programmer does not
annotate the boundary; it falls out from the operation's semantics.


## 10. The .from binder for nested disambiguation

**The problem.** Implicit element access works for flat chains. When a
chain contains a nested chain — e.g., `.where(invoices.any(...))` — and
inner and outer element types share field names (both have `id`, both
have `amount`), the inner scope shadows the outer. With no lambdas and no
anonymous variables, there was no syntax to refer to the outer element's
field from inside the nested chain.

**The chosen solution.** The `.from(name)` combinator (§9.6.3). As the
first operation of a chain, it binds a fresh lowercase name to the
element for the remainder of the chain:

```brava
late_payers: List(String) = customers.from(c)
    .where(invoices.any(customer_id == c.id and days_overdue > 30))
    .select(c.name)
```

The binder `c` names the customer. Inside `.any(...)`, bare
`customer_id` and `days_overdue` resolve to the invoice's fields;
`c.id` and `c.name` unambiguously refer to the outer customer. The
binder is a binding occurrence, not a value expression: it must be a
single bare lowercase name, it must not shadow anything visible in an
enclosing scope (§11.3.1), it appears at most once and only first, and
it is visible only within its own chain. Inside the chain, `c.field`
and bare `field` are equivalent (§9.6.3) — the binder is optional for
flat chains with no nesting ambiguity.

**Why.** `.from` reuses the chain's own dot-combinator shape — no new
operator, no grammar change, and the name echoes SQL's `FROM`-clause
range variable, so the reading is familiar. Because the binder obeys
the no-shadowing rule, name-to-declaration mapping stays globally
unique inside the chain just as inside a function.

**Rejected alternative: juxtaposed SQL-style aliases.** Writing the
alias between the collection and the chain (`customers c.where(...)`)
was considered — two identifiers in sequence are not valid anywhere
else in Brava, so the grammar was available. Rejected in favour of
`.from`: the juxtaposed form buries a binding occurrence in whitespace
where a reader can miss it, while `.from(c)` declares it with the same
visual weight as every other chain step.


## 11. then_by for multi-field sorting

Multi-field sorting reads as a chain in natural priority order:

```brava
# Sort by department, break ties by grade, then by surname.
roster: List(Employee) = employees
    .order_by(department)
    .then_by(grade)
    .then_by(surname)
```

The compiler may fuse `order_by` and `then_by` into a single sort with
a composite key — one O(n log n) pass, not several (§17.2). For a
descending key, `order_by_descending` inverts the comparison rather
than reversing the output, so it is stable like `order_by`: equal
elements keep their original order. Mixed-direction multi-key sorts
exploit that stability the Python way — sort by the secondary key
first, then by the primary: stable sorts compose predictably
(§17.2, R-17-QUERY-13).

A sort key is an element-bound expression like any other projection
(§8 above): a field, or a function applied to fields
(`order_by(effective_priority(task_class, age))`). There is no
comparator-function form — ordering always comes from a `Comparable`
key, never from a callable passed by name.


## 12. Runtime representation decisions

Implementation concern; stated here for completeness (compiler notes
§2.1–2.3):

- **List** — growable array. Go slice in phase 1; C array with doubling
  in phase 2; LLVM with stack-inlining for small lists in phase 3.
- **Set** — an ascending run of elements; every element is `Comparable`
  (R-07-COLL-KEY-1), so there is no hash-backed Set.
- **Map** — ordered by key, every key `Comparable` (R-07-COLL-KEY-1;
  an earlier hash table for `Equatable`-only keys, and an earlier
  design of insertion-ordered hash collections, were withdrawn). The backing store is chosen by key type (§7.8.2):
  a dense array for small discrete keys, a Patricia trie for `String` and
  `List` keys, a B+ tree for general `Comparable` keys. The implementation
  realises them as one ascending run of pairs plus a log-structured tail
  of sorted runs, searched by binary search under the key type's order (a
  word compare, or the key type's `<` as a function value for groups,
  classes, 128-bit and nested keys): `put` is O(log n) amortised, `get`
  and `contains_key` O(log^2 n), and every ordered reader first merges the
  tail, O(n), the cost of walking the Map once. Backing stores are
  invisible: only the ascending order is observable.
- **PriorityQueue** — binary heap (§17.1.4).

Memory management follows the phase model. Phase 1 uses Go's GC. Phases
2 and 3 use reference counting, because Brava's no-cycles guarantee
(Chapter 04 §7) makes refcounts a complete solution with deterministic
deallocation and no pauses. Escape analysis elides refcounts for values
that do not escape.

**Why reference counting, not tracing GC.** Tracing GC introduces
unpredictable pauses, which matters for Brava's target domains — audio,
real-time control, interactive applications. Refcounting without cycles
is deterministic, low-overhead, and amenable to aggressive elision. The
no-cycles guarantee is what makes this safe; without it, refcounting
would leak.


## 13. Ranges ascend; the step sets the direction

**The problem.** Three definitions of reverse iteration once coexisted:
ascending ranges with a negative step (§9.5), a rule that the bounds
order must match the step's sign and panic otherwise, and a `reverse`
keyword that was never reserved. The bounds-order rule contradicted the
empty-range rule, and nothing said where a negative step starts.

**The chosen solution.** A range is always ascending, and `a..b` with
`a` after `b` is empty — zero iterations whatever the step. Only the
sign of `step` sets the direction: a positive step counts up from
`'first`, a negative step counts down from `'last` (`0..99 step -2` is
99, 97, …, 1). There is no `reverse` and no bounds-order check
(§10.3.1).

**Why.** The empty-range rule must win: `for i in 1..count(list)` has to
do nothing on an empty list, not panic. A ranged `for` is then a plain
loop over one finite ascending sequence, read forwards or backwards.

## 14. One element per `[]`; slices and selections are named

**The problem.** `items[i]` was eager and panicked at once, while
`items[2..8]` was a lazy pipeline that panicked later, wherever it was
iterated — a different cost, timing of failure and result type, chosen
silently by the type of the index. Strings were inconsistent with
both: `name[2..4]` was an eager substring. And a pipeline over a
`mutable` local was a second holder of its value, defeating the
in-place guarantee (or letting a loop see its own source change),
while a stored or returned pipeline holding a nested function carried
it out of its frame.

**The chosen solution.** `[]` means exactly one element, eagerly,
everywhere (spec §9.5.1). A contiguous run is the eager `slice(c, r)`,
of the same kind as its source; an arbitrary selection is the lazy
query `c.at(ix)`. A pipeline capturing only immutable values and
top-level functions is first-class; one capturing a `mutable` binding
or calling a nested function is second-class — a `for` source, a call
argument or an immediate materialisation — and its captured `mutable`
may not be modified or lent while it runs (§9.6.7).

**Why.** Each spelling now has one cost model and one failure timing.
The second-class rule reuses the nested functions' call-argument
discipline, so the check is local to one statement. In the formal core
a first-class pipeline is an iterator value and a second-class one is
lambda-lifted.


## 15. Duplicate keys are errors, not choices

**The problem.** Nothing said whether `Map("alice" = 30, "alice" = 31)`
was an error, last-one-wins, or silently deduplicated. Python and Go
let a later computed key win at run time, discarding data without
notice.

**The chosen solution.** Constant duplicates in `Map` and `Set`
literals are compile errors; computed duplicates collapse in a `Set`
(deduplication is what a set means) and panic `DuplicateKey` in a
`Map` (spec §7.8.1). `put` replaces by definition.

**Why.** A constant duplicate is almost always a typo the compiler can
see (Go rejects them likewise). Two values for one key is an
ambiguity, not a choice; a silent winner would lose data.
`DuplicateKey` is a resource-class panic — it depends on run-time
data the compiler cannot see — and is catchable.


## 16. Parallel queries are invisible

**The problem.** The specification once let the runtime execute any
query chain in parallel, unconditionally (R-09-QUERY-8). Three
differences could then be observed: the effects of impure functions
passed into a chain were reordered; elements beyond a short-circuit
point could panic where sequential evaluation returned normally; and
when several elements panicked, the reported one depended on thread
timing.

**The chosen solution**. A chain means lazy, left-to-right, element-by-element
evaluation, and nothing else. The runtime may parallelise only when
every operation in the chain is pure (by the same analysis as panic
sets), must discard speculative work and panics beyond a short-circuit,
and must deliver the earliest panic in sequential order. The one
permitted difference is resource exhaustion (`AllocationFailure`,
`StackExhausted`).

**Why.** Parallelism is an optimisation, and an optimisation that
changes results is a bug. Ordered speculative execution under these
rules is established practice (Java's ordered parallel streams for
`findFirst`). The formal core contains no parallelism at all; the rules
are obligations on the implementation, so a proof about the sequential
meaning holds for every run.


## Summary

| Concept | Mechanism | Spec |
|---|---|---|
| Core collections | `List`, `Set`, `Map`, `PriorityQueue` | §17.1 |
| Cyclic structures | ID pattern over `Map` | §8.6.2, Chapter 04 |
| Iteration contract | `Iterable(T)`, fresh on each `.iterator()` call | §6.4.1 |
| Multi-pass | Universal — lazy sources re-run; materialise via a concrete target type to amortise | §6.4.1, §9.6 |
| Functional + imperative | Single persistent form; in-place by dead-value liveness | §17.1, Chapter 03 |
| Concatenation | `&` on ordered sequences; `merge`/`intersect`/`difference` for Set and Map | §17.1 |
| Index base | 1 for positions, 0 for values | §0 (R-00-INDEX-1) |
| Indexing | `[]` one element; eager `slice`; lazy `.at` | §9.5.1 |
| Pipeline capture | Second-class when capturing `mutable` or nested functions | §9.6.7 |
| Duplicate keys | Constant: compile error; computed: Set collapses, Map panics | §7.8.1 |
| Equality / ordering | Derived: group fields, or a class's `equality_key` / `order_key`; hashing invisible | §6.4.2 |
| Query chains | LINQ-style dot chaining | §9.6 |
| Element access | Implicit field resolution | §9.6.2 |
| Nested disambiguation | `.from(name)` binder | §9.6.3 |
| Evaluation | Lazy; aggregations eager; target-type-directed collect | §9.6.4 |
| Multi-field sorting | `then_by` chain | §17.2 |

## Addendum: effects travel in `Iterable(T)`

A pipeline over a gateway read does I/O each time it advances. If `Iterable(T)`
stated nothing, a pure function could take such a pipeline and advance it, and
purity would hold only by luck. Brava therefore gives `Iterable(T)` and
`Iterator(T)` the effect clause a function type has (`impure`, `panics ...`),
checked where the value is created and followed by every advance: a `for`, a
terminal operation, `yield from`. A pure consumer then accepts only pure
iterables, and a consumer of an impure one is impure, which is the same law as
for function values (R-06-ITER-EFFECT-1).

Set and Map keys follow one rule: the ordering must agree with `==`. For a class
this also means the key projection keeps what the program can observe, so two
values that compare equal cannot differ in a field another function reads
(R-06-HASH-6).
