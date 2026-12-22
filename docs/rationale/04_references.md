# 04. References and cycles

Brava's reference system does exactly two things: allow recursive data
structures (a type cannot contain itself by value) and express optionality
(a field that may not have a value). Every decision in this chapter
follows from keeping the mechanism that narrow. Brava's references are
not a constrained general-purpose pointer system; they are the minimum
that covers those two use cases.


## 1. One reference operator, everywhere

**The problem.** Recursive types need indirection. A `TreeNode` cannot
contain a `TreeNode` by value. Most languages solve this with pointers,
references, smart pointers, or access types. Ada uses named access types
with explicit allocation; C++ distinguishes raw pointers, smart pointers,
and references; Rust distinguishes `Box`, `Rc`, `Arc`, and raw pointers.
Each layer is a concept the programmer must learn and get right.

**Alternatives considered.** Ada-style named access types (verbose,
accessibility-level anomalies). Rust-style ownership-qualified pointers
(expressive but a steep learning curve). C#-style implicit reference
semantics for classes (conflates reference semantics with class identity).

**The chosen solution.** A single prefix operator `@` applied to any type.
`@T` means "an optional reference to an T". No named types, no allocation
keywords, no ownership annotations.

```brava
type NodeValue is 0..1_000_000

class TreeNode is
private
    value: NodeValue
    left: @TreeNode
    right: @TreeNode
public
    ...
end TreeNode
```

**Why.** `@T` is one concept, not a family. The programmer learns one
thing: `@T` means "maybe an T, accessed by reference". The compiler picks
the underlying representation: inline optional, heap pointer with
reference count, arena-allocated node, whatever fits. The programmer never
sees the representation. Consistent with Brava's philosophy that types
describe values, not memory layout (§2).

References require `use Memory` (§8). `@T`, `NONE` and `?` come into
scope through the Memory package (§17.9), the
same way collections come through `use Collections` — a program that
uses no indirection imports nothing and pays nothing, and the import
line tells the reader up front that the unit deals in optional
references.


## 2. Implicit promotion from T to @T

**The problem.** The alternative is an explicit `to_ref` function to
convert a plain value to a reference. Building a tree would mean
wrapping every leaf value in `to_ref`. Returning a found value from a
function with return type `@T` would require `return to_ref(result)`.
The noise would be proportional to how often you use optionality — exactly the wrong incentive.

**The chosen solution.** A plain `T` appears wherever `@T` is expected.
The compiler promotes silently (§8.2.1):

```brava
head: @TreeNode = TreeNode(value = 1, left = NONE, right = NONE)
result: @String = find_name(db, key)
```

**Why.** Promotion is always safe — wrapping a value in an optional
reference cannot fail. The reverse direction (`@T` to `T`) *can* fail if
the reference is `NONE`, so that direction requires the `?` guard. Safe
direction implicit, unsafe direction explicit: a principle applied
throughout the language.


## 3. NONE inhabits @T directly

**The problem.** Brava needs a way to express "no value". A sentinel that
inhabits every type (Java's `null`) is the billion-dollar mistake. A
wrapper type (`Option<T>`, `Maybe a`) is safe but creates nesting problems:
`Optional(Optional(T))` has three states, and generic code must deal with
them.

**The chosen solution.** `NONE` is a literal value, not a type. It
inhabits any `@T` but no plain `T` (§8.2):

```brava
node: @TreeNode = NONE    # valid: @T accepts NONE
quantity: Quantity = NONE         # compile error: Quantity is not @T
```

**Why.** `NONE` is safe because it can only appear where the type itself
declares optionality via `@`. You cannot assign `NONE` to a `Quantity` — the
type system prevents it. Null-safety without a wrapper type, and no
nesting problem because `@T` is not a generic wrapper — it is a type-
level annotation that the compiler handles specially.


## 4. NONE is a declared default, never an automatic one

A field declared `@T` in a group, class, or union variant may be
omitted from construction only when the type declares `= NONE` for it
(spec §4.1.1):

```brava
group Contact is
    name: String
    email: String
    phone: @String = NONE   # optional, and omittable by declaration
end Contact

contact: Contact = Contact(name = "Alice", email = "alice@example.com")
# phone is NONE because Contact says so

with_phone: Contact = Contact(
    name = "Alice",
    email = "alice@example.com",
    phone = "+41 22 000 0000")
```

**Why.** An automatic `NONE` would hide additions. Adding an `@T` field
to a group would leave every existing constructor compiling with `NONE`
— the same failure `when others` causes for enumerations, which Brava
forbids. A declared `= NONE` makes omission a decision taken once, in
the type, and leaves the compiler free to report every construction
site that has not decided. Style groups that want painless extension
declare every field `@T = NONE`; they lose nothing. The case for an
automatic `NONE`, and why Brava does not adopt it, is in
[chapter 15](15_what_was_rejected.md) §9.10.


## 5. The ? existence check, not ==NONE

**The problem.** Given that `@T` can be `NONE`, the programmer needs a
way to test for it. The obvious syntax is `if node == NONE`, but this
treats `NONE` as a value in the same domain as `T`, which it is not —
`NONE` is the absence of a value. Allowing `== NONE` also opens the door
to `<> NONE`, `case NONE`, and other combinatorial uses that blur the
line between "checking for existence" and "comparing values".

**The chosen solution.** The `?` postfix operator is the only way to test
for existence (§8.3):

```brava
if node.left?
    # node.left is narrowed from @TreeNode to TreeNode here —
    # used directly, no unwrapping function
    process(node.left)
end if
```

The compiler rejects any access to an `@T` value not guarded by `?`.
After a successful guard, the reference is *narrowed* from `@T` to
`T` within the guarded scope (§8.3); narrowing also applies after an
early exit guarded by `not ... ?`.

**Why.** `?` is a different operation from equality. Equality asks "are
these two values the same?"; existence asks "is there a value at all?".
Giving existence its own syntax makes the intent unambiguous and lets the
compiler enforce the guard: after `?` succeeds, the reference is known to
be non-NONE in that scope. This is flow-sensitive typing, though Brava
doesn't need to call it that.

Chains are guards joined with `and` — `if order? and order.customer?`
narrows each link in turn (§8.3). Absent values have one mechanism,
the `?` guard; Brava has no `?.` operator and no `value_or`
([chapter 15](15_what_was_rejected.md) §9.27): `value_or` would be a
special form disguised as a function — its default evaluated only when
needed, which no function can do — and `?.` would exist mainly to feed
it.

Narrowing persistence: after a successful `?` check, the narrowed type
is stable within the guarded scope. In pure code, no other computation
can mutate `v`'s fields. In impure code, gateway calls cannot reach
inside Brava values. Reassigning the variable invalidates the narrowing;
the compiler re-analyses from the reassignment.


## 6. Structural vs computational optionality

**The problem.** Both `@T` and `Result(T, E)` express "a value that might
not exist". Without clear guidance, programmers will use `@T` for
everything, including search results, parse outcomes, and lookup failures.
This causes a specific technical problem: when `T` is itself `@Something`,
the return type becomes `@@Something` — two layers of optionality with
ambiguous semantics.

**The chosen solution.** Draw a clear conceptual line (§8.6.3):

- **`@T` is structural optionality.** A field that may or may not have a
  value as part of the data's shape. The left child of a tree node. A
  shipping address's second line. A nullable database column. The
  absence is part of the data, not the result of a computation.
- **`Result(T, E)` is computational optionality.** An operation that
  might succeed or fail. Searching a collection. Parsing a string.
  Opening a file. The absence is the result of trying something that did
  not work, and the error variant explains why.

```brava
# Structural: the field might not exist
group ShippingAddress is
    first_line: String
    second_line: @String       # structural: part of the shape
    postcode: String
    city: String
end ShippingAddress

# Computational: the search might fail
function find_customer(db: Database,
                       email: String) return Result(Customer, DbError)
    require none
    ensure  none
```

**Why.** The distinction eliminates `@@T` in practice. Search functions
return `Result(T, E)`, not `@T`. If `T` happens to be `@Something`, the
result is `Result(@Something, DbError)` — one layer of optionality from
the search, one from the data, and they are syntactically and
semantically distinct. `Result` also carries an error description, which
`NONE` cannot.

This is a design guideline, not a compiler rule. The standard library
follows it, and application code should.


## 7. References are immutable; trees by construction

A reference value is a value like any other: it can be copied, compared
via `?`, and replaced by reassigning its containing variable. An `@T`
field is fixed at the moment its containing value is constructed;
constructing a second value with a different reference produces a new
value distinct from the first.

An `@T` field can refer only to a value that already exists when the
containing value is built. Pure Brava `@T` trees grow leaf-first; the
shape that emerges is always a tree.

```brava
# Try to build a cycle — cannot be done through @T alone.
first_node: Node = Node(name = "a", next = NONE)
second_node: Node = Node(name = "b", next = first_node)      # fine
third_node: Node = Node(name = "a", next = second_node)  # a different value; first_node unchanged
```

The cycle a→b→a exists in none of `first_node`, `second_node` and
`third_node`; all three are acyclic trees.

See §8.6.1.


## 8. Cyclic structures: the ID pattern

**The problem.** Real programs need cyclic structures: bidirectional
linked lists, dependency graphs, scene graphs, social networks, symbol
tables with back-references in an AST, observer patterns. The immutable-
reference rule rules out building these directly through `@T`.

**The chosen solution.** Cycles are represented through values, not
references (§8.6.2). Nodes carry IDs, the graph is a `Map` from ID to
node, edges are lists of IDs:

```brava
group Node is
    id: NodeId
    edges: List(NodeId)    # IDs, not @references
end Node

# The graph is a Map. Cycles exist in the IDs.
mutable graph: Map(NodeId, Node) = Map()
# ... build the graph, including cycles ...
result: Map(NodeId, Node) = graph    # copy out, immutable
return result                         # cycles preserved
```

The returned immutable Map *is* the graph. Consumers traverse it via ID
lookups.

**Why.** The ID pattern gives application code cyclic shape with all the
safety properties of immutable shared state. No `@` cycles — so the
no-cycle guarantee that makes reference counting complete (§11) is
preserved. No runtime aliasing concerns, no garbage-collected cycle
detector. Serialisation is natural — IDs are values, edges are pairs of
values, no pointer fix-up. And the structure composes with everything
else in the language: a graph held in a `Map` is a value that can be
copied, compared, sent on a channel, and shared between tasks like any
other value.

The costs are real and accepted: every traversal pays a Map lookup, a
node is meaningless without its containing Map, and the programmer
manages ID allocation. These are the price of keeping the reference
system cycle-free.

**The library alternative considered.** A dedicated
`Graph(K: Equatable, N, E)` class would absorb the
ID-pattern boilerplate — `add_node` / `add_edge` construction, a
`Graphs` package of algorithms (`bfs`, `dfs`, `topological_order`,
`shortest_path`, `has_cycle`, `strongly_connected_components`), with
`Map(K, N)` plus `Map(K, Map(K, E))` as the internal
representation. Nothing in the design requires a language change — it
is plain library code over `Map` — but it is not part of the standard
library (§17). Until it is adopted, the ID pattern is the supported
form, and §8.6.2 is its normative description.


## 9. The ADTs the library provides

The one dedicated ADT class is **`PriorityQueue(T: Comparable)`**
(§17.1.4): a min-priority queue backed by a binary heap, with
mutable-only operations (`enqueue`, `dequeue`, `peek`) — a priority
queue is created as a `mutable` local and does not escape its function.

The other classic ADTs are List usage patterns, not classes. A stack is
`append` and `last`/`remove` at the back of a `List`; a queue is
`append` at the back and `first`/`remove` at the front; `prepend` and
`append` together cover the deque shape. Dedicated `Stack(T)`,
`Queue(T)`, `Deque(T)`, and `RootedTree(T)` classes are not
adopted.

**Why.** Each of these would be a thin veneer over `List` or `Map`
operations that already exist and already read clearly at the call
site. Keeping the collection roster small (§17.1) keeps the compiler's
special knowledge small and the programmer's vocabulary small; a new
class earns its place only when it carries semantics a `List` cannot
express — which is exactly what `PriorityQueue`'s ordering invariant
does.


## 10. Observer / subscriber patterns use channels

Observer patterns (subject notifying many subscribers) are expressed
through channels (§13), not cyclic references:

```brava
class Publisher(T) is
private
    subscribers: List(Sender(T))
public
    function publisher() return Publisher(T)
        require none
        ensure  none
    is
        return Publisher(subscribers = List())
    end publisher

    function subscribe(p: Publisher(T),
                       s: Sender(T)) return Publisher(T)
        require none
        ensure  none
    is
        return Publisher(p, subscribers = append(p.subscribers, s))
    end subscribe

    function publish(p: Publisher(T), event: T)
        require none
        ensure  none
    is
        for s in p.subscribers
            if not try_send(s, event)
                # slow or dropped subscriber; policy decided here
            end if
        end for
    end publish
end Publisher
```

A subscriber creates its own channel with `channel()`, hands the
`Sender(T)` end to the Publisher, and consumes from the `Receiver(T)`
end with `receive` in its own task. No cycles at the type level — the
publisher holds the send ends it sends into; each subscriber holds the
receive end of the channel it registered.

**Why.** The observer pattern is event dispatch; channels are
Brava's event-dispatch mechanism. Expressing it as cyclic references
forces a memory-management problem (when do references die?) that does
not arise when the pattern is expressed as what it actually is.


## 11. Memory model: refcounting without a cycle collector

**The problem.** If `@T` creates heap-allocated references, something
must reclaim the memory. The standard options are tracing GC and
ownership-based deallocation.

**Alternatives considered.** Tracing GC (Java, Go, C#) simplifies the
programming model but introduces unpredictable pause times — a real
problem for audio DSP, game rendering, and any latency-sensitive workload.
Reference counting (Swift, Python) avoids pauses but cannot collect
cycles, adds overhead on every reference copy, and struggles with
multithreaded performance. Rust-style lifetimes are zero-overhead but
add significant type-system complexity.

**The chosen solution.** The memory model is hidden (§8.6). The compiler
picks the representation: inline optional, refcounted pointer, arena
allocation, or region-based reclamation. Because `@T` cannot form cycles
(§7 above), reference counting is always correct — no cycle collector is
needed. Escape analysis proves that many `@T` values never outlive their
creating scope and can be stack-allocated.

**Why.** The no-cycles guarantee is the key enabler. Once cycles are
impossible, reference counting becomes a complete solution with
deterministic deallocation and no pauses. The compiler elides refcounts
for values that do not escape, uses arena allocation for tree-building
phases, and shares immutable values freely. The programmer never sees
any of this — they write `@T` and the compiler handles the rest. Same
philosophy as hiding integer width behind range types.

The ID pattern further reduces pressure on the reference system. A
cyclic structure lives in a `Map` — a value type — so it inherits the
same memory behaviour as any other value. `@` handles trees and
optional fields (acyclic, often short-lived); `Map` and the other
collection classes handle everything else.


## Summary

| Use case | Mechanism |
|---|---|
| Optional field | `@T`, omittable when declared `= NONE` |
| Existence test | `?` operator |
| Chains and defaults | `?` guards joined with `and`; a plain local plus `if` |
| Search / parse / lookup failure | `Result(T, E)` |
| Recursive tree structure | `@T` references |
| Cyclic graph, bidirectional links | ID pattern: `Map(NodeId, Node)` (§8.6.2) |
| Stack, queue, deque | `List` operations (`append`, `prepend`, `first`, `last`, `remove`) |
| Priority scheduling | `PriorityQueue` (§17.1.4) |
| Observer / subscriber | Channels (channel ends `Sender(T)` / `Receiver(T)`, §13) |
