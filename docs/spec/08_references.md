# 8. References

*Normative specification. For design rationale, see [`rationale/04_references.md`](../rationale/04_references.md).*

<!-- R-08-DEF-1, robust, E_USE_MEMORY_MISSING -->
References provide indirection and optionality. They require
`use Memory`: a file that writes reference syntax — the `@T` type
form, the `?` existence test (§8.3) or the `NONE` literal (§8.2) —
carries a `use Memory` clause. Writing `@T` or `?` without it is a
compile error with diagnostic `E_USE_MEMORY_MISSING`; `NONE` without
it is an unresolved name (`E_UNRESOLVED_IDENTIFIER`, with the
suggested import of §12.13). The requirement is on writing the
syntax: a `@T` value that `Core` produces (`Iterator(T).next`,
`T'try`) may be received and passed on without the import
(R-12-PRELUDE-2).

## 8.1 The `@` operator

<!-- R-08-AT-1, normal -->
`@T` denotes an optional reference to a value of type `T`. A
member of type `@T` may hold either a value of `T` or `NONE`.

```brava
group TreeNode is
    value: Quantity
    left: @TreeNode
    right: @TreeNode
end TreeNode
```

## 8.2 NONE

<!-- R-08-NONE-1, normal -->
`NONE` is the empty reference literal. It represents the
absence of a value for any `@T` type.

```brava
left: @TreeNode = NONE
right: @TreeNode = NONE
```

<!-- R-08-NONE-2, robust, E_NONE_CONTEXT -->
`NONE` may appear only where the expected type is `@T`. In any
other context the use of `NONE` is a compile error.

```brava
# valid uses
node: @TreeNode = NONE                         # initialisation
node = NONE                                      # assignment
return NONE                                      # from function returning @T
process(NONE)                                    # argument to @T parameter
```

```brava
quantity: Quantity = NONE                               # compile error: Quantity is not @T
if node == NONE ...                              # compile error: use node? instead
items: List(Quantity) = List(NONE, NONE) # compile error: Quantity is not @T
```

<!-- R-08-NONE-3, normal -->
A `List(@Quantity)` may contain NONE elements, since each element
is `@Quantity`:

```brava
items: List(@Quantity) = List(NONE, NONE) # valid: @Quantity accepts NONE
```

<!-- R-08-NONE-4, normal -->
`NONE` is not a type. It is a literal value that inhabits any
`@T` type. It requires `use Memory`.

## 8.2.1 Implicit `T` to `@T` promotion

<!-- R-08-PROMOTE-1, normal -->
A plain `T` value may appear wherever `@T` is expected:
initialisations, assignments, return statements, and arguments
to `@T` parameters. The compiler promotes the value to `@T`
implicitly.

```brava
node: @Quantity = 42                   # T to @T: implicit
result: @String = find_name()         # return value promoted
```

<!-- R-08-PROMOTE-2, normal -->
Both directions — absent value (`NONE`) and present value
(`T`) — are implicit. The unsafe direction (`@T` to `T`, which
can fail if NONE) requires the `?` guard.

## 8.3 Existence check

<!-- R-08-CHECK-1, normal -->
The `?` operator tests whether a reference has a value.

<!-- R-08-CHECK-2, robust, E_REF_UNCHECKED -->
The compiler rejects any access to an `@` value not guarded by
a `?` check.

```brava
if node.left?
    # node.left is narrowed to T here (not @T)
    process(node.left)
end if
```

<!-- R-08-CHECK-3, normal -->
After a successful `?` guard, the reference is **narrowed**
from `@T` to `T` within the guarded scope. The value can be
used directly as an `T` — no unwrapping function is needed.
This is flow-sensitive typing: the compiler tracks the `?`
check and adjusts the type in the branch where the reference
is known to have a value.

```brava
current: @Quantity = get(items, index)
if current?
    # current is Quantity here, not @Quantity
    total = total + current + 1
end if
```

<!-- R-08-CHECK-4, normal -->
The narrowing applies in `if` branches guarded by `?`, and in
code following an early exit guarded by `not ... ?`:

```brava
if not node.left?
    return 0
end if
# node.left is narrowed to T from here onward
process(node.left)
```

<!-- R-08-CHECK-7, robust, E_REF_UNCHECKED -->
**Narrowing ends at a rebinding.** A presence fact lasts only while the
value it was established for is the binding's value. Any assignment to the
narrowed reference removes the narrowing (`current = NONE` makes `current` an
`@T` again; an assignment keeps it only when the assigned value is proven
present), and so does a write-back through a loan of it. Replacing a binding
removes every narrowing of its fields (`node = other` ends the facts about
`node.left`). A later read of the reference as a `T` is `E_REF_UNCHECKED`.

<!-- R-08-CHECK-6, normal -->
**Narrowing across `and`.** In a condition `a and b`, a reference
guarded by `x?` in `a` is narrowed in `b` as well as in the guarded
scope, so a chain through optional references is a guard joined with
`and`:

```brava
if order? and order.customer? and order.customer.name?
    Io.print_line(order.customer.name)      # narrowed to String
end if
```

<!-- R-08-CHECK-5, robust, E_REF_UNCHECKED -->
`?` is the only way to test for NONE — comparison operators
(`==`, `<>`) are not permitted on references for this purpose.

## 8.4 One mechanism for absent values

<!-- R-08-ONE-1, normal -->
The `?` guard with its narrowing (R-08-CHECK-3/-4/-6) is the only
mechanism for absent values. There is no safe-navigation operator
(`?.` is not a token) and no `value_or` function. A default is written
with an `if`, or with a user function — which, like every function,
evaluates its arguments before the call:

```brava
port: Port = DEFAULT_PORT
if config.port?
    port = config.port
end if
```

## 8.5 (removed)

Default extraction (`value_or`) was removed with safe navigation
(R-08-ONE-1); the section number is kept so later numbering is
unchanged.

## 8.6 Limitations

<!-- R-08-IMMUT-1, normal -->
References are immutable. They refer to values; they do not
enable mutation.
<!-- R-08-IMMUT-2, structural -->
Whether the compiler shares or copies is an
optimisation decision.

### 8.6.1 References cannot form cycles

<!-- R-08-CYCLE-1, normal -->
Because references are immutable, a cyclic structure (A points
to B, B points to A) cannot be constructed with `@`
references. You cannot create A, then B, then point A to B and
B to A — the first reference is set at creation and cannot be
updated.

### 8.6.2 Cyclic and graph structures use the ID pattern

<!-- R-08-CYCLE-2, normal -->
For graphs, doubly-linked lists, and any structure with
bidirectional or cyclic relationships, use integer IDs and a
`Map` as a lookup table instead of `@` references. Nodes hold
IDs, not references. The Map holds all nodes. Cycles are
represented through IDs, not through reference chains.

```brava
group Node is
    id: NodeId
    edges: List(NodeId)    # IDs, not @references
end Node

# The graph is a Map. Cycles exist in the IDs.
mutable graph: Map(NodeId, Node) = Map()
# ... build the graph, including cycles ...
result: Map(NodeId, Node) = graph    # move out (R-00-MUTABLE-6)
return result                                 # cycles preserved
```

The returned immutable Map IS the graph. Consumers traverse it
via ID lookups.

See the graph.brava appendix for guidance on when to use `@`
references vs the ID pattern vs `List` with indices.

### 8.6.3 Structural vs computational optionality

<!-- R-08-RESULT-1, normal -->
`@T` and `Result(T, E)` both express "a value that might not
exist," but they serve different purposes:

- **`@T` (structural optionality):** a field or reference that may or may
  not have a value as part of the data structure's shape. The absence is
  part of the data, not the result of a computation.

- **`Result(T, E)` (computational optionality):** an operation that might
  succeed or fail. The absence is the result of trying something that
  didn't work.

<!-- R-08-RESULT-2, normal -->
Prefer `Result(T, E)` for generic functions that search or
compute:

```brava
# Preferred: Result says "I tried and here's what happened."
function find_first(items: List(T)) return Result(T, String)
    require none
    ensure  none

# Avoid: @T creates @@T when T is already optional.
function find_first(items: List(T)) return @T
    require none
    ensure  none
```

This avoids nested optionality (`@@T`) when `T` is itself an
optional type, and provides an error description when the
operation fails.

### 8.6.4 Collections with optional value types

<!-- R-08-MAP_OPT-1, normal -->
When the value type of a Map is itself optional —
`Map(String, @Node)` — the return type of `get` would
logically be `@@Node`. Brava does not support nested
optionality, so `get` returns `@Node`. This means the caller
cannot distinguish "key absent" from "key present with value
NONE" using `get` alone.

<!-- R-08-MAP_OPT-2, normal -->
Use `contains` to distinguish the two cases:

```brava
routes: Map(String, @Node) = ...

if contains(routes, "eth1")
    target: @Node = get(routes, "eth1")
    # key exists; target may be NONE (intentionally mapped to NONE)
else
    # key does not exist
end if
```

This pattern is required whenever `Map(K, @V)` is used and
the distinction between absent and NONE matters.

<!-- R-08-MAP_OPT-3, robust -->
The same holds for every `@T` whose `T` is itself optional: `@T` of
an optional `T` is `T`. `get` of a `List(@U)`, `first_or` /
`last_or` / `single_or` of a sequence of `@U`, `try_receive` of a
`Receiver(@U)` and every generic `@T` result instantiated with an
optional `T` are `@U`, NONE both for "no element" and for an element
that is NONE. Writing an optional of an optional type — `@@U`, or `@M`
where `M` names an optional type — is rejected with `E_TYPE`.
