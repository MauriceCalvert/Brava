## 17.1 Collections

<!-- R-17-COLL-1, normal -->
Parameterised collection classes. See also section 7.8 for
construction literals, fill, slicing, and set operations.

<!-- R-17-COLL-3, normal -->
`List`, `Set`, `Map`, and `PriorityQueue` live in the
`Collections` package and require `use Collections`. They are
not part of the implicit prelude (§12.12) — only the scalar
built-ins (`Integral`, `Boolean`, `String`), the standard range `Byte`, and the
language-required contracts and type attributes are implicit.
A compilation unit that names any collection class without
`use Collections` is a compile error, accompanied by a
suggested-import diagnostic (§12.13). The compiler provides these classes and
their operations; their declarations in `Collections` are the signatures
R-12-PROVIDED-1 describes, so `List` and `Collections.List`, `count` and
`Collections.count` name one entity each.

<!-- R-17-COLL-4, normal -->
`clear(items)` returns the empty collection of `items`'s type: after
`items = clear(items)`, `count(items)` is 0. Like every collection operation it
has the single value-returning form (R-17-COLL-2) and never panics.

<!-- R-17-COLL-2, normal -->
Every mutating operation has a single value-returning form: it takes an
immutable collection and returns a new one, used by rebinding
(`items = op(items, …)`). There is no `mutable`-receiver overload. The compiler
mutates in place when the source binding is rebound by the call's result
and, at run time, holds the value's only reference, and makes a copy
otherwise (§0.3.1, R-00-MUTABLE-18). On a List, `items[index] = item`
is sugar for `items = set(items, index, item)`; on a Map,
`table[key] = value` is sugar for `table = put(table, key, value)`.

### 17.1.1 List

```brava
class List(T) is Iterable, Formattable
public

    # Size
    function count(s: List(T)) return Integral
        require none
        ensure  none
    function is_empty(s: List(T)) return Boolean
        require none
        ensure  none

    # Indexed access: one element (R-09-IDX-1); an index of type
    # Position(s) satisfies the require by typing (R-02-POS-5)
    function "[]"(s: List(T), i: Integral) return T
        require i >= 1 and i <= count(s)
        ensure  none
    function get(s: List(T), i: Integral) return @T
        require none
        ensure  none
    # Contiguous run, eager (R-09-IDX-12)
    function slice(s: List(T), r: Range(Integral))
        return List(T)
        require none
        ensure  none
    function first(s: List(T)) return T
        require count(s) >= 1
        ensure  none
    function last(s: List(T)) return T
        require count(s) >= 1
        ensure  none

    # Positions (§2.13): NONE for an empty list (R-17-LIST-12)
    function first_position(s: List(T)) return @Position(s)
        require none
        ensure  none
    function last_position(s: List(T)) return @Position(s)
        require none
        ensure  none

    # Modification (each returns the new List; rebind, §0.3.1)
    function append(s: List(T), e: T)
        return List(T)
        require none
        ensure  count(append'result) == count(s) + 1
    function prepend(s: List(T), e: T)
        return List(T)
        require none
        ensure  count(prepend'result) == count(s) + 1
    function insert(s: List(T), i: Integral, e: T)
        return List(T)
        require i >= 1 and i <= count(s)
        ensure  count(insert'result) == count(s) + 1
    function remove(s: List(T), i: Integral)
        return List(T)
        require i >= 1 and i <= count(s)
        ensure  count(remove'result) == count(s) - 1
    function merge(a: List(T), b: List(T))
        return List(T)
        require none
        ensure  count(merge'result) == count(a) + count(b)
    # `&` is concatenation, equivalent to merge (ordered sequences).
    function "&"(a: List(T), b: List(T))
        return List(T)
        require none
        ensure  none
    # `&` with one element joins it at the end or the front (R-17-LIST-11).
    function "&"(a: List(T), e: T) return List(T)
        require none
        ensure  none
    function "&"(e: T, b: List(T)) return List(T)
        require none
        ensure  none

    function clear(s: List(T)) return List(T)
        require none
        ensure  count(clear'result) == 0

    # Ascending natural order, stable (requires T: Comparable)
    function sort(s: List(T: Comparable)) return List(T)
        require none
        ensure  count(sort'result) == count(s)

    # Single-element store: `s[i] = v` is the sugar for
    # `s = set(s, i, v)`; `i` must be proven in 1..count(s).
    function set(s: List(T), i: Integral, v: T)
        return List(T)
        require i >= 1 and i <= count(s)
        ensure  count(set'result) == count(s)

    # Search (requires T: Equatable)
    function contains(s: List(T: Equatable),
                      e: T) return Boolean
        require none
        ensure  none
    function index_of(s: List(T: Equatable),
                      e: T) return @Position(s)
        require none
        ensure  none

    # Sublists (§3.7; written in Brava; T: Equatable where elements
    # are compared). On a String they act on code points.
    function includes(s: List(T: Equatable), sub: List(T)) return Boolean
        require none
        ensure  none
    function starts_with(s: List(T: Equatable), prefix: List(T)) return Boolean
        require none
        ensure  none
    function ends_with(s: List(T: Equatable), suffix: List(T)) return Boolean
        require none
        ensure  none
    function find(s: List(T: Equatable), sub: List(T)) return @Integral
        require none
        ensure  none
    function split(s: List(T: Equatable), separator: List(T)) return List(List(T))
        require count(separator) >= 1
        ensure  count(split'result) >= 1
    function left(s: List(T), length: Integral) return List(T)
        require none
        ensure  none
    function right(s: List(T), length: Integral) return List(T)
        require none
        ensure  none
    function replace(s: List(T: Equatable), old: List(T), new: List(T)) return List(T)
        require count(old) >= 1
        ensure  none
    function pad_left(s: List(T), width: Integral, fill: List(T)) return List(T)
        require count(fill) >= 1 or count(s) >= width
        ensure  none
    function pad_right(s: List(T), width: Integral, fill: List(T)) return List(T)
        require count(fill) >= 1 or count(s) >= width
        ensure  none
    function join(parts: List(List(T)), separator: List(T)) return List(T)
        require none
        ensure  none
    function repeat(s: List(T), n: Integral) return List(T)
        require none
        ensure  none

    # Equality (requires T: Equatable)
    function "=="(a: List(T: Equatable),
                  b: List(T: Equatable)) return Boolean
        require none
        ensure  none
    function "<>"(a: List(T: Equatable),
                  b: List(T: Equatable)) return Boolean
        require none
        ensure  none

    # Iteration
    function iterator(s: List(T))
        return ListIterator(T)
        require none
        ensure  none

end List
```

<!-- R-17-LIST-1, robust, E_UNPROVEN -->
`[]` requires its index in `1..count(s)`: an index out of range would
be an `IndexOutOfRange`, a logic panic, so an unproven index is
rejected with `E_UNPROVEN` (R-00-VERIFY-4). An index of type
`Position(s)` needs no proof (R-02-POS-5); a plain integer index is
proven from intervals — literals, declared ranges, a length known the
same way — and the `E_UNPROVEN` hint names `s'range`,
`Position(s)'try(n)` and `get`. `get` returns `NONE` instead and takes
any index.

<!-- R-17-LIST-2, robust, E_UNPROVEN -->
`first` and `last` have `require count(s) >= 1`: a call whose list is
not proven non-empty is rejected with `E_UNPROVEN`; the require is
checked at run time while proof is optional, a violation panics `AssertError` (`Precondition`, R-11-ENSURE-5).

<!-- R-17-LIST-3, normal -->
`insert(s, i, e)` places `e` before the element at 1-based position `i`
(R-00-INDEX-1): the new element becomes position `i` and every element
from the old position `i` onward shifts up one. `i` is a position of `s`,
in `1..count(s)` — a `Position(s)` needs no proof, an integer is proven or
`E_UNPROVEN` (an `IndexOutOfRange`, a logic panic); inserting at the end
is `append`. The index arguments of `insert`, `remove`, and
`get`, and the 1-based position returned by `index_of`, all follow the
position convention of R-00-INDEX-1.

<!-- R-17-LIST-12, normal -->
`first_position(s)` and `last_position(s)` return the positions `1` and
`count(s)` of `s` as `@Position(s)`, and `NONE` for an empty list;
`index_of(s, e)` returns the first position holding an element equal to
`e` as `@Position(s)`, or `NONE` (R-02-POS-3). At a call on a variable
`ys` the result is a `@Position(ys)`; on any other expression it widens
to `@Integral` (R-11-POSPARAM-1).

<!-- R-17-LIST-4, robust, E_UNPROVEN -->
`remove` requires its index in `1..count(s)` (`IndexOutOfRange`, a
logic panic): unproven, `E_UNPROVEN`.

<!-- R-17-LIST-5, normal -->
`==` on two Lists is decided in this order: Lists of different count
are unequal, and no element is read; Lists of the same count are equal
when every pair of elements at the same index is equal by the element
type's own `==`, and unequal otherwise. Two empty Lists are equal, and
an empty List is unequal to every non-empty one. A List of Lists is
equal by this rule applied at each level, so the inner Lists are
compared by count and then by element. `<>` is `not (a == b)`
(R-00-SEM_EQ-2). Requires `T: Equatable`: `==` and `<>` on a List, Set or Map are
accepted when the element, member, key and value types, at every level of
nesting through Lists, Sets, Maps and union payloads, satisfy Equatable
(R-06-BUILTIN-1), and refused otherwise (`E_CONTRACT_MISSING`): an
optional `@T`, an approximate real (R-06-BUILTIN-2, R-00-SEM_EQ-2), and a
group or class that does not list Equatable are not Equatable. The compiler provides `==` and
`<>`; no Brava body is written for them (R-06-HASH-5). For Lists of
scalar elements and Lists of those Lists, comparison reads every pair
at each level of equal length. The position of a differing element does
not affect the time (R-00-INPUT-7).

<!-- R-17-LIST-6, normal -->
`a & b` on two Lists is concatenation — a fresh List of every
element of `a` followed by every element of `b`, order
preserved (equivalent to `merge`).

<!-- R-17-LIST-11, normal -->
`a & e` and `e & b` join one element at the end or the front, as
`append` and `prepend` do: `"Name:" & Tab` (R-03-CLASS-4). A quoted
literal operand that fits both forms is read as a list; the result is
the same either way.

<!-- R-17-LIST-7, normal -->
`prepend(s, e)` inserts `e` at the front: it becomes element 1 and
every existing element shifts up one position, in the returned List.

<!-- R-17-LIST-8, normal -->
`contains(s, e)` is TRUE when `e` equals some element of the list and
FALSE otherwise, by element equality (code-point equality for
`String` elements). Requires `T: Equatable`.

<!-- R-17-LIST-9, normal -->
`<` orders two Lists lexicographically over the natural order of their
elements: compare element-wise from index 1; the first unequal pair
decides; if one List is a proper prefix of the other, the shorter is
less; two equal Lists satisfy neither `a < b` nor `b < a`. The empty
List is less than every non-empty List. A List of Lists orders by this
rule at each level: the inner Lists are compared with `<`, an equal
pair passes to the next index. The compiler provides `<` (R-06-HASH-5);
no Brava body is written for it. `>`, `<=`, `>=` derive from `<`
(§0.3). Requires `T: Comparable` (code-point order for `String`
elements, R-03-CLASS-9); `<` on a List whose element is not Comparable is a compile
error (`E_CONTRACT_MISSING`).

<!-- R-17-LIST-10, normal -->
`ListIterator(T)` is the opaque iterator type returned by
`iterator`. It satisfies `Iterator(T)`: `next` yields the list's
elements in index order — element 1 first — then `none` once the list
is exhausted (§6.4.1). Each `iterator` call allocates a fresh
`ListIterator` positioned at the start; the type exposes no operations
beyond those of `Iterator(T)` and is not independently
constructible.

<!-- R-17-LIST-14, normal -->
**Growth is geometric.** A list that grows in place (R-00-MUTABLE-18,
R-17-COLL-2) reserves room in proportion to its length, so `n`
appends or `&` joins of one element to a `mutable` binding cost O(n)
in total, amortised, for every element type, `CodePoint` included
(R-03-STRING-4). Strings are built this way; the library has no
builder type.

<!-- R-17-LIST-15, normal -->
**Elements are stored contiguously, at the width of their type.** A `List`
holds its elements in index order in consecutive slots of one fixed width,
with no padding between them and no terminator. The width is the
narrowest of 1, 2 or 4 bytes that holds every value of the element type,
read as unsigned for a type with no negative value and as signed otherwise;
an element of any other type takes 8 bytes. The width follows the element
type's values, never its name: a `Byte`, a `Boolean`, an enumeration of at
most 256 members and a range within `0..255` take one byte; a glyph subset
of `CodePoint` (R-02-SUBSET-1) takes the width of its largest code, so an
`AsciiChar` (`0..127`) takes one byte; `CodePoint` itself takes four. A
`List(Byte)` of `n` elements is `n` consecutive bytes, and so is an
`Ascii` of `n` characters (R-17-ASCII-1); a `String` is four bytes per code
point. Widening a `List` of a subset to a `List` of its parent
(R-02-SUBSET-3) converts the slots to the parent's width where the two
widths differ, as one copy of the `n` elements, and keeps the same `List`
where they are equal: a `List` is never held under a type whose values need
more bits than its slots have, so no store drops bits. The footprint is a
cost rule (R-00-PERF-3), the same for every element type; it names no layout
for the wire, which is R-16-LAYOUT-7.

<!-- R-17-LIST-13, normal -->
**Length contracts.** An operation that builds a list from a list states the
length of its result in its `ensure`, and a call of it has a result of that
length at every normal return:

| Operation | `ensure` |
|---|---|
| `append(s, e)`, `prepend(s, e)`, `insert(s, i, e)` | `count(op'result) == count(s) + 1` |
| `remove(s, i)` | `count(remove'result) == count(s) - 1` |
| `merge(a, b)` | `count(merge'result) == count(a) + count(b)` |
| `clear(s)` | `count(clear'result) == 0` |
| `slice(s, a..b)` (needs `1 <= a`, `b <= count(s)`, `a <= b + 1`) | `count(slice'result) == b - a + 1` |
| `sort(s)` (stable, ascending, `T: Comparable`), `order_by`, `order_by_descending`, `then_by`, `reverse` | `count(op'result) == count(s)` |
| `Task.join_all(tasks)` (§13.2.3) | `count(join_all'result) == count(tasks)` |
| `split(text, sep)` (§3.7, §17.22.6) | `count(split'result) >= 1` |

For the prover (R-00-VERIFY-5) the result of a call has the stated length
whenever the arguments' lengths are known, in the call form and in the chain
form (`xs.order_by(key)` is `order_by(xs, key)`; `xs.from(e).order_by(e)`
binds the element name only), so `ys = sort(xs)` or `ys = prepend(xs, 0)`
with `xs: List(Small) = List(1, 2, 3)` can be indexed `ys[1]..ys[3]`, resp.
`ys[1]..ys[4]`, without a guard, and `parts[1]` needs none after `parts:
List(String) = split(text, ",")`. A `return append(s, e)` of a list variable
`s` gives the same length to the function's own `ensure` over `count(result)`
(`ensure count(result) <= count(s) + 1`). `Parse.split` has a Brava body and proves
its clause under `bravac --prove-stdlib`; the other operations are bodyless
library entries whose clause is part of their contract. The lazy filters
`where`, `take`, `skip`, `take_while`, `skip_while` and `distinct` yield a
number of elements that depends on the elements or on `n`, and state no
length: a result of one is indexed after a `count` check. The operations
with a `mutable` parameter state no length contract. The prover reads a
`count(p) == count(p'old)` clause at a call site, and cannot prove one in a
body: `p'old` starts unrelated to `p` (finding #3123).

### 17.1.2 Set

```brava
# T satisfies Equatable and Comparable (R-07-COLL-KEY-1).
class Set(T: Comparable) is Iterable, Formattable
public

    # Size
    function count(s: Set(T)) return Integral
        require none
        ensure  none
    function is_empty(s: Set(T)) return Boolean
        require none
        ensure  none

    # Membership
    function contains(s: Set(T), e: T) return Boolean
        require none
        ensure  none

    # Modification (persistent)
    function add(s: Set(T), e: T) return Set(T)
        require none
        ensure  none
    function remove(s: Set(T), e: T) return Set(T)
        require none
        ensure  none
    function merge(a: Set(T), b: Set(T))
        return Set(T)
        require none
        ensure  none
    function intersect(a: Set(T), b: Set(T))
        return Set(T)
        require none
        ensure  none
    function difference(a: Set(T), b: Set(T))
        return Set(T)
        require none
        ensure  none
    function clear(s: Set(T)) return Set(T)
        require none
        ensure  none

    # Equality
    function "=="(a: Set(T), b: Set(T)) return Boolean
        require none
        ensure  none
    function "<>"(a: Set(T), b: Set(T)) return Boolean
        require none
        ensure  none

    # Iteration: yields elements in ascending order. Backing store
    # is dense bitset (small discrete) or B-tree (general).
    function iterator(s: Set(T)) return SetIterator(T)
        require none
        ensure  none

    # Key-range slice: all elements e where lo <= e <= hi, eager
    # (R-09-IDX-12); O(log n + k) for B-tree, O(k) for bitset.
    function slice(s: Set(T: Comparable), lo: T, hi: T)
        return Set(T)
        require none
        ensure  none

end Set
```

<!-- R-17-SET-1, normal -->
`add` of an existing element has no effect (no panic, no
duplicate).

<!-- R-17-SET-2, normal -->
`remove` of a non-existent element returns the set unchanged (no
panic): the element is absent afterwards either way. This is the one
permitted silent case, and it is stated here deliberately.

<!-- R-17-SET-3, normal -->
Iteration is in ascending order (R-07-COLL-4); it depends only on the
contents, never on insertion history. `merge`, `intersect` and
`difference` return sets, so their results iterate ascending too.

<!-- R-17-SET-4, normal -->
`merge` is union. `difference(a, b)` returns elements in
`a` not in `b`.

<!-- R-17-SET-5, normal -->
Equality is set equality: two Sets are equal when they have the same
count and every element of one is a member of the other, whatever order
the elements were added in (iteration order depends only on the contents,
R-17-SET-3). Elements are compared by the element type's own `==`.
`<>` is `not (a == b)` (R-00-SEM_EQ-2). The compiler provides `==` and
`<>` (R-06-HASH-5). A Set has no `<`.

<!-- R-17-SET-6, normal -->
`contains(s, e)` is TRUE when `e` is a member of `s` and
FALSE otherwise.

<!-- R-17-SET-7, normal -->
`SetIterator(T)` is the opaque iterator type returned by
`iterator`. It satisfies `Iterator(T)`: `next` yields each member
of the set exactly once — in ascending order (R-17-SET-3) — then
`NONE`. Each `iterator` call allocates a fresh `SetIterator` positioned
at the start; the type exposes no operations beyond those of
`Iterator(T)` and is not independently constructible.

### 17.1.3 Map

```brava
# K satisfies Equatable and Comparable (R-07-COLL-KEY-1).
class Map(K: Comparable, V) is Iterable, Formattable
public

    # Size
    function count(c: Map(K, V)) return Integral
        require none
        ensure  none
    function is_empty(c: Map(K, V)) return Boolean
        require none
        ensure  none

    # Access
    function "[]"(c: Map(K, V), k: K) return V
        require contains_key(c, k)
        ensure  none
    # Key-range slice, eager (R-09-IDX-12)
    function slice(c: Map(K: Comparable, V), lo: K, hi: K)
        return Map(K, V)
        require none
        ensure  none
    function get(c: Map(K, V), k: K) return @V
        require none
        ensure  none
    function contains_key(c: Map(K, V), k: K)
        return Boolean
        require none
        ensure  none

    # Views (ascending key order)
    function keys(c: Map(K, V)) return List(K)
        require none
        ensure  none
    function values(c: Map(K, V))
        return List(V)
        require none
        ensure  none

    # Modification (persistent)
    function put(c: Map(K, V), k: K, v: V)
        return Map(K, V)
        require none
        ensure  none
    function remove(c: Map(K, V), k: K)
        return Map(K, V)
        require none
        ensure  none
    function take(mutable c: Map(K, V), k: K) return @V
        require none
        ensure  none
    function merge(a: Map(K, V),
                   b: Map(K, V),
                   resolve: function(K, V, V) return V panics any)
        return Map(K, V)
        require none
        ensure  none
    function clear(c: Map(K, V)) return Map(K, V)
        require none
        ensure  none

    # Equality (requires V: Equatable)
    function "=="(a: Map(K, V: Equatable),
                  b: Map(K, V: Equatable))
        return Boolean
        require none
        ensure  none
    function "<>"(a: Map(K, V: Equatable),
                  b: Map(K, V: Equatable))
        return Boolean
        require none
        ensure  none

    # Iteration: one KeyValue(K, V) per entry, ascending by key;
    # `for key, value in m` destructures each entry
    function iterator(c: Map(K, V))
        return CollectionIterator(K, V)
        require none
        ensure  none

end Map
```

<!-- R-17-MAP-1, robust, E_UNPROVEN -->
`[]` requires the key to be present (`IndexOutOfRange`, a logic panic,
R-07-COLL-3): unproven, `E_UNPROVEN`. `get` returns `NONE` instead.

<!-- R-17-MAP-2, normal -->
`put` on an existing key replaces the value. When the value type is
`Releasable`, the replaced value is released by the put (R-15-WITH-24).

<!-- R-17-MAP-3, normal -->
`remove` of a non-existent key returns the map unchanged (no panic):
the key is absent afterwards either way (as R-17-SET-2).

<!-- R-17-MAP-10, normal -->
`take(mutable m, k)` removes the entry under `k` from `m` and returns
its value, or `NONE` when `k` is absent (the map is then unchanged).
On a `Releasable` map the value moves out to the caller
(R-15-WITH-30); `remove` and `clear` release the values they drop
(R-15-WITH-27, R-15-WITH-28).

<!-- R-17-MAP-11, normal -->
**Worst case under chosen keys** (R-00-INPUT-3). `Map` and `Set` order
their keys with the key type's `<` and use no hash function, so no choice
of keys can make entries collide, and the cost of `put`, `get`,
`contains` and `remove` does not depend on which keys are inserted or in
what order (ascending, descending and random insertions cost the same).
The requirement on every representation of the two types is a worst
case of O(log n) key comparisons per operation for n entries, plus the
cost of one comparison (linear in the shorter key for a `String` key)
and, while a Map is small (below the runtime's tree threshold of 8192
pairs), a bounded move of the flat pair list. A representation that
cannot meet it for every key set (a hash table with a fixed function)
is not a conforming `Map` or `Set`. The adversary's remaining lever is
n and the key length, which the caller limits (R-00-INPUT-3).

<!-- R-17-MAP-4, normal -->
`merge(a, b, resolve = f)` holds every key of `a` and `b`; a key in
only one keeps its value, and a key in both gets `f(key, value_in_a,
value_in_b)`. The resolver is required: there is no merge that picks a
side silently. `resolve` is a function-typed parameter, so the call's
purity and panic set are the passed function's (R-00-PURITY-5). On a
`Releasable` map the values the resolver does not keep are released
(R-15-WITH-29).

```brava
function keep_newer(key: Setting, older: Text, newer: Text) return Text
    require none
    ensure  none
is
    return newer
end keep_newer

settings: Map(Setting, Text) = merge(defaults, overrides, resolve = keep_newer)
```

<!-- R-17-MAP-12, robust, E_TYPE -->
A merge of two Maps names its resolver, in every spelling: `merge(a, b,
resolve = f)`, `Collections.merge(a, b, resolve = f)` and `a.merge(b,
resolve = f)`. A Map merge without one, `merge(a, b)`, is rejected with
`E_TYPE`: a key in both maps would otherwise lose one of its two values
without the program having said which. Rebinding a
`mutable` Map, `table = merge(table, other, resolve = f)`, is a rebinding
like any other (R-00-MUTABLE-18).

<!-- R-17-MAP-5, normal -->
Iteration yields one `KeyValue(K, V)` per entry (R-17-MAP-9), in
ascending key order (R-07-COLL-4); `for key, value in m` destructures
each entry into its `key` and `value`.

<!-- R-17-MAP-6, normal -->
Equality is equality of entries: two Maps are equal when they have the
same count and, for every key of one, the other holds an equal key
(`==` on `K`; byte content for `String` keys) whose value is equal by
`V`'s own `==`; insertion order does not matter. Keys equal but not
identical (two Strings built differently with the same code points) are
the same key. Requires `V: Equatable`. `<>` is `not (a == b)`
(R-00-SEM_EQ-2). The compiler provides `==` and `<>` (R-06-HASH-5). A
Map has no `<`.

<!-- R-17-MAP-7, normal -->
`contains_key(m, k)` is TRUE when `k` is a key of `m` and FALSE
otherwise. Membership is decided by key equality (byte content for
`String` keys), independent of the associated value.

<!-- R-17-MAP-8, normal -->
`keys(m)` materialises the map's keys as a `List` in ascending order
and `values(m)` the associated values as a `List` in the same key
order; each contains exactly one entry per map entry.

<!-- R-17-MAP-9, normal -->
`CollectionIterator(K, V)` is the opaque iterator type returned
by a `Map`'s `iterator`. It satisfies `Iterator(KeyValue(K, V))`:
`next(mutable it)` returns `@KeyValue(K, V)`, yielding each entry of
the map exactly once, in ascending key order, then `NONE`. A
multi-value `for key, value in m` destructures each `KeyValue` into
its `key` and `value` fields. Each `iterator` call allocates a fresh
`CollectionIterator` positioned at the start; the type exposes no
operations beyond those of `Iterator` and is not independently
constructible.

`KeyValue(K, V)` is the group the `Collections` package declares for
one map entry. It is an ordinary parameterised group (§4.4): it binds,
copies and is constructed like any group.

```brava
group KeyValue(K, V) is
    key: K
    value: V
end KeyValue
```

```brava
mutable it: CollectionIterator(String, Score) = scores.iterator()
first: @KeyValue(String, Score) = next(mutable it)
if first?
    Io.print_line(f"{first.key} = {first.value}")
end if
```

### 17.1.4 PriorityQueue

```brava
class PriorityQueue(T: Comparable)
public

    # Construction
    function priority_queue() return PriorityQueue(T)
        require none
        ensure  none

    # Size
    function count(q: PriorityQueue(T)) return Integral
        require none
        ensure  none
    function is_empty(q: PriorityQueue(T)) return Boolean
        require none
        ensure  none

    # Inspection
    function peek(q: PriorityQueue(T)) return T
        require count(q) >= 1
        ensure  none

    # Modification
    function enqueue(q: PriorityQueue(T), e: T)
        return PriorityQueue(T)
        require none
        ensure  none
    # Loan (§0.3.1 rule 7): returns the minimum, leaves q without it
    function dequeue(mutable q: PriorityQueue(T)) return T
        require count(q) >= 1
        ensure  none

end PriorityQueue
```

<!-- R-17-PQ-1, normal -->
`PriorityQueue` is a min-priority queue backed by a binary
heap. `enqueue` has the single value-returning form of every
collection operation (R-17-COLL-2). `dequeue` both returns an
element and changes the queue, so it is a loan, like
`Iterator.next` (§6.4.1): the queue must be a `mutable` binding
(R-00-MUTABLE-5).

<!-- R-17-PQ-2, robust, E_UNPROVEN -->
`peek` has `require count(q) > 0`: the caller proves the queue
non-empty, and an unproven call is rejected with `E_UNPROVEN`
(R-00-VERIFY-4). While proof is optional the require is checked at run
time and a violation panics `AssertError` (`Precondition`,
R-11-ENSURE-5). It returns the minimum element without removing it.

<!-- R-17-PQ-3, robust, E_UNPROVEN -->
`dequeue` has `require count(q) > 0`, proven by the caller like
`peek`'s (R-17-PQ-2; unproven, `E_UNPROVEN`; checked at run time while
proof is optional, `AssertError`). It removes and returns the minimum
element.

<!-- R-17-PQ-4, normal -->
`enqueue` and `dequeue` are O(log n). `peek` is O(1).

<!-- R-17-PQ-6, normal -->
Elements of equal priority (neither `a < b` nor `b < a`) dequeue in
FIFO order: the one enqueued first comes out first. `peek` and
`dequeue` are therefore determined by the contents and their enqueue
order, never by the heap layout.

<!-- R-17-PQ-5, normal -->
`PriorityQueue` is ordinary Brava in `Collections`
(`collections_priority_queue.brava`): a class whose private fields are
the heap, a `List(T)` kept in heap order (slot `i`'s children are `2i`
and `2i + 1`), and the enqueue ticket of each element, which breaks ties
in FIFO order (R-17-PQ-6). `enqueue` sifts the new element up, `dequeue`
moves the last element to the root and sifts it down; both compare with
the element's `<`.

### 17.1.5 Bounded collections

<!-- R-17-BOUNDED-1, normal -->
**Distinct bounded types.** `Collections` provides, for certified and
allocation-free use, five bounded types whose capacity is
part of the type:

| Bounded type | Counterpart | Capacity counts |
|---|---|---|
| `BoundedList(T, Capacity)` | `List(T)` | elements |
| `BoundedSet(T, Capacity)` | `Set(T)` | elements |
| `BoundedMap(K, V, Capacity)` | `Map(K, V)` | key-value pairs |
| `BoundedPriorityQueue(T, Capacity)` | `PriorityQueue(T)` | elements |
| `BoundedString(Capacity)` | `String` | code points (`Core`'s name for `BoundedList(CodePoint, Capacity)`, R-03-STRING-4) |

`Capacity` is a static positive integer expression (a literal or named
number) no greater than `MAX_LENGTH`. Like every parameterised type, a
bounded type is used through a named declaration (R-02-NO_ANON-1):

```brava
use Collections
SAMPLES = 256                       # named number
type SampleBuffer is BoundedList(Sample, SAMPLES)
type StationName  is BoundedString(32)
```

<!-- R-17-BOUNDED-2, normal -->
**Same values, fixed storage.** A bounded type has the operations,
literals, iteration order, equality and ordering of its counterpart
(§7.8, §17.1.1–§17.1.4); its `count()` lies in `0..Capacity`,
which the prover knows (R-00-VERIFY-5), and a `for` over it runs at
most `Capacity` times (R-10-INVARIANT-1). Its storage is part of the
value, sized for `Capacity`, so creating, copying, rebinding and growing a
bounded value up to the frame limit never allocates (R-14-NOALLOC-3) — the
value may be held in a frame or a group. The frame limit is the storage a
frame or group can hold: this compiler's is 4096 words of element storage
(`Capacity` words for a list, set or string, `2 * Capacity` for a map,
`5 * Capacity` for a priority queue: each element's slot and its four-word
entry), about 32 KB. A bounded value above the limit is held on the
heap: it works everywhere, and the certified no-allocation profile rejects
creating one in the steady state with `E_ALLOCATION_IN_STEADY_STATE`
(R-14-NOALLOC-3), naming the capacity and the limit. Steady-state storage
beyond the limit is built at start-up and handed in as a parameter
(R-14-NOALLOC-2). A `BoundedPriorityQueue` local is one block in the frame
holding the queue, its heap and each element with its enqueue ticket, so
`priority_queue()`, `enqueue`, `dequeue`, `peek`, `count` and `is_empty` on
it never allocate: `enqueue` and `dequeue` sift inside the block, in the
order of R-17-PQ-6, and `enqueue` past the capacity is the growth obligation
of R-17-BOUNDED-3 (`RangeOverflow` at run time while proof is optional). The
local has that form when it holds a signed integer, code point or real
element, is initialised and reassigned by `priority_queue()` and
`q = enqueue(q, e)` only, is taken by `dequeue(mutable q)` and is otherwise
only read by `peek`, `count` and `is_empty`. Every other use (copying it,
passing it to a function, returning it, a field, a nested-function or `spawn`
capture), a queue of any other element type, and a queue handed in as a
parameter is the heap `PriorityQueue` instance: it works everywhere, and the
profile rejects creating one in the steady state, and `enqueue` or `dequeue`
on one, with `E_ALLOCATION_IN_STEADY_STATE`; the steady state reads a queue
handed in from start-up with `peek`, `count` and `is_empty`. Two further kinds
of bounded local are held on the heap, and the profile rejects creating each
in the steady state: a bounded local passed as a `from` argument; and a
`BoundedSet` or `BoundedMap` local that is also a
subscript-store target, a compound-assignment target, an operand of `&`, a
destructure target, a `mutable` argument or captured by a nested function. A function that returns a bounded List, Set, Map or String writes the
result into its caller's storage (a result slot), and a call result is held in a block of the caller's frame, so
the steady state calls such a function, passes its result on and returns it without taking a value from the
Store. A function that is nested, generic or contains a nested function has no result slot: its bounded result
is a heap value, and the profile rejects the function with `E_ALLOCATION_IN_STEADY_STATE`. A bounded value
held in a group field is read, copied into a local and updated in place the same way, and `sort` of a bounded
List works on its own storage at any length. The
remaining representation choices of this compiler (an element type that holds
heap data, a generator body, a generic instance) are not judged by that scan; a
bounded local there may use the heap without a diagnostic, which is the
documented bound of the check. A bounded type is a distinct type from its
counterpart and from a bounded type of another capacity; `to_list`,
`to_set`, `to_map` and `to_string` give the unbounded counterpart (and
allocate).

<!-- R-17-BOUNDED-3, robust, E_UNPROVEN -->
**Overflow is a proof obligation.** Every operation that grows a
bounded value (`append`, `insert`, `add`, `put`, `enqueue`, `&`,
building from a literal or a pipeline) requires that the result fit:
`require count(s) < Capacity` for a one-element growth, and the corresponding
bound for a bulk one. It is proven at the call site like any
`require` (R-00-VERIFY-4); an unproven growth is rejected with
`E_UNPROVEN`, never a run-time `AllocationFailure`. A `put` that
replaces an existing key does not grow.

<!-- R-17-BOUNDED-4, normal -->
**Layouts and the certified profile use them.** A layout's `encode` is
total over types whose collections are bounded (R-16-LAYOUT-6), and
the default layout of a bounded type encodes its count in the minimal
width for `Capacity` (R-16-LAYOUT-7). Steady-state code of the no-allocation
profile uses bounded types in place of growth (R-14-NOALLOC-5). They
are ordinary types and may be used in any program.
