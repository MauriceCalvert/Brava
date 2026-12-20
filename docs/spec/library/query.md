## 17.2 Query

LINQ-style operations on any Iterable type. Every function below is a
regular library function. UFCS (§0.4) provides dot-chain syntax; the
implicit element access rule (§9.6.2) allows bare field names and
expressions in function-typed parameters.

```brava
package Query is

    use Collections
public

    # Filtering
    function where(s: List(T),
                   predicate: function(T) return Boolean panics any)
        return List(T)
        require none
        ensure  none
    function distinct(s: List(T: Equatable))
        return List(T)
        require none
        ensure  none
    function distinct_by(s: List(T),
                         key: function(T) return K: Equatable panics any)
        return List(T)
        require none
        ensure  none

    # Selection by positions / keys, lazy, in index order;
    # every position or key must be proven in range
    # (R-09-IDX-13, R-09-IDX-9).
    function at(s: List(T), positions: Iterable(Integral))
        return Iterable(T)
        require none
        ensure  none
    function at(m: Map(K, V), keys: Iterable(K))
        return Iterable(V)
        require none
        ensure  none

    # Set operations on sequences (T: Equatable)
    function union(a: List(T: Equatable), b: List(T))
        return List(T)
        require none
        ensure  none
    function intersect(a: List(T: Equatable), b: List(T))
        return List(T)
        require none
        ensure  none
    function difference(a: List(T: Equatable), b: List(T))
        return List(T)
        require none
        ensure  none

    # Projection
    function select(s: List(T),
                    projection: function(T) return R panics any)
        return List(R)
        require none
        ensure  none
    function flat_map(s: List(T),
                      projection: function(T) return List(R) panics any)
        return List(R)
        require none
        ensure  none

    # Ordering
    function order_by(s: List(T),
                      key: function(T) return K: Comparable panics any)
        return List(T)
        require none
        ensure  count(order_by'result) == count(s)
    function order_by_descending(s: List(T),
                                 key: function(T) return K: Comparable panics any)
        return List(T)
        require none
        ensure  count(order_by_descending'result) == count(s)
    function then_by(s: List(T),
                     key: function(T) return K: Comparable panics any)
        return List(T)
        require none
        ensure  count(then_by'result) == count(s)
    function reverse(s: List(T)) return List(T)
        require none
        ensure  count(reverse'result) == count(s)

    # Aggregation
    function count(s: List(T)) return Integral
        require none
        ensure  none
    # sum: one signature per kind of N (R-17-QUERY-32). An integer
    # projection sums exactly into the Integral courier; a real one
    # (a `digits` or a `delta` type) returns N.
    function sum(s: List(T),
                 field: function(T) return N: Discrete panics any)
        return Integral
        require none
        ensure  none
    function sum(s: List(T),
                 field: function(T) return N: Approximate panics any)
        return N
        require none
        ensure  none
    function sum(s: List(T),
                 field: function(T) return N: Exact panics any)
        return N
        require none
        ensure  none
    # average: real N only (R-17-QUERY-5)
    function average(s: List(T),
                     field: function(T) return N: Approximate panics any)
        return N
        require count(s) >= 1
        ensure  none
    function average(s: List(T),
                     field: function(T) return N: Exact panics any)
        return N
        require count(s) >= 1
        ensure  none
    function min(s: List(T: Comparable)) return T
        require count(s) >= 1
        ensure  none
    function max(s: List(T: Comparable)) return T
        require count(s) >= 1
        ensure  none
    function min_by(s: List(T),
                    key: function(T) return K: Comparable panics any) return T
        require count(s) >= 1
        ensure  none
    function max_by(s: List(T),
                    key: function(T) return K: Comparable panics any) return T
        require count(s) >= 1
        ensure  none
    function reduce(s: List(T),
                    initial: R,
                    accumulator: function(R, T) return R panics any)
        return R
        require none
        ensure  none

    # Testing
    function any(s: List(T),
                 predicate: function(T) return Boolean panics any)
        return Boolean
        require none
        ensure  none
    function all(s: List(T),
                 predicate: function(T) return Boolean panics any)
        return Boolean
        require none
        ensure  none
    function contains(s: List(T: Equatable), value: T)
        return Boolean
        require none
        ensure  none

    # Extraction
    function first(s: List(T)) return T
        require count(s) >= 1
        ensure  none
    function first_or(s: List(T)) return @T
        require none
        ensure  none
    function first_or(s: List(T), default: T) return T
        require none
        ensure  none
    function first_or(s: List(T),
                      predicate: function(T) return Boolean panics any)
        return @T
        require none
        ensure  none
    function last(s: List(T)) return T
        require count(s) >= 1
        ensure  none
    function last_or(s: List(T)) return @T
        require none
        ensure  none
    function last_or(s: List(T), default: T) return T
        require none
        ensure  none
    function single(s: List(T)) return T
        require count(s) == 1
        ensure  none
    function single_or(s: List(T)) return @T
        require count(s) <= 1
        ensure  none
    function skip(s: List(T), n: Integral) return List(T)
        require none
        ensure  none
    function take(s: List(T), n: Integral) return List(T)
        require none
        ensure  none
    function take_while(s: List(T),
                        predicate: function(T) return Boolean panics any)
        return List(T)
        require none
        ensure  none
    function skip_while(s: List(T),
                        predicate: function(T) return Boolean panics any)
        return List(T)
        require none
        ensure  none
    function chunk(s: List(T), size: Integral)
        return List(List(T))
        require size >= 1
        ensure  none

    # Grouping
    function group_by(s: List(T),
                      key: function(T) return K: Equatable panics any)
        return Map(K, List(T))
        require none
        ensure  none

    # Joining
    function zip(a: List(T), b: List(U)) yield T, U
        require none
        ensure  none

    # Positional iteration (R-17-QUERY-34..36)
    function indexed(s: List(T)) yield Integral, T
        require none
        ensure  none
    function pairs(s: List(T)) yield T, T
        require none
        ensure  none
    function windows(s: List(T), size: Integral) yield List(T)
        require size >= 1
        ensure  none

    # Conversion
    function to_set(s: List(T: Comparable)) return Set(T)   # T a key type
        require none
        ensure  none
    function to_collection(s: List(T),
                           key: function(T) return K: Equatable panics any,
                           value: function(T) return V panics any)
        return Map(K, V)
        require none
        ensure  none

    # Materialisation
    function to_list(s: List(T)) return List(T)
        require none
        ensure  none

end Query
```

<!-- R-17-QUERY-1, normal -->
All operations are lazy except aggregations and
conversions, which consume the entire sequence.

<!-- R-17-QUERY-7, normal -->
- `to_list` forces evaluation and returns a concrete `List`
  backed by an array. The result may be iterated, indexed, and queried
  any number of times. On a pipeline that is already concrete, it
  returns a copy.
<!-- R-17-QUERY-3, robust, E_UNPROVEN -->
`first` and `last` have `require count(s) >= 1`: unproven,
`E_UNPROVEN`; checked at run time while proof is optional, a violation panics `AssertError` (`Precondition`, R-11-ENSURE-5). `first_or`
and `last_or` without a default return `NONE`; with a
default return the default when empty; the predicate form of
`first_or` returns `NONE` when no element matches.

<!-- R-17-QUERY-4, robust, E_UNPROVEN -->
`single` has `require count(s) == 1`: unproven, `E_UNPROVEN`; checked at run time while proof is optional, a violation panics `AssertError` (`Precondition`, R-11-ENSURE-5).
`single_or` has `require count(s) <= 1`: unproven, `E_UNPROVEN`; checked at run time while proof is optional, a violation panics `AssertError` (`Precondition`, R-11-ENSURE-5).
It returns `NONE` when `s` is empty and the element when `s` has
exactly one. To take the single element that satisfies a predicate,
filter first: `xs.where(p).single_or()`.

<!-- R-17-QUERY-5, robust, E_UNPROVEN -->
`average` has `require count(s) >= 1`: unproven, `E_UNPROVEN`; checked at run time while proof is optional, a violation panics `AssertError` (`Precondition`, R-11-ENSURE-5).
`average` exists for a real projection only (a `digits` or a `delta` type): it divides, and `/` on integer operands is `E_NEQ_OPERATOR` (R-02-ARITH). `average` of an integer projection, in its function form or its chain form, is rejected with `E_CONTRACT_MISSING` (R-07-PARAM-3); a caller who wants an integer mean writes the division with `Math.quotient`.

The mean of a `delta` projection is rounded half to even to the projection's step, in the function form and the chain form alike (`0.015` gives `0.02`, `0.025` gives `0.02`, `-0.015` gives `-0.02`); `average` names that mode itself because it divides, which R-02-DELTA-3 otherwise requires a caller to write.

<!-- R-17-QUERY-33, boundary -->
`sum` of an empty sequence is `0`, the additive identity: `0` for an
integer projection, `0.0` for a real one. It never panics.
The result is bound like any value, so for an integer `sum` whose
binding range excludes zero, or a real `N` whose range excludes zero, the
empty case is the ordinary range obligation of that binding
(R-00-VERIFY-4).

<!-- R-17-QUERY-6, robust, E_UNPROVEN -->
`min_by` / `max_by` select the element with the
minimum/maximum projected key. They, and `min` / `max`, have
`require count(s) >= 1`: unproven, `E_UNPROVEN`; checked at run time while proof is optional, a violation panics `AssertError` (`Precondition`, R-11-ENSURE-5).

<!-- R-17-QUERY-32, normal -->
**Reductions carry a computed result range.** `sum` has one signature per
kind of `N` (the listing above): an integer projection (`N: Discrete`)
returns `Integral`; a real projection (`N: Approximate`, a `digits` type,
or `N: Exact`, a `delta` type) returns `N`. The overload is chosen by the
result type of the function passed as `field`; a function whose result
satisfies none of the contracts of the overloads is rejected with
`E_CONTRACT_MISSING` (R-07-PARAM-3).

For the prover (R-00-VERIFY-5), with `BOUND` the length bound of the
source (the least `n` of a `require count(s) <= n` clause of the calling
function when the source is a parameter that function cannot rebind, else
`MAX_LENGTH`, R-07-COLL-6), `count` lies in `0..BOUND`, and `sum` of an
integer projection with range `lo..hi` lies in
`BOUND * min(lo, 0) .. BOUND * max(hi, 0)` (the empty sum, `0`, included,
R-17-QUERY-33). An integer `sum` is exact and, like `count`, returns an
`Integral` that binding commits to a named range (R-02-COUNT-5): a caller
with `require count(s) <= BOUND` whose binding range contains that
interval proves, one that does not is rejected with `E_UNPROVEN` at the
binding. The range is derived, not assumed: the instance of `sum` for
the call is proven with the require `count(s) <= BOUND` (an obligation
of the call that the caller's own require discharges) and the ensure of
that range, which its accumulation proves by the trip-count rule
(R-10-INVARIANT-1). A `sum` whose range does not fit the library's
128-bit accumulator (a projection of 128-bit range, summed past
`BOUND` elements) is rejected with `E_UNPROVEN` at the call. A real `sum`
returns `N`, and its intermediates are subject to the float ceiling
(R-02-FLOAT-CEILING).

The chain form is the function form: `items.sum(it)`, `items.sum(it.f)` and
`items.from(e).where(..).sum(it.f)` of an integer projection are the call of
the same instance of `sum`, at the element type and the projection's type, so
they carry the same range, with `BOUND` read from the receiver by the same
rule (a parameter with `require count(items) <= n`, else `MAX_LENGTH`).

<!-- R-17-QUERY-8, normal -->
- `take_while` yields elements from the start while the predicate holds;
  stops at the first failing element. `skip_while` mirrors this.
<!-- R-17-QUERY-9, boundary -->
- `chunk` splits the sequence into fixed-size groups. The final chunk
  may be shorter. It has `require size >= 1`.
<!-- R-17-QUERY-10, normal -->
- `distinct_by` keeps the first element for each distinct projected key.
<!-- R-17-QUERY-11, normal -->
- `union`, `intersect`, `difference` on sequences return a new sequence
  (not a set) preserving left-to-right ordering of the first operand.
<!-- R-17-QUERY-12, boundary -->
- `zip` stops at the shorter sequence.
<!-- R-17-QUERY-13, structural -->
- `order_by` is stable: equal elements preserve their original order.
  This means multiple `order_by` calls compose predictably (as in Python):
  sort by secondary key first, then primary key. However, `then_by` is
  preferred for multi-field sorting — it reads in natural priority order
  and the compiler can fuse it into a single sort pass.
- `order_by_descending` sorts by the key in descending order and is likewise
  stable: the comparison is inverted (not the output reversed), so equal
  elements keep their original order rather than being flipped.
<!-- R-17-QUERY-14, normal -->
- `then_by` refines an existing sort with a secondary key. It is only
  meaningful after `order_by` (or another `then_by`). The compiler may
  fuse `order_by` and `then_by` into a single sort with a composite key.
<!-- R-17-QUERY-15, normal -->
- `reduce` folds left-to-right.

The remaining rules give each core combinator its happy-path
semantics, grouped as in the signature block above.

<!-- R-17-QUERY-16, normal -->
- `where` returns the elements for which the predicate holds, in their
  original order.
<!-- R-17-QUERY-18, normal -->
- `distinct` returns the elements with duplicates removed, keeping the
  first occurrence of each value. The element type must satisfy
  `Equatable`.
<!-- R-17-QUERY-17, normal -->
- `select` applies the projection to each element, preserving order and
  element count; the result element type is the projection's return
  type.
<!-- R-17-QUERY-19, normal -->
- `flat_map` applies the projection — which yields a sequence — to each
  element and concatenates the results in element order.
<!-- R-17-QUERY-20, normal -->
- `reverse` returns the elements in reverse order.
<!-- R-17-QUERY-21, normal -->
- `count` returns the number of elements in the sequence; as an
  aggregation it consumes the whole sequence.
<!-- R-17-QUERY-22, normal -->
- `min` returns the smallest element. The element type must satisfy
  `Comparable`.
<!-- R-17-QUERY-23, normal -->
- `max` returns the largest element. The element type must satisfy
  `Comparable`.
<!-- R-17-QUERY-24, normal -->
- `any` returns `true` if and only if at least one element satisfies the
  predicate.
<!-- R-17-QUERY-25, normal -->
- `all` returns `true` if and only if every element satisfies the
  predicate.
<!-- R-17-QUERY-26, normal -->
- `contains` returns `true` if and only if some element equals the given
  value. The element type must satisfy `Equatable`.
<!-- R-17-QUERY-27, normal -->
- `skip(n)` returns the sequence with its first `n` elements dropped;
  a sequence shorter than `n` yields the empty sequence.
<!-- R-17-QUERY-28, normal -->
- `take(n)` returns at most the first `n` elements, in order.
<!-- R-17-QUERY-29, normal -->
- `group_by` partitions the elements by projected key, returning a `Map`
  from each key to the `List` of elements carrying it, in first-seen
  order. The key type must satisfy `Equatable`.
<!-- R-17-QUERY-30, normal -->
- `to_set` collects the elements into a `Set`, discarding duplicates.
  The element type must satisfy `Equatable`.
<!-- R-17-QUERY-31, normal -->
- `to_collection` builds a `Map` from each element via the key and value
  projections; on a key conflict the later element wins.
<!-- R-17-QUERY-34, normal -->
- `indexed(s)` yields each position of `s` with its element, in order:
  `for i, item in indexed(names)` binds `i` as an `Integral` (never a
  `Position` of the live variable, which the loop body may rebind) and `item` the element at `i` of the walked value.
  The analysis knows `i` by its declared type only, so `names[i]` in the
  body is an ordinary integer subscript and needs its own proof (read
  `item`, or iterate `names'range`, when a `Position` is wanted). It is a multi-value yield
  (R-11-YIELD-2), like `zip`.
<!-- R-17-QUERY-35, normal -->
- `pairs(s)` yields each adjacent pair `s[k], s[k + 1]` for `k` from `1`
  to `count(s) - 1`, in order; a list of fewer than two elements yields
  nothing. `for previous, current in pairs(prices)` compares neighbours
  without an index.
<!-- R-17-QUERY-36, robust, E_UNPROVEN -->
- `windows(s, size)` yields each run of `size` consecutive elements as
  a `List(T)`, from the run starting at position `1` to the one ending
  at `count(s)`; a list shorter than `size` yields nothing. `size >= 1`
  is a `require` (an unproven one is `E_UNPROVEN`).
