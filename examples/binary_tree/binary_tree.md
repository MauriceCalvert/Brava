# binary_tree.brava — AVL-Balanced Persistent Binary Search Tree

## What this example is

A complete AVL-balanced binary search tree implementation written entirely in brava, with no compiler support and no `is external` functions. The only runtime-provided primitives used are `@T` (references) and the `Comparable` constraint.

The tree supports insert, remove, contains, min, max, in-order iteration, and formatting. Operations are persistent: each returns a new tree that shares every unchanged subtree with the old one.


## Why this example exists

To demonstrate that non-trivial data structures can be written in brava without special language support. The tree is persistent: insert and remove return new trees, sharing unchanged subtrees with the original via path-copying. Rotations are just different `Node` constructions, not pointer rewiring — persistent style suits AVL naturally.

Path-copying keeps bulk construction efficient: 1000 sorted insertions in O(n log n), not O(n^2), each insert copying one root-to-leaf path.


## Structure

The example is a directory: `binary_tree.brava` (program: `main` and the checks), `manifest.brava`, and the package `BinaryTree/binary_tree.brava`. The entire implementation is a single parameterised class `Tree(T: Comparable)` inside the `BinaryTree` package. Internally:

| Component | Purpose |
|-----------|---------|
| `Node` group (private) | Stores value, left/right `@Node` refs, subtree height |
| Private constructor | `Tree(root_value: @Node)`, used by every operation |
| Public API | `tree()`, `insert`, `remove`, `contains`, `min`, `max`, `iterator`, `format` |
| AVL machinery | `height`, `make_node`, `rotate_left`, `rotate_right`, `rebalance` |
| Recursive helpers | `search`, `insert_at`, `remove_at`, `traverse`, `count_at`, `find_min`, `find_max` |


## brava features demonstrated

### Parameterised class with type constraint (S6.4)

`Tree(T: Comparable)` — the tree works with any type that satisfies `Comparable`. Type parameters are single capital letters. `Comparable` does not extend `Equatable` (approximate reals are ordered but have no `==`), so the tree derives equality from the ordering: an element is found when neither `e < v` nor `v < e`. `format` and `to_string` additionally need Formattable elements and say so on their own parameter: `t: Tree(T: Formattable)`.

### Recursive structure via @Node references (S8)

Nodes store `left: @Node` and `right: @Node`. The `@` reference type allows recursive self-reference. `NONE` represents empty subtrees. The `?` operator tests presence.

### Implicit T to @T promotion

When `make_node` returns a `Node`, it can be stored directly in an `@Node` field — no wrapper function needed. The compiler handles the promotion.

### Persistent operations, structural sharing (§0.3.1)

```
function insert(t: Tree(T), e: T) return Tree(T)

t2: Tree(Score) = insert(t, Score(5))          # persistent: t unchanged
working: Tree(Score) = tree()
working = insert(working, Score(5))            # rebinding a plain local
```

Mutation is rebinding, and there are no paired persistent/mutating overloads. `insert` returns a tree that shares the untouched subtrees of `t`, so it *retains* its argument; a `mutable` binding, whose rebindings are guaranteed in place because it is its value's sole holder, may be passed only as a read-only borrow, never to a parameter that retains (R-00-MUTABLE-21, `E_MUTABLE_ESCAPE`). The bulk build therefore rebinds a plain local, and sharing is what makes it cheap: each insert allocates one path of O(log n) nodes and keeps the rest.

### Yield from for recursive traversal (S7.6)

```
function traverse(n: @Node) yield T is
    if n?
        yield from traverse(n.left)
        yield n.value
        yield from traverse(n.right)
    end if
end traverse
```

The compiler generates the iterator state machine from `yield`. No separate iterator class needed. In-order traversal is three lines. The class's `iterator` delegates to it, so `for v in t` walks the tree in sorted order.

### Statement-only `if`

`if` is a statement, never an expression, and there is no ternary operator. `make_node` computes the larger child height with a local: `max_h: Height = right_h`, then `if left_h >= right_h` / `max_h = left_h`.

### Unsigned-only balance checking

AVL balance is tested with unsigned comparisons only (`left_h > right_h + 1`), avoiding signed arithmetic and underflow on the `Height` range (0..999_999). No signed balance factor needed.


## AVL balancing

The four rotation cases (LL, RR, LR, RL) are detected and resolved in a single `rebalance` function called on the way back up from every insert and remove. Every node in the tree is built through `make_node`, ensuring the height field is always correct.

```
       n            l                n              r
      / \          / \              / \            / \
     l   C   =>  A    n            A   r    =>   n    C
    / \              / \              / \        / \
   A   B            B   C           B   C      A   B
   (right rotation)                 (left rotation)
```

For LR and RL cases, a double rotation is applied: rotate the child first, then rotate the node.


## Expected output

```
=== AVL Binary Tree ===

Build a tree by inserting 5, 3, 7, 1, 4, 9, 2:
  PASS  count       : 7
  PASS  min         : 1
  PASS  max         : 9
  PASS  contains 3? : TRUE
  PASS  contains 4? : TRUE
  PASS  contains 6? : FALSE
  PASS  contains 99?: FALSE

In-order traversal: 1 2 3 4 5 7 9 

Remove 3 and 1 (persistent — original is untouched):
  PASS  original count       : 7
  PASS  removed-2 count      : 5
  PASS  removed-2 has 3?     : FALSE
  PASS  removed-2 has 5?     : TRUE
  PASS  removed-2 min        : 2

Re-insert 5 (already present — no duplicate):
  PASS  after re-insert 5: 5

Bulk-build a tree of 1..20 via 20 successive inserts:
  PASS  bulk count: 20
  PASS  bulk min  : 1
  PASS  bulk max  : 20
  PASS  bulk has 1? : TRUE
  PASS  bulk has 10?: TRUE
  PASS  bulk has 20?: TRUE
  PASS  bulk has 0? : FALSE
  PASS  bulk has 21?: FALSE
```
