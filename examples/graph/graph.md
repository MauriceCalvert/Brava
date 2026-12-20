# graph.brava — Self-Referential Mutable Structures

## What this example is

Three data structures that are traditionally considered impossible without pointers: a weighted directed graph (with BFS, DFS, and Dijkstra), a doubly-linked list with O(1) insert and remove, and a tree with parent pointers and subtree reparenting. All implemented using integer IDs and `Map(Id, Node)` lookup tables.


## Why this example exists

The concern: brava's `@references` are immutable, so updating a node in a graph means creating a new node — but every edge pointing to that node still holds a reference to the OLD node. You'd have to update every edge, then every node holding those edges, and so on. Turtles all the way down.

The solution: don't store pointers. Store integer IDs. Keep all nodes in a central `Map(Id, Node)`. Updating a node is one `put` operation. Every edge still holds the same ID. On next lookup, the edge sees the updated node. No cascade.

This is the arena/slotmap pattern from Rust, the Entity Component System pattern from game engines, and how relational databases work. The trade-off is one map lookup per edge traversal (~50-100 ns) instead of a direct pointer dereference — negligible for most applications.


## Structure

The example is a directory: `graph.brava` (program: `main`), `manifest.brava`, and one directory per package.

| Section | Name | Pure? | Purpose |
|---------|------|-------|---------|
| 1 | `Graph` (`Graph/graph.brava`) | Yes (package) | Weighted directed graph: add/remove nodes and edges |
| 2 | `GraphAlgorithms` (`GraphAlgorithms/graph_algorithms.brava`) | Yes (package) | BFS, DFS, Dijkstra — all pure with mutable local working sets |
| 3 | `DoublyLinked` (`DoublyLinked/doubly_linked.brava`) | Yes (package) | Doubly-linked list with O(1) insert/remove |
| 4 | `ParentTree` (`ParentTree/parent_tree.brava`) | Yes (package) | Tree with parent pointers, subtree reparenting |
| 5 | `main` | No (prints) | Demo: graph with shortest path, DLL operations, tree moves |


## brava features demonstrated

### ID + Map pattern

Every data structure uses the same pattern:

```
type NodeId is 0..999_999
group Node is
    id: NodeId
    value: String
    edges: List(Edge)    # edges hold IDs, not pointers
end Node
class GraphState is
    ...
private
    nodes: Map(NodeId, Node)
    next_id: NodeId
end GraphState
```

Updating a node: `put(g.nodes, id, new_node)`. One operation. No cascade.

### Mutable parameters for in-place graph mutation (§0.3.1)

`add_node`, `add_edge`, `set_value`, `set_weight`, `remove_node` all take `mutable g: GraphState`, and the caller lends its variable: `add_node(mutable g, "A")`. `mutable` applies to collections and classes, never to groups (value types), so the three state types — `GraphState`, `DllState`, `TreeState` — are classes. Class fields are immutable after construction; an operation rebinds the parameter to an updated copy through a template constructor (`g = GraphState(from g, put(g.nodes, id, n))`), and the `mutable` loan guarantees that rebinding happens in place. Node records are updated with group copy-with: `Node(from n, value = value)`.

Two naming consequences of one-meaning-per-name across imported packages (R-12-COLL-1): the list operations are `append_link` / `prepend_link` / `remove_link` (Collections already exports `append`, `prepend`, `remove`), and the node look-ups are `graph_node(g, id)` and `tree_node(t, id)`.

### Mutable local working sets for graph algorithms

BFS, DFS, and Dijkstra use mutable locals for their working data:

```
mutable visited: Set(NodeId) = Set()
mutable queue: List(NodeId) = List()
mutable dist: Map(NodeId, EdgeWeight) = Map()
mutable open: PriorityQueue(Frontier) = priority_queue()
```

The algorithms are pure: immutable graph in, result out. Only the internal working memory is mutable. Updates are rebindings (`visited = add(visited, n)`, `queue = remove(queue, 1)`), guaranteed in place on these `mutable` bindings; the priority queue is the standard library's min-heap (`open = enqueue(open, entry)`; `dequeue(mutable open)` takes the least), ordered by a `Frontier` group that is `Comparable(distance, node)`.

### O(1) doubly-linked list operations

Insert and remove are three `put` operations each: update the new/removed node, update its predecessor, update its successor. No pointer rewiring — just ID lookups and value replacements.

### Subtree reparenting in three operations

Moving a subtree means: (1) remove child ID from old parent's child list, (2) add child ID to new parent's child list, (3) update moved node's parent field. Three `put` operations. No cascade.


## When to use each pattern

| Pattern | Use for | Cost |
|---------|---------|------|
| ID + Map (this example) | Graphs, parent-pointer trees, doubly-linked lists, scene graphs | ~50-100 ns per edge traversal (map lookup) |
| @References (S8) | Recursive types where updates are rare — persistent trees, immutable ASTs | Path-copying on update |
| List with index | Dense collections, particle systems, pixel buffers | Deletion leaves holes or requires compaction |
| Gateway (escape hatch) | Million-node graphs traversed millions of times per frame | Gateway call overhead; purity lost |


## Expected output

```
=== Graph (ID + Map pattern) ===

Nodes and outgoing edges:
  A -> [B(4), C*(1)]
  B -> [D(3)]
  C* -> [B(1), D(5)]
  D -> [E(1)]
  E -> []

BFS from A: A B C* D E 
DFS from A: A C* D E B 
Dijkstra A -> E: A C* B D E   (distance 6)

=== Doubly-linked list ===
Append five items, then remove the middle one (O(1) by ID).
  before remove: first second middle fourth fifth 
  after  remove: first second fourth fifth 
  reversed     : fifth fourth second first 

=== Tree with parent pointers ===
Initial tree:  root -> {A -> {A1, A2}, B -> {B1}}
Move subtree A2 under B (three put() operations, no cascade).
After move:    root -> {A -> {A1}, B -> {B1, A2}}

Path from A1 to root: A1 A root 
DFS traversal: root A A1 B B1 A2 
```
