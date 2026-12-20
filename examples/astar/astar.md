# astar.brava — A* Pathfinding

## What this example is

A* pathfinding on a 2D grid. The algorithm finds the shortest path between two points using a priority queue, a closed set, and a score table — three large mutable data structures updated on every iteration.

The example builds a 20x20 grid with a vertical wall obstacle, then finds a path around it.


## Why this example exists

This is the motivating example for the `mutable` qualifier. A* maintains three working data structures (a priority queue, a set, and a map) that are updated thousands of times during a single search. Mutation in Brava is rebinding (`scores = put(scores, cell, s)`); without `mutable`, whether such an update happens in place is left to the compiler's dead-value optimisation, which is an optimisation, never a promise.

With `mutable`, the programmer declares that these are local scratch pads that never escape the function. The compiler enforces the safety rules, and every rebinding of a `mutable` binding is guaranteed to happen in place. The function remains pure: immutable inputs, immutable output, mutable internals invisible to the caller.


## Structure

The example is a directory: `astar.brava` (program: `main`, `draw_path`), `manifest.brava`, and one directory per package.

| Section | Name | Pure? | Purpose |
|---------|------|-------|---------|
| 1 | `GridTypes` (`GridTypes/grid_types.brava`) | Yes (package) | Vocabulary types: Coord, Point, Terrain, Cell, Cost, Path |
| 2 | `GridMap` (`GridMap/grid_map.brava`) | Yes (package) | 2D grid of cells, neighbour lookup |
| 3 | `Collections.PriorityQueue` | Yes (standard library) | Min-heap over Comparable elements, mutable-only |
| 4 | `Astar` (`Astar/astar.brava`) | Yes (package) | The A* algorithm: `find_path()` and helpers |
| 5 | `main` | No (prints) | Builds a grid, finds a path, prints it |


## brava features demonstrated

### Mutable locals in a pure function (S5.3)

The three working sets — `open`, `closed`, `scores` — are declared `mutable`. They are updated in place inside the function (`closed = add(closed, current)`, `open = enqueue(open, entry)`) but cannot escape. The function takes immutable inputs and returns an immutable path. Purity is preserved.

### Mutable parameters (S5.4)

`process_neighbour` takes the three working sets as `mutable` parameters, and the call site says so too: `process_neighbour(mutable open, mutable closed, mutable scores, ...)`. During the call, `find_path`'s variables are "on loan" — the caller cannot use them until the helper returns. This allows large algorithms to be factored into helpers without losing in-place mutation.

### One update style; a mutable-only priority queue

Brava has no paired persistent/mutating overloads. `Set` and `Map` updates are rebindings (`scores = put(scores, k, v)`) whether or not the binding is `mutable`; `mutable` only guarantees they happen in place. The open set is the standard library's `PriorityQueue`: `enqueue(q, e)` returns the queue with `e` added (a rebinding, `open = enqueue(open, e)`), and `dequeue(mutable q)` is a loan that removes and returns the least element (§17.1.4). The queue orders its elements by `<`, so A* enqueues an `OpenEntry` group that is `Comparable(f_score, cell)`. The queue has no membership test, so a cell may be queued again when its score improves; stale copies are skipped on dequeue once the cell is in `closed`.

### Range types (S4.2)

`Coord` (0..9999) and `Cost` (0..999_999_999) are range types that encode valid domains. `MAX_COST` serves as "infinity" for unvisited cells. `GridMap.Offset` (-1..10_000) widens a coordinate so that a neighbour offset can be computed before the bounds test.

### Groups with derived contracts (§4, §6)

`Point` and `Cell` derive `Equatable`, `Comparable(...)`, and `Formattable`, giving them value semantics and sort order without boilerplate. `Cell` is a `Set` element and a `Map` key, so its ordering must cover every member: its terrain is the enumeration `type Terrain is Comparable (Open, Blocked)` rather than a `Boolean` (Booleans are not Comparable).

### Optional references with @T (S8)

The `came_from` field in `Scoring` is `@Cell` — a reference that may be `NONE` (the origin has no predecessor). The `?` operator tests presence, and `exit when not previous?` narrows `previous` to `Cell` for the rest of the loop body.


## The algorithm

A* is a best-first graph search. It maintains an estimated total cost (f = g + h) for each cell, where g is the known cost from the origin and h is a heuristic estimate to the destination. The algorithm always expands the cell with the lowest f-score.

The octile distance heuristic is used for 8-connected grids: cardinal moves cost 10, diagonal moves cost 14 (approximating sqrt(2) * 10). This heuristic is admissible and consistent, guaranteeing optimal paths.

The path is reconstructed by walking `came_from` pointers from destination back to origin, prepending each cell so the path comes out origin-first.


## Expected output

```
Path found: 13 cells, cost 160

+--------------------+
|....................|
|....................|
|....................|
|....................|
|..........*.........|
|.........*#*........|
|.........*#*........|
|........*.#.*.......|
|.......*..#..*......|
|......*...#...*.....|
|.....S....#....E....|
|..........#.........|
|..........#.........|
|..........#.........|
|..........#.........|
|..........#.........|
|....................|
|....................|
|....................|
|....................|
+--------------------+
```
