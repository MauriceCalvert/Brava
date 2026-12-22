# iterable_indexing.brava — Selection by an Index Iterable

## What this example is

Five real-world programs that select elements of a collection with
another iterable — the lazy query `s.at(ix)`, whose argument is any
`Iterable` of positions (a `List`) or keys (a `Map`). The five
scenarios are:

1. **Online game leaderboard** — rank players by score without
   touching the name or avatar arrays during the sort
2. **"People you may know"** — find friends-of-friends on a social network
   using BFS driven by adjacency list selection
3. **Retail rolling average** — compute a rolling average over daily
   revenue figures using lazy `.at(range)` windows
4. **Warehouse barcode chain** — resolve a three-level hierarchy
   (container → pallets → items → products) with zero intermediate allocation
5. **Bank fraud detection** — find all transactions near a flag event using a
   key-range scan on a sorted map

`main` runs each scenario on a little sample data.


## Why this example exists

`[]` means exactly one element, eagerly, everywhere (§9.5.1): one
position of a `List`, or one key of a `Map`. There are no
Iterable-index overloads — `items[2..8]` or `items[List(1, 5)]` is
rejected with `E_INDEX`. The other two selections are named:

```brava
part:  List(Item) = slice(items, 2..8)          # a contiguous run, eager
picks: List(Item) = items.at(List(1, 5, 7, 9))  # an arbitrary selection, lazy
```

`.at(ix)` is the subject of this example. It is a query operation
(§9.6) and means exactly:

```brava
ix.from(i).select(s[i])
```

where `i` names each element of `ix`, and `s[i]` performs the
single-element eager lookup. The result is ordered by the index
iterable, not by the collection's own order; for a `Map`, keys are
dropped from the result.

This design eliminates a large class of intermediate allocations. Patterns that
would otherwise require building a temporary list of indices, or copying a
subset of data before processing it, collapse to a single expression whose
elements are computed on demand.


## Structure

| Section | Package | Pure? | Demonstrates |
|---------|---------|-------|-------------|
| 1 | `Leaderboard` | Yes | Indirect sort; one permutation applied to multiple parallel arrays |
| 2 | `Social` | Yes | BFS layer expansion via adjacency selection; a lazy flattening yield function |
| 3 | `Retail` | Yes | Sliding window with yield; lazy `.at(range)` windows |
| 4 | `Warehouse` | Yes | Three-level lookup chain; short-circuit with any() |
| 5 | `Fraud` | Yes | Key-range `slice` on a Map; query chain over Map entries; batch correlation |
| 6 | `main` | No (prints) | Runs each scenario on sample data |

Each package is a directory beside `iterable_indexing.brava`
(`Leaderboard/leaderboard.brava`, ...). All five packages are pure
apart from printing their reports; none requires I/O gateways to
demonstrate the selection behaviour.


## brava features demonstrated

### `.at(ix)` — selection by an index iterable (§9.5.1, R-09-IDX-13)

Every example uses `.at`. The index expression varies:

| Example | Index type | Expression |
|---------|-----------|------------|
| Leaderboard | `List(Slot)` from `take` | `tables.names.at(top_k)` |
| Social | `List(UserId)` | `graph.users.at(fof_ids)`, `graph.adjacency.at(frontier)` |
| Retail | `Range(Day)`, `List(ShopId)` | `shop.revenue.at(lo..i)`, `shops.at(shop_ids)` |
| Warehouse | `List(Barcode)`, yield function | `db.products.at(item_barcodes)`, `db.items.at(db.pallets[cid])` |
| Fraud | `Range(Timestamp)` | `slice(log, lo..hi)` (a key range, see below) |

In each case the index satisfies `Iterable`. Each element access
requires the position or key to be in the collection, as `[]` does
(R-09-IDX-9); a selection over keys that may be absent uses `get`, or
pre-filters the index iterable with `.where(...)`.

### Laziness and materialisation (§9.6.4)

None of the five examples forces evaluation before it is needed.
Materialisation is directed by the target type — there is no terminal
`.to_list()` (that is `E_REDUNDANT_MATERIALISER`):

```brava
lazy:     Iterable(User) = graph.users.at(fof_ids)   # O(1) to create; nothing evaluated
concrete: List(User)     = graph.users.at(fof_ids)   # O(n) to materialise; evaluated once
```

The leaderboard materialises `ranked` so the same permutation can be
applied to multiple arrays. The fraud example materialises the window
only after filtering. The social example chains `where` and
`distinct` onto the lazy neighbour stream before materialising.

### Indirect sort — separating order from data (example 1)

The leaderboard sorts the range of player positions ordered by score.
The name, avatar, and join-date arrays are never touched during the
sort; only small integers are compared, regardless of the size of a
player record.

The same `ranked` list is applied to any number of parallel arrays:

```brava
ranked: List(Slot) = (Slot(1)..last_slot).from(i)
    .order_by_descending(tables.scores[i])
top_k: List(Slot) = ranked.take(k)
names_in_order:  List(String) = tables.names.at(top_k)
dates_in_order:  List(String) = tables.joined.at(top_k)
scores_in_order: List(Score)  = tables.scores.at(top_k)
```

Adding a fifth attribute costs zero extra sort time. The permutation is
computed once and reused.

### BFS via adjacency selection (example 2)

`graph.adjacency.at(frontier)` produces `Iterable(List(UserId))` — one
adjacency list per frontier node. The yield function `neighbours`
flattens that to `Iterable(UserId)` — all neighbour IDs in one lazy
stream. One pipeline per BFS layer:

```brava
next_frontier: List(UserId) = neighbours(graph, frontier)
    .distinct()
```

`neighbours` is the hand-written form of the query chain
`ids.from(fid).flat_map(graph.adjacency[fid])`, which says the same
and also compiles; the yield function adds a named panic for an id with
no adjacency list.

The final `graph.users.at(fof_ids)` fetches User records only for IDs
that survive the filter. On a 10-million-user graph, the BFS never
allocates more than the frontier and the visited set.

### Lazy sliding window with yield (example 3)

`rolling_analysis` averages a lazy `.at(range)` window of the revenue
list for each day:

```brava
avg: Revenue = window_mean(shop.revenue.at(lo..i), window)
```

A `Range` is an `Iterable` of positions, so `revenue.at(lo..i)` is a
view of `window` elements — O(1) to create. The consumer
(`window_mean`) traverses exactly `window` elements per step. For 200
shops × 365 days with window size 7, peak memory is one running total,
not a copy of all revenues. (`slice(revenue, lo..i)` would copy the
run eagerly.)

The per-day figures travel as a `DayFigures` group; the §11.8.1
multi-value yield `yield Day, Revenue, Revenue` is the other spelling,
with the three values bound by `for day, raw, avg in …`.

`shops.at(shop_ids)` in `weekly_report` means the function only touches the
requested shops. A 3-shop analytics query on a 200-shop system never reads
the other 197 records.

### Multi-level lookup chain (example 4)

Three levels of indirection, all lazy:

```brava
db.products.at(container_barcodes(db, cid))
```

where `container_barcodes` yields every barcode of
`db.items.at(db.pallets[cid])`. Each `.at` performs one lookup per
element. The chain composes without building intermediate sequences.
`find_containers_with` uses `.any()`, which short-circuits as soon as
the target barcode is found on any pallet — on average examining half
the pallets before deciding.

### Key-range scan on a sorted Map (example 5)

The transaction log is `Map(Timestamp, Transaction)`. Every Map key
type is `Comparable` (R-07-COLL-KEY-1), so a contiguous range of keys
is taken by `slice`:

```brava
in_window: Map(Timestamp, Transaction) = slice(log, lo..hi)
found: List(Transaction) = in_window.from(ts, tx)
    .where(tx.card_id == event.card_id)
    .select(tx)
```

`slice` selects the entries whose key lies in `lo..hi` and never
panics. That is the right tool here, not `log.at(lo..hi)`: `.at`
would look up *every* timestamp in the range and require each one to
be present. A Map source binds its entries with the two-binder form
`.from(ts, tx)`. `batch_investigate` correlates multiple flag events
at once: a yield function combines their time windows into one lazy
stream, then `distinct` deduplicates transactions that fall in two
overlapping windows.


## The underlying principle

Every example reduces to the same form:

```brava
data.at(index_producer)
```

where `index_producer` is any composition of Range literals, List literals,
`yield` function outputs, and Query operations. All forms mean the same:

```brava
index_producer.from(id).select(data[id])
```

The design decision that makes this work: `Iterable` is a contract, not a
special type. A Range, a List, a query chain, and a yield function all
implement it without distinction. `.at` accepts `Iterable` — and
therefore accepts all of them.

The cost of the pattern is exactly the cost of the index computation plus one
lookup per element. There is no overhead from the selection mechanism itself.
Short-circuit operations (`first`, `any`, `take`) terminate early; the
elements they skip are never fetched from the source collection.


## When to use `.at` selection

| Situation | Spelling | Benefit |
|-----------|-----------|---------|
| Walk a contiguous window lazily | `s.at(a..b)` | O(1) window creation; lazy consumer |
| Copy a contiguous run | `slice(s, a..b)` | An eager value of the same kind |
| Extract non-contiguous positions | `s.at(positions)` | Reusable; applies same permutation to multiple arrays |
| Extract positions satisfying a condition | `s.at(query chain)` | No intermediate index list |
| Look up map values using another map's values | `m.at(keys)` | Foreign-key join in one expression |
| Time-range or key-range sub-map | `slice(m, lo..hi)` | Range scan; never panics on absent keys |

When none of these apply — when you need exactly one element and you know the
index — use single-element `[]`, which returns the element eagerly and is the
correct tool for point lookups.


## Expected output

```
=== 1. Leaderboard ===
Rank  Score       Name
----  ----------  --------------------
1     9100  dara (joined 2022-07-01)
2     4800  bjorn (joined 2023-11-20)
3     4800  emeka (joined 2024-09-09)

=== 2. People you may know ===
  ana may know dev (Delhi)
  ana may know eli (Oslo)
  users within 2 hops of ana (incl. ana): 5

=== 3. Rolling average (3-day window) ===
=== Harbour St ===
  Day 1: raw=120 avg=120 ^
  Day 2: raw=130 avg=130 ^
  Day 3: raw=90 avg=113 v
  Day 4: raw=200 avg=140 ^
  Day 5: raw=180 avg=156 ^
  Day 6: raw=60 avg=146 v
  Day 7: raw=150 avg=130 ^
  Day 8: raw=140 avg=116 ^
  Day 9: raw=110 avg=133 v
  Day 10: raw=170 avg=140 ^
=== Station Rd ===
  Day 1: raw=300 avg=300 ^
  Day 2: raw=310 avg=310 ^
  Day 3: raw=290 avg=300 v
  Day 4: raw=305 avg=301 ^
  Day 5: raw=500 avg=365 ^
  Day 6: raw=520 avg=441 ^
  Day 7: raw=295 avg=438 v
  Day 8: raw=300 avg=371 v
  Day 9: raw=310 avg=301 ^
  Day 10: raw=305 avg=305 ^

=== 4. Warehouse ===
Container 7: 2 pallets
  Pallet 100: 2 items
    Total weight: 3300g
  Pallet 101: 1 items
    Total weight: 3400g
  container 8 holds: toaster
  container 8 holds: mixer
  toaster found in container 7
  toaster found in container 8

=== 5. Fraud detection ===
=== Fraud report: card 42 ===
Flag: foreign ATM at 3200000
Transactions in window: 2
  [before] AtmWithdrawal amount=400 at ATM 0193 (BR)
  [AFTER] Online amount=250 at shop.example (BR)
  *** 1 ATM withdrawal(s) — escalate ***
  batch over two flags: 2 distinct transactions
```
