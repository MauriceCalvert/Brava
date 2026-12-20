# orderbook.brava — Limit Order Book

## What this example is

A limit order book with price-time priority matching. Orders arrive on two sides (buy/sell), the matching engine pairs buyers and sellers at the best available prices, and fills (execution reports) are emitted. The book maintains sorted bid and ask queues.

The example seeds the book with resting orders, then sends an aggressive market sell and a crossing limit buy, printing fills and book state after each.


## Why this example exists

This is the feature obligation example for **multiple return values with destructuring**. The matching engine's `match` function returns both the fills and the updated book:

```
fills, book = match(book, incoming_order)
```

The example also demonstrates range types for financial quantities (prices in cents, quantities in shares), pure matching logic, and mutable working structures for queue manipulation.

Different from forex.brava: this is exchange microstructure (matching bids and offers at discrete price levels), not FX rate conversion.


## Structure

| Section | Name | Pure? | Purpose |
|---------|------|-------|---------|
| 1 | `OrderTypes` (`OrderTypes/`) | Yes (package) | Price, Quantity, Order, Fill, Side types |
| 2 | `OrderBook` (`OrderBook/`) | Yes (package) | Book data structure: sorted bid/ask queues |
| 3 | `MatchingEngine` (`MatchingEngine/`) | Yes (package) | Price-time priority matching with multiple return values |
| 4 | `main` (`orderbook.brava`) | No (function, prints) | Seed book, send orders, print fills |


## brava features demonstrated

### Multiple return values with destructuring (S11)

```
function match(book: Book, incoming: Order)
    return List(Fill), Book is
    ...
    return fills, updated_book
end match
```

The caller destructures:

```
fills, book = match(book, incoming_order)
```

Both the fills (what executed) and the updated book (what remains) are returned in a single call. No wrapper group needed.

### Range types for financial quantities (S4.2)

```
type Price is 1..99_999_999        # cents: $0.01 to $999,999.99
type Quantity is 1..999_999_999    # must be positive
type Shares is 0..999_999_999      # working remainder during matching
type OrderId is 1..999_999_999     # monotonic
```

Prices are in cents (integer arithmetic avoids floating-point rounding). Quantities must be positive — zero-quantity orders are type errors. Named ranges are nominal, so moving between `Quantity` and the zero-inclusive working type `Shares` is an explicit conversion (`Shares(ask.quantity)`, `Quantity(ask_qty)`).

### Pure matching engine

The `match` function takes a `Book` and an `Order`, returns fills and the updated book. No I/O, no mutation visible to the caller. The entire matching engine is testable with synthetic order flows.

### Mutable locals for queue manipulation (S5.3)

During matching, the bid or ask queue is rebuilt element by element in a `mutable` local list (`new_asks = append(new_asks, ...)`, guaranteed in place) — partially filled orders are reduced with a copy-with (`Order(from ask, quantity = ...)`), fully filled orders are dropped, unmatched orders are preserved. The mutable local list is frozen as immutable by moving it into a plain local (`asks_after: List(Order) = new_asks`) before it is stored in the new `Book` or returned.

### Optional references for book queries (S8)

```
function best_bid(book: Book) return @Price
function spread(book: Book) return @Price
```

`best_bid` returns NONE if there are no bids. `spread` returns NONE if either side is empty. Callers test with `?`, which narrows the reference to `Price` inside the guarded branch (`if bb? and ba? and sp?`).


## Price-time priority

Orders are matched in price-time priority:

1. **Price priority**: the best price is matched first (highest bid, lowest ask).
2. **Time priority**: at the same price level, the earliest order is matched first.

A buy order at $100.50 matches against the lowest ask at or below $100.50. If the ask queue has orders at $100.45, $100.50, and $100.55, the $100.45 ask is matched first.

The `insert_bid` function maintains descending price order; `insert_ask` maintains ascending price order. Within the same price, new orders are appended after existing ones (time priority by insertion order).


## Expected output

```
=== Limit Order Book ===

Initial book (seeded with three resting bids and two asks):
  bid qty | price    | ask qty
  --------+----------+--------
          | $100.60  |    250
          | $100.55  |    100
     100 | $100.50  |
     200 | $100.45  |
     150 | $100.40  |
  --------+----------+--------
  best bid $100.50, best ask $100.55, spread $0.05

Event 1 — incoming aggressive SELL 250 @ $100.40
(price crosses the bids — will sweep down the bid side)
  Fill: 100 @ $100.50 (buy=1, sell=6)
  Fill: 150 @ $100.45 (buy=2, sell=6)

Book after Event 1:
  bid qty | price    | ask qty
  --------+----------+--------
          | $100.60  |    250
          | $100.55  |    100
     50 | $100.45  |
     150 | $100.40  |
  --------+----------+--------
  best bid $100.45, best ask $100.55, spread $0.10

Event 2 — incoming BUY 50 @ $100.55
(crosses the spread — lifts the offer at the inside ask)
  Fill: 50 @ $100.55 (buy=7, sell=4)

Book after Event 2:
  bid qty | price    | ask qty
  --------+----------+--------
          | $100.60  |    250
          | $100.55  |    50
     50 | $100.45  |
     150 | $100.40  |
  --------+----------+--------
  best bid $100.45, best ask $100.55, spread $0.10
```
