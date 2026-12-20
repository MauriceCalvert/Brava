# map_keys.brava

`Map` with three kinds of key, and two ways to read several entries at once.

- **An enumeration key** (`Map(Day, Hours)`). A key type must be
  equatable and comparable, so `Day` is declared `Comparable`. Every map
  iterates in ascending key order.
- **A key range.** `slice(hours, Day.Mon, Day.Fri)` yields the entries
  whose keys lie between Monday and Friday; the program sums them.
- **An integer-range key** (`Map(Priority, String)`). The bare literals
  `1`..`5` in the map literal take the declared key type `Priority`.
- **A lazy multi-key lookup.** `labels.at(List(1, 3))` returns an
  `Iterable` that looks the keys up in the order given. Each key must be
  proven present (R-09-IDX-9); here the keys are literals of a literal map.
- **A String key** (`Map(String, String)`), read the same way with `at`.
  The results come out in the order the keys were asked for, not in key
  order.

Run the executable with no arguments.

## Expected output

```
Monday: 8h
Friday: 6h
Workweek total: 38h
critical
medium
Berne
Paris
```
