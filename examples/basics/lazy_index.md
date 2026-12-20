# lazy_index.brava — lazy selection with `xs.at(ix)`

A List queried through the selection `scores.at(ix)` (§9.2,
R-09-IDX-13): a range index, a List index, a short-circuiting
`.from(s).where(s > 80).first_or()` chain, and a selection materialised
by a `List` annotation, beside the eager `slice`.

## Expected output

```
sum of at(3..6): 223
sum of at(1,4,8): 175
first score above 80: 92
top count: 3
55
3
92
slice count: 3
```
