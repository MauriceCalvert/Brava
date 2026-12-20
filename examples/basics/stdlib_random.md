# stdlib_random.brava

The `Random` package: seeded, reproducible sequences.


## Expected output

```
=== Random ===
Same seed → same list (this is the whole point of seeding):
  seed A (42): 3 3 2 4 2 4 5 6 3 6 
  seed B (42): 3 3 2 4 2 4 5 6 3 6 

Different seed → different list:
  seed C (1337): 6 2 6 3 5 2 1 4 3 1 
  seed D (99): 6 1 6 3 6 5 6 3 5 1 

Coin flips (seed 7):
  20 flips: TTTTHTTHTTHTTHTTHHTH   (7 heads, 13 tails)
```
