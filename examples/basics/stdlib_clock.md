# stdlib_clock.brava

The `Clock` package: the local zone, dates, times, timestamps and the leap-year rule.


## Expected output

With `ClockMocked` bound by `basics/manifest.brava` (the mock clock starts at 2025-06-15 12:00:00 UTC):

```
=== Clock ===
local zone    : UTC
today         : 2025-6-15 (Sunday)
time          : 12:0:0
timestamp     : 2025-06-15T12:00:00Z
leap second   : 2016-12-31T23:59:60Z, then 2017-01-01T00:00:00Z
days in month : 30

Gregorian leap-year rule (every 4, except every 100, except every 400):
  1900 leap? no  (divisible by 100, not 400)
  2000 leap? yes  (divisible by 400)
  2024 leap? yes  (divisible by 4)
  2026 leap? no  (not divisible by 4)
```
