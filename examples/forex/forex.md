# forex.brava — Foreign Exchange Conversion

## What this example is

A currency conversion system that handles five currencies (EUR, GBP, USD, CHF, JPY) with market-convention pair ordering, exact decimal arithmetic for monetary amounts, and approximate (IEEE double) arithmetic for exchange rates.

The example converts a CHF salary to USD/EUR/JPY, a GBP holiday budget to CHF via USD, and a EUR invoice to GBP — all with correct rounding per currency.


## Why this example exists

Foreign exchange demonstrates several brava type system features in a compact, real-world scenario:

- Enumeration ordering encodes market-convention priority (EUR > GBP > USD > CHF > JPY)
- Exact decimal (`digits 4`) prevents floating-point rounding errors on monetary amounts
- Approximate real (`digits 15`) is appropriate for exchange rates with variable precision
- The boundary between exact and approximate arithmetic is explicit and auditable


## Structure

| Section | Name | Pure? | Purpose |
|---------|------|-------|---------|
| 1 | `Forex` | Yes (package) | Currency types, pair construction, conversion, display |
| 2 | `main` | Yes (function) | Demo: rates, positions, conversions |


## brava features demonstrated

### Enumeration ordering as domain semantics (S4.3)

```
type Currency is (eur, gbp, usd, chf, jpy)
```

Lower ordinal = higher market priority = base in a pair. The `<` operator on `Currency` encodes the market convention: `eur < usd` is TRUE, so EUR is always the base in a EUR/USD pair. No separate priority table needed.

### Canonical pair construction with automatic inversion

```
exchange_rate(Usd, Chf, Rate(0.8834))
  -> ExchangeRate(base = Usd, quote = Chf, rate = 0.8834)

exchange_rate(Chf, Usd, Rate(1.1320))
  -> ExchangeRate(base = Usd, quote = Chf, rate = 1/1.1320)
```

The constructor compares currencies with `<` (the enumeration is declared `Comparable`, so `<` follows declaration order) to determine pair order. If the caller provides the currencies in non-canonical order, the rate is automatically inverted.

### Exact decimal for money (S4.4)

```
type Amount is delta 0.000_1 -999_999_999.999_9..999_999_999.999_9
```

Four decimal places of intermediate precision. Final amounts are rounded to the currency's display digits (2 for EUR/GBP/USD/CHF, 0 for JPY). No floating-point drift on monetary calculations.

### Approximate real for rates (S4.5)

```
type Rate is digits 15 0.000_001..999_999.0
```

Exchange rates have variable precision (EUR/USD ~1.08, USD/JPY ~149.8). IEEE double is the right representation — exact decimal would be misleading for values that are inherently approximate.

### Explicit exact/approximate boundary

The `convert_raw` function crosses from `Amount` (exact) to `Work` (approximate) and back. There is no direct delta ↔ digits conversion (R-02-FLOAT-DELTA-CONV-2): the crossing goes through a named integer unit, `TenThousandths`, with every rounding named (`round(qty * 10_000.0, HalfEven)`, then `Work(units)`; on the way back `round(result, HalfEven)` and `round(WideAmount(back) / 10_000.0, to = Amount, mode = HalfEven)`). The boundary is one function, clearly marked.

### Total functions over an enumeration (S10.2)

```
type Places is 0..4

function places_of(c: Currency) return Places is
    case c is
        when Jpy
            return 0
        when Eur, Gbp, Usd, Chf
            return 2
    end case
end places_of
```

Currency metadata (decimal places, symbols, ISO codes) is a function of
the currency with an exhaustive `case`: every currency has its value, so
no lookup can miss. A `Map` subscript `m[k]` needs `k` proven to be a key
(R-07-COLL-3), which a value known only by its enumeration type is not.

### Preconditions with `require` (S9.1)

```
function convert(...) return Position
    require pos.currency <> to
    require (pos.currency == xr.base and to == xr.quote)
         or (pos.currency == xr.quote and to == xr.base)
```

The conversion function states its requirements declaratively. Violations panic with a clear message.

## Expected output

The example checker in CI links and runs the program and compares its
stdout with this block.

```
=== Forex ===

Market rates (1 base = N quote, market-priority canonical order):
  EUR/USD 1.08432
  GBP/USD 1.29150
  USD/CHF 0.88340
  USD/JPY 149.85000
  EUR/GBP 0.83940

Salary in CHF, converted three ways via USD:
  Fr.12500.00 CHF
    → $14149.88 USD
    → €13049.54 EUR
    → ¥2120360 JPY

Holiday budget in GBP, two-leg conversion to CHF:
  £3200.00 GBP
    → $4132.80 USD
    → Fr.3650.92 CHF

Invoice in EUR, direct conversion to GBP:
  €45000.00 EUR
    → £37773.00 GBP

Round-trip CHF → USD → CHF (proves canonical-pair logic):
  start: Fr.12500.00 CHF
  back : Fr.12500.00 CHF
```
