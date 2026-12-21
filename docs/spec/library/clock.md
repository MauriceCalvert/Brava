## 17.14 Time and Clock

<!-- R-17-TIME-1, structural -->
**Two packages.** Time lives in two packages, divided by purity
(R-00-PURITY-1). `Time` is pure and in Core: it holds every type of time
and every operation that is arithmetic on its values: `Duration`,
`SignedDuration`, `Instant`, `Timestamp`, `Date`, `TimeOfDay`,
`DailyTime`, `Zone`, their constructors, conversions, calendar arithmetic, zone offsets and
conversions, and parsing. `Clock` holds every operation that reads the
machine: `now`, `today`, `mark`, `elapsed`, `remaining`,
`next_deadline`, `to_timestamp`, the waits, and loading a zone
(`local_zone`, `zone`); it holds the `is separate` slots its provider
binds and uses `Time`. A program that
computes with times says `use Time`; a program that reads the clock or
waits also says `use Clock`, and its import list shows that its result
depends on when it runs.

Two time scales and two difference types. `Instant` is a monotonic reading, for measuring
and waiting. `Timestamp` is a count of TAI microseconds from year 1, for
recording when things happened. `Duration` is an unsigned count of
microseconds — the language's one duration type, also taken by §13's
`sleep` and `select … timeout`; `SignedDuration` is its signed
counterpart, used only for Timestamp differences. The specification
fixes what each clock means; the bound Clock provider (§12.14)
supplies the platform reading. The programmer writes `use Time` and,
to read the clock, `use Clock`; no gateway import, no platform
conditionals.

```brava
package Time is
    use LeapSeconds
    use Math                 # Rounding
    use Memory               # optional zone rule list
    use Si                   # PartPerMillion

public

    # ===================================================================
    # Spans and counts
    # ===================================================================

    UTC_SECONDS_SPAN = 315_537_897_600  # 0001-01-01 .. 10000-01-01 UTC:
                                        # 3_652_059 days of 86_400 s
    LEAP_RESERVE     = 1_000            # seconds of TAI - UTC growth admitted
    MICROSECOND_SPAN = (UTC_SECONDS_SPAN + LEAP_RESERVE) * 1_000_000
                                        # about 3.2 * 10**17: 59 bits

    type DurationCount        is 0..MICROSECOND_SPAN
    type SignedDurationCount is -MICROSECOND_SPAN..MICROSECOND_SPAN
    type TimestampCount       is 0..MICROSECOND_SPAN
    type InstantCount         is 0..2 * MICROSECOND_SPAN   # 60 bits
    type RatePpm              is 0..1_000_000 unit PartPerMillion
    type TaiSecondCount       is 0..UTC_SECONDS_SPAN + LEAP_RESERVE

    # ===================================================================
    # Duration: unsigned microseconds
    # ===================================================================

    class Duration is Equatable, Comparable, Formattable
    private
        us: DurationCount
    end Duration

    ZERO_DURATION: Duration = microseconds(0)

    # Exact construction. 86_400-second days; months and years are
    # calendar quantities, not Durations (they belong to Date).
    function microseconds(n: Integral) return Duration
        require n >= 0 and n <= MICROSECOND_SPAN ensure none
    function milliseconds(n: Integral) return Duration
        require n >= 0 and n * 1_000 <= MICROSECOND_SPAN ensure none
    function seconds(n: Integral) return Duration
        require n >= 0 and n * 1_000_000 <= MICROSECOND_SPAN ensure none
    function minutes(n: Integral) return Duration
        require n >= 0 and n * 60_000_000 <= MICROSECOND_SPAN ensure none
    function hours(n: Integral) return Duration
        require n >= 0 and n * 3_600_000_000 <= MICROSECOND_SPAN ensure none
    function days(n: Integral) return Duration
        require n >= 0 and n * 86_400_000_000 <= MICROSECOND_SPAN ensure none

    # From a fractional number of seconds: a named rounding.
    function from_seconds(x: T: Numeric, mode: Rounding) return Duration
        require x >= 0 and x * 1_000_000 <= MICROSECOND_SPAN ensure none

    # Reading back: exact, or whole units rounded towards zero.
    function total_microseconds(d: Duration) return DurationCount
        require none ensure none
    function whole_milliseconds(d: Duration) return DurationCount
        require none ensure none
    function whole_seconds(d: Duration) return DurationCount
        require none ensure none

    function "+"(a: Duration, b: Duration) return Duration
        require total_microseconds(a) + total_microseconds(b) <= MICROSECOND_SPAN
        ensure none
    function "-"(a: Duration, b: Duration) return Duration
        require a >= b ensure none
    function "*"(d: Duration, n: Integral) return Duration
        require n >= 0 and total_microseconds(d) * n <= MICROSECOND_SPAN
        ensure none

    # ===================================================================
    # SignedDuration: Timestamp differences only
    # ===================================================================

    class SignedDuration is Equatable, Comparable, Formattable
    private
        us: SignedDurationCount
    end SignedDuration

    function signed_microseconds(d: SignedDuration) return SignedDurationCount
        require none ensure none
    function is_negative(d: SignedDuration) return Boolean
        require none ensure none
    function magnitude(d: SignedDuration) return Duration
        require none ensure none

    # ===================================================================
    # Instant: monotonic, no epoch, no layout, never leaves the process
    # ===================================================================

    class Instant is Equatable, Comparable
    private
        count: InstantCount
    end Instant

    # TRUE for every Instant mark() can return: the lower half of the
    # range, so a reading plus any Duration stays in range.
    function is_reading(i: Instant) return Boolean
        require none ensure none

    function "+"(i: Instant, d: Duration) return Instant
        require is_reading(i) ensure none
    # The reading of a monotonic count: how Clock's mark() builds an
    # Instant from its provider's count.
    function instant_at(count_value: InstantCount) return Instant
        require count_value <= MICROSECOND_SPAN
        ensure is_reading(instant_at'result)
    function order_key(i: Instant) return InstantCount
        require none ensure none

    # ===================================================================
    # Timestamp: TAI microseconds since 0001-01-01 00:00:00 UTC
    # ===================================================================

    class Timestamp is Equatable, Comparable, Formattable
    private
        tai_us: TimestampCount
    end Timestamp

    function tai_microseconds(t: Timestamp) return TimestampCount
        require none ensure none
    function from_tai_microseconds(n: TimestampCount) return Timestamp
        require none ensure none
    # The same count as whole TAI seconds and the microseconds past them.
    function tai_seconds(t: Timestamp) return TaiSecondCount
        require none ensure none
    function tai_subsecond(t: Timestamp) return MicrosecondOfSecond
        require none ensure none
    function from_tai_seconds(s: TaiSecondCount, n: MicrosecondOfSecond) return Timestamp
        require s < UTC_SECONDS_SPAN + LEAP_RESERVE or n == 0 ensure none
    function "-"(a: Timestamp, b: Timestamp) return SignedDuration
        require none ensure none
    function "+"(t: Timestamp, d: Duration) return Timestamp
        require tai_microseconds(t) + total_microseconds(d) <= MICROSECOND_SPAN
        ensure none
    function "-"(t: Timestamp, d: Duration) return Timestamp
        require tai_microseconds(t) >= total_microseconds(d) ensure none

    # ===================================================================
    # Civil date and time (UTC, proleptic Gregorian)
    # ===================================================================

    type Year                is 1..9999
    type Month               is 1..12
    type DayOfMonth          is 1..31
    type HourOfDay           is 0..23
    type MinuteOfHour        is 0..59
    type SecondOfMinute      is 0..60          # 60 only during a leap second
    type MicrosecondOfSecond is 0..999_999
    type DayOffset is -3_652_058..3_652_058
    type UtcOffset is -720..840      # minutes; covers UTC-12 to UTC+14

    type DayOfWeek is (Monday, Tuesday, Wednesday, Thursday,
                         Friday, Saturday, Sunday)

    group Date is Equatable, Comparable(year, month, day), Formattable
        year: Year; month: Month; day: DayOfMonth
    end Date

    group TimeOfDay is Equatable,
                  Comparable(hour, minute, second, microsecond),
                  Formattable
        hour: HourOfDay; minute: MinuteOfHour; second: SecondOfMinute
        microsecond: MicrosecondOfSecond
    end TimeOfDay

    # Breakdown and composition — pure, through the leap-second table.
    function in_civil_range(t: Timestamp) return Boolean   # before 10000-01-01 UTC
        require none ensure none
    function date(t: Timestamp) return Date
        require in_civil_range(t) ensure none
    function time(t: Timestamp) return TimeOfDay
        require in_civil_range(t) ensure none
    function is_valid_utc(d: Date, t: TimeOfDay) return Boolean
        require none ensure none
    function timestamp(d: Date, t: TimeOfDay) return Timestamp
        require is_valid_utc(d, t) ensure none
    # The Timestamp of a count of UTC microseconds since 0001-01-01
    # 00:00:00 UTC (every UTC day 86_400 s, so it cannot name a leap
    # second): the form PanicInfo.utc_microseconds holds. A count past the
    # civil range is the last instant.
    function from_utc_microseconds(n: Integral) return Timestamp
        require n >= 0 ensure none

    # Calendar arithmetic — pure, in whole days.
    function add_days(d: Date, n: DayOffset) return Date
        require <the result lies in 0001-01-01 .. 9999-12-31> ensure none
    function days_between(a: Date, b: Date) return DayOffset
        require none ensure none                           # b - a, signed
    function day_of_week(d: Date) return DayOfWeek
        require none ensure none
    function is_leap_year(y: Year) return Boolean
        require none ensure none
    function days_in_month(y: Year, m: Month) return DayOfMonth
        require none ensure none

    # Parsing — pure, for untrusted input. ISO 8601 format.
    function parse_date(s: String) return Result(Date, String)
        require none ensure none
    function parse_time(s: String) return Result(TimeOfDay, String)
        require none ensure none
    function parse_timestamp(s: String) return Result(Timestamp, String)
        require none ensure none                           # UTC, "Z" suffix

    # ===================================================================
    # Time zones (§17.14.7, §17.18): a Zone is data, so offsets and
    # conversions are pure. Clock's local_zone() and zone() load one.
    # ===================================================================

    type ZoneSecond is -63_000_000_000..254_000_000_000
    type ZoneShift is -86_400..86_400

    group ZoneRule is Equatable, Formattable
        at: ZoneSecond
        shift: ZoneShift
        dst: Boolean
    end ZoneRule

    group Zone is Equatable, Formattable
        name: String
        database_version: String = ""
        rules: @List(ZoneRule) = NONE
    end Zone

    function utc() return Zone require none ensure none
    function offset(z: Zone, d: Date) return UtcOffset
        require none ensure none
    function is_dst(z: Zone, d: Date) return Boolean
        require none ensure none

    function convert(d: Date, t: TimeOfDay, from: Zone, to: Zone) return Date, TimeOfDay
        require none ensure none
    function to_utc(d: Date, t: TimeOfDay, from: Zone) return Date, TimeOfDay
        require none ensure none
    function from_utc(d: Date, t: TimeOfDay, to: Zone) return Date, TimeOfDay
        require none ensure none

    # ===================================================================
    # Recurring time of day (§17.14.8): a point on the circle of one day
    # ===================================================================

    scale DayCircle as "µs" unit Microsecond modulo 86_400 * Second
    type DailyTime is 0..86_399_999_999 scale DayCircle

    function daily(t: TimeOfDay) return DailyTime
        require t.second < 60 ensure none
    function time_of_day(r: DailyTime) return TimeOfDay
        require none ensure time_of_day'result.second < 60
    function format_daily(r: DailyTime) return String
        require none ensure none
    function next_occurrence(r: DailyTime, after: Timestamp, z: Zone) return @Timestamp
        require none ensure none
    function previous_occurrence(r: DailyTime, before: Timestamp, z: Zone) return @Timestamp
        require none ensure none

end Time
```

The second package, `Clock`, reads the machine: the wall clock, the
monotonic clock, waiting and loading time zones. It holds the
`is separate` slots its provider binds (§12.14), so every operation
that reaches one is impure, and it uses `Time` for every type it reads
and returns.

```brava
package Clock is
    use Time

public

    # ===================================================================
    # Instant readings: each reads the monotonic clock
    # ===================================================================

    function elapsed(since: Instant) return Duration       # impure
        require none ensure none
    function remaining(until: Instant) return Duration     # impure
        require none ensure none
    function next_deadline(anchor: Instant, period: Duration) return Instant
        require is_reading(anchor) and period > ZERO_DURATION
        ensure none                                        # impure
    function to_timestamp(i: Instant) return Timestamp     # impure
        require none ensure none

    # Reading the wall clock.
    function today() return Date                           # impure; UTC
        require none ensure none

    # ===================================================================
    # Waiting (§13.6). Every wait runs on Instant time.
    # ===================================================================

    function sleep(d: Duration)                            # impure
        require none ensure none
    function sleep_until(i: Instant)                       # impure
        require none ensure none
    function sleep_until_timestamp(t: Timestamp)           # impure
        require none ensure none

    # ===================================================================
    # Loading time zones (§17.14.7, §17.18)
    # ===================================================================

    function local_zone() return Zone
        panics none require none ensure none is separate
    function zone(name: String) return Result(Zone, String)
        panics none require none ensure none is separate

    # Reading the monotonic clock: the provider's count as an Instant.
    function mark() return Instant                         # impure
        require none ensure is_reading(mark'result)

    # ===================================================================
    # The provider surface: the five clock slots (§12.14)
    # ===================================================================

    function now() return Timestamp
        panics none require none ensure none is separate
    function timer_granularity() return Duration
        panics none require none
        ensure timer_granularity'result > ZERO_DURATION is separate
    function rate_bound() return RatePpm
        panics none require none ensure none is separate

internal

    # The monotonic count, in the provider's nominal microseconds: mark()
    # is the Instant of this count. An Instant's count is private to
    # Time, so the provider supplies the count and Clock builds the
    # Instant through Time's instant_at.
    function monotonic_count() return InstantCount
        panics none require none
        ensure monotonic_count'result <= MICROSECOND_SPAN is separate

    # The wait primitive: returns at `deadline`, or earlier when the
    # scheduler wakes the task (a send, a kill). Used by sleep,
    # sleep_until and select timeouts; never called by application code.
    function wait_until(deadline: Instant)
        panics none require none ensure none is separate

end Clock
```

### 17.14.1 Duration

<!-- R-17-CLOCK-10, normal -->
`Duration` is an **unsigned integer count of microseconds**, from zero
to `MICROSECOND_SPAN`, the full span of `Timestamp` (about 3.2 × 10¹⁷ µs,
59 bits, inside a 64-bit count). It is the only duration type:
`Concurrent` has none, and §13's `sleep`, `sleep_until` and
`select … timeout` take `Time.Duration` (R-13-DURATION-1). The unit is
one microsecond everywhere in `Time` — `Timestamp`, `Duration`,
`SignedDuration`, `Instant` and the civil `TimeOfDay` — so no conversion
between units, and no rounding, arises inside `Time` or `Clock`; a finer reading of
the platform (a 100 ns tick, a nanosecond clock) is truncated towards
zero at the provider's boundary, and a quantity finer than a microsecond
is not representable.
Construction is exact from whole microseconds,
milliseconds, seconds, minutes, hours and 86,400-second days; each
constructor's `require` is its range proof (R-00-VERIFY-4). A fractional
quantity converts only through `from_seconds` with a named `Rounding`
(R-02-CONV-8). Reading back is exact (`total_microseconds`) or names its
rounding (`whole_…`, towards zero). Months and years vary in length and
are not Durations: calendar arithmetic is on `Date` (R-17-CLOCK-16).

<!-- R-17-CLOCK-11, normal -->
`SignedDuration` is the signed counterpart over the same span. It is
produced only by `Timestamp - Timestamp`; `magnitude` and
`is_negative` read it back. An unsigned `Duration` cannot express a
negative interval, so there is no `Instant - Instant` and no
`Duration` negation: `elapsed` and `remaining` (R-17-CLOCK-12) are the
total forms.

*Non-normative guidance: a quantity of time and a `Duration`.* `Si`
(§17.51) declares the units `Second`, `Microsecond` and the rest, and a
program may hold a span as a quantity of time (`type Seconds is digits
15 0.0..86_400.0 unit Second`, R-02-UNIT-4). `Duration` stays a class
over its microsecond count, and the two meet through the functions above,
each crossing naming its unit:

```brava
pause: Duration     = from_seconds(interval / Second, HalfEven)  # quantity → Duration, rounded as stated
spent: Microseconds = total_microseconds(lap) * Microsecond      # Duration → an exact integer quantity
again: Duration     = microseconds(spent / Microsecond)          # and back, exactly
```

Dividing by the unit gives the bare number the function takes, and
multiplying by it gives the quantity back, so a count of seconds is
never taken for a count of microseconds. `Time`'s civil field types are
`SecondOfMinute`, `MinuteOfHour`, `HourOfDay`, `DayOfMonth` and
`MicrosecondOfSecond`, which leaves the five plain names to the units in
a program that says both `use Time` and `use Si`. (Units are specified
by §2.14, and the compiler accepts them; `R-17-CLOCK-10/run_quantity_crossing` runs the three crossings.)

### 17.14.2 Instant

<!-- R-17-CLOCK-12, normal -->
`Instant` is the monotonic clock:

1. **Monotonic.** Successive `mark()` reads within one program, across
   all tasks, never decrease.
2. **Never stepped.** Its rate may be slewed towards true seconds,
   within the bound the provider declares in parts per million
   (`rate_bound()`) — the POSIX `CLOCK_MONOTONIC` model. A Duration
   measured on Instant time is in the provider clock's nominal
   microseconds, which may differ from SI microseconds by up to that
   bound.
3. **Advances during system suspend**, so a timeout means real elapsed
   time.
4. **No epoch.** An Instant is meaningful only within one run of one
   program. It is sendable between the program's tasks (§13.1.1) but
   has no layout (a layout naming it is `E_LAYOUT`, R-17-CLOCK-17) and
   cannot leave the process; it is not `Formattable`. Its count ranges
   over twice the span of `Duration`; every Instant `mark()` returns
   satisfies `is_reading` (the lower half), so `mark() + d` is proven in
   range for every Duration `d`.
5. **Operations.** `elapsed(since)` is the time from `since` to now,
   exact for any earlier reading (by rule 1) and zero for an Instant
   still in the future; `remaining(until)` is the time from now to
   `until`, zero once the deadline has passed; both are impure and
   total. `i + d` requires `is_reading(i)`. Instants compare
   (`Comparable`). There is no `Instant - Instant`.

<!-- R-17-CLOCK-13, normal -->
`next_deadline(anchor, period)` returns the earliest
`anchor + k × period`, `k ≥ 1`, that lies after now. It requires
`period > ZERO_DURATION` and an `anchor` that is a reading (the loop's
starting `mark()`). Missed periods are skipped and the loop keeps its
phase; the result is at most now + period, so it is in range.

```brava
use Time
use Clock

function control_loop(period: Duration) require none ensure none is
    start: Instant = mark()
    while TRUE
        step_controller()
        sleep_until(next_deadline(start, period))
    end while
end control_loop
```

<!-- R-17-CLOCK-14, normal -->
`to_timestamp(i)` is named and impure. It anchors on a fresh paired
reading of both clocks (`mark()` and `now()`) and adds or subtracts the
Instant difference; its result is approximate, with an error that
grows with the distance between `i` and now (the rate bound). A value
that would fall outside the Timestamp range is the nearest end of the
range.

### 17.14.3 Timestamp and civil time

<!-- R-17-CLOCK-15, normal -->
`Timestamp` is an **unsigned count of TAI microseconds since
0001-01-01 00:00:00 UTC**, in the proleptic Gregorian calendar, to the
end of 9999 UTC: Timestamp 0 is the start of UTC year 1, and the count
is of TAI seconds from there. It reads and builds exactly either as the
one microsecond count (`tai_microseconds`, `from_tai_microseconds`) or as
whole TAI seconds plus a microsecond part (`tai_seconds`,
`tai_subsecond`, `from_tai_seconds`). TAI and UTC are related by the
leap-second table of the `LeapSeconds` package (R-17-CLOCK-19);
conversions between them are pure. `Timestamp - Timestamp` is a
`SignedDuration`; `Timestamp ± Duration` carries its range proof in
`require`. `now()` reads the wall clock (impure); `today()` is
`date(now())`, the UTC date, and the last civil date 9999-12-31 for a
reading past the civil range (`today` never panics: a `panics` clause cannot
name a logic panic, R-11-SEPARATE-3, and R-15-CAT-6 forbids an accepted program a
logic panic). Local civil time uses an explicit zone
(§17.18).

<!-- R-17-CLOCK-16, normal -->
`date(t)` and `time(t)` break a Timestamp down into a UTC date and time
of day by pure arithmetic through the table, representing a leap second
as second 60; `timestamp(d, t)` composes them back and requires
`is_valid_utc(d, t)` (second 60 only at a table entry). `Time` carries
microseconds (`Time.microsecond`, 0 to 999,999). `parse_time` and
`parse_timestamp` read at most six fractional digits: a seventh is an
error, not a rounding. `from_utc_microseconds(n)` is the Timestamp of a
count of UTC microseconds since 0001-01-01 00:00:00 UTC, counting every
UTC day as 86,400 seconds (so it cannot name a leap second): the form
`PanicInfo.utc_microseconds` holds (R-15-INFO-1). Calendar arithmetic is in whole days and pure:
`add_days(d, n)` and `days_between(a, b)` (signed, `b - a`); there is no
`Date ± Duration` and no `Time ± Duration` — a span on the time line is
Timestamp arithmetic.

<!-- R-17-CLOCK-17, robust, E_LAYOUT -->
`Timestamp`, `Duration` and `SignedDuration` have default layouts
(R-16-LAYOUT-7): each is its microsecond count, encoded as its range.
`Instant` has none, and an explicit layout for it, or for any type
containing it, is rejected with `E_LAYOUT` (R-17-CLOCK-12 rule 4).

### 17.14.4 Waiting

<!-- R-17-CLOCK-18, normal -->
Every wait measures Instant time. `sleep(d)` waits until
`mark() + d`; `sleep_until(i)` until `i`; a `select … timeout(d)`
(§13.3.2) until `d` after the `select` is entered. A wait never wakes
early and may wake arbitrarily late (soft real-time); the provider
declares its timer granularity (`timer_granularity()`), and nothing
further about lateness is promised. `sleep_until_timestamp(t)` is a
library function, not a provider primitive: it waits on Instant time
for half the remaining time (rounded down), re-reads `now()`, and
repeats; once the remaining time is within twice the granularity, it
waits the full remainder and re-checks. It never returns before `t` by
the Timestamp clock; its lateness is at most the granularity plus the
rate bound times the final wait, unless the wall clock jumps forward,
which is noticed at the next re-check.

### 17.14.5 The leap-second table

<!-- R-17-CLOCK-19, normal -->
The relation between TAI and UTC is **versioned library data**, not
language semantics: the `LeapSeconds` package holds the table and its
version.

```brava
package LeapSeconds is
public
    type UtcDayNumber is 0..3_652_058      # days since 0001-01-01
    type TaiMinusUtc  is 0..1_000          # seconds

    PRE_1972_OFFSET: TaiMinusUtc = 10      # TAI - UTC before 1972-01-01

    group LeapEntry is Equatable
        effective_day: UtcDayNumber        # first UTC day with the offset
        offset:        TaiMinusUtc
    end LeapEntry

    TABLE_VERSION: String = "..."           # the published bulletin it reflects
    ENTRIES: List(LeapEntry) = List(...)    # ascending effective_day
end LeapSeconds
```

The table as of this specification has 27 entries, the last giving
TAI − UTC = 37 s from 2017-01-01; before 1972-01-01, TAI − UTC is taken
as 10 s. A future whole-second adjustment to UTC is new entries — a
library update, with no language change; `LEAP_RESERVE` bounds how far
the table may grow within `MICROSECOND_SPAN`. An adjustment that cannot
be expressed as whole-second entries requires a new decision. Because
the table is a constant, every conversion through it is pure and two
builds with the same table version agree bit for bit.

### 17.14.6 Providers and mock time

<!-- R-17-CLOCK-20, normal -->
A Clock provider (§12.14) supplies exactly the five clock slots: the
monotonic count (`monotonic_count`, at most `MICROSECOND_SPAN`, which
`mark()` wraps as an Instant — the count is private to `Time`, so the
provider supplies the number and Clock builds the Instant with
`instant_at`), a Timestamp
reading converted from the platform's form at the boundary (`now`, built
through Time's public Timestamp constructors such as
`timestamp(d, t)`), the wait primitive (`wait_until`), its timer
granularity and its rate bound. A provider restates each slot's
`ensure` (R-12-IMPL-2); within the provider, a slot's name — as in
`timer_granularity'result` — names the provider's own function, the
slot's realisation. They replace
Clock's former platform operations `date()` and `time()`; `date` and
`time` are now pure arithmetic on a Timestamp. The same provider
supplies `local_zone` and `zone` (§17.18). Realisations
(informative): Windows `QueryPerformanceCounter` (counts sleep states,
never adjusted); Linux `CLOCK_BOOTTIME` (`CLOCK_MONOTONIC` plus time
suspended: never stepped, slewed by NTP); bare metal deferred.

<!-- R-17-CLOCK-21, normal -->
`ClockMocked` supplies virtual Instant and Timestamp values from the
runtime's virtual clock. It declares a granularity of 1 µs and a rate
bound of zero, and mock Timestamp advances in step with mock Instant
unless a test sets it. Mock time advances only when a test advances it
— `ClockControl.advance(d)` and `ClockControl.set_timestamp(t)`,
`is separate` slots of the small `ClockControl` package whose test
provider `ClockControlMocked` a test manifest binds alongside
`ClockMocked` — or automatically, to the earliest pending wake-up,
once every task is blocked (R-13-SLEEP-3). Timeout logic is therefore
deterministic under test without deadlocking.

<!-- R-17-CLOCK-22, normal -->
Panic-sink budgets (R-15-SINK-15) are measured on the platform's real
Instant: the runtime's budget timer reads the platform's monotonic
clock directly, as a fixed runtime root (R-14-REACH-2), never through
the bound Clock provider, so it keeps real time even when
`ClockMocked` is bound.

### 17.14.7 Time zones

<!-- R-17-CLOCK-6, normal -->
- `UtcOffset` is in minutes. India is 330 (UTC+05:30). Historical
  sub-minute offsets are truncated toward zero and the result is bounded
  by the type’s limits. Conversion retains whole-second offsets.
<!-- R-17-CLOCK-7, normal -->
- `offset` and `is_dst` report the rule in effect at local noon on the given date.
<!-- R-17-CLOCK-8, normal -->
- `to_utc` and `from_utc` use the transition at the supplied date and time
  and cross midnight using floor division. When an offset change skips or
  repeats local times, `to_utc` uses the preceding offset. This selects the
  earlier instant in a fold and shifts a time in a gap forward by the size
  of the gap when converted back to local time.

### 17.14.8 Recurring time of day

<!-- R-17-CLOCK-23, normal -->
**A recurring time is a point on the circle of one day.** "Every day at
07:00" has no date: it is a point on a circle, and `Time` declares the
circle and the type on it with the modular scales of §2.15.2:

```brava
scale DayCircle as "µs" unit Microsecond modulo 86_400 * Second
type DailyTime is 0..86_399_999_999 scale DayCircle
```

The period is 86 400 nominal seconds of one microsecond each, which is
exact, and a quantity is modular only where its period is exact
(R-02-MOD-1). The UTC time of day is not such a quantity: a leap second
makes 23:59:60 a reading (R-17-CLOCK-16), so `TimeOfDay` stays the plain
group it is. A `DailyTime` is a different kind: a reading of the wall
clock that recurs, where a `TimeOfDay` is one time of one day. It moves
and is measured by the rules of a modular scale and by no others
(R-02-MOD-3 to R-02-MOD-5): `p + d` and `p - d` wrap and cannot fail,
`ahead(p, to = q)`, `nearest(p, to = q)` and `within(p, a, to = b)`
measure, `==` and `<>` compare, and `<`, `p - q` and sorting are rejected
(`E_MODULAR_ORDER`, `E_MODULAR_DIFFERENCE`). An amount is a quantity in
microseconds, so a `Duration` crosses as `total_microseconds(d) *
Microsecond`, and an `ahead` or `nearest` result comes back as
`microseconds(wait / Microsecond)`, each crossing naming its unit as in
R-17-CLOCK-10. The circle counts the readings of the wall clock, not
elapsed time: a local day is 23, 24 or 25 hours at a daylight-saving
transition, so `ahead(p, to = q)` is the nominal wait, and the wait on the
time line is the difference of two occurrences (R-17-CLOCK-24).

`daily(t)` is the `DailyTime` that reads `t`, to the microsecond, and
`time_of_day(r)` is the `TimeOfDay` that `r` reads, each the exact inverse
of the other. Second 60 is a leap second, which falls on particular dates
and on no day that recurs, so `daily` requires `t.second < 60`, and a call
that cannot be shown to meet it is rejected with `E_UNPROVEN`. A program
that reads a time of day from outside (`parse_time` accepts second 60)
tests the second first; no leap second is read as 23:59:59 or as
00:00:00. A plain number reaches the circle by naming the scale,
`n * DayCircle`, reduced like any modular reading (R-02-MOD-3).
`format_daily(r)` is the ISO 8601 text of `r`, `"07:00:00"`, with six
fractional digits when the microsecond part is not zero, as for a
`Timestamp` (R-17-CLOCK-15); an f-string that interpolates a `DailyTime`
prints its reading with the symbol of the scale, `25200000000 µs`.

```brava
use Si
use Time

type Wait is 0..86_400_000_000 unit Microsecond

evening: DailyTime = daily(TimeOfDay(hour = 19, minute = 0, second = 0, microsecond = 0))
morning: DailyTime = daily(TimeOfDay(hour = 7, minute = 0, second = 0, microsecond = 0))
wait:  Wait        = ahead(evening, to = morning)                 # 12 h, nominal
pause: Duration    = microseconds(wait / Microsecond)
later: DailyTime   = evening + total_microseconds(minutes(450)) * Microsecond   # 02:30:00
first: Boolean     = evening < morning                            # compile error: E_MODULAR_ORDER
leap:  DailyTime   = daily(TimeOfDay(hour = 23, minute = 59, second = 60, microsecond = 0))   # compile error: E_UNPROVEN
```

<!-- R-17-CLOCK-24, normal -->
**Back to the timeline.** A recurring time becomes an instant through a
date, a zone and the leap-second table, where the irregularity of the day
belongs. `next_occurrence(r, after, z)` is the earliest `Timestamp`
strictly after `after`, and `previous_occurrence(r, before, z)` the latest
strictly before `before`, at which the wall clock of the zone `z` reads
`r`. On each local date of `z` the reading `r` occurs once, at the instant
that `to_utc` gives for that date and `r` (R-17-CLOCK-8), made a
`Timestamp` through the leap-second table as `timestamp(d, t)` is
(R-17-CLOCK-16). A date outside `Date`, the day before 0001-01-01 or the
day after 9999-12-31, counts where its instant lies in the civil range.
The two functions find the earliest and the latest of those instants on
the required side. It follows that:

- a reading in a gap (clocks forward) is the instant of the offset before
  the gap, so it falls after the gap and the wall clock reads it later by
  the size of the gap: 02:30 on the night the clocks go from 02:00 to
  03:00 is the instant at which the wall clock reads 03:30;
- a reading repeated (clocks back) occurs once, at the first of its two
  instants, and the second instant is not an occurrence: the occurrence
  after the first is on the next local date, 25 hours later;
- a transition that skips a whole local date leaves the two dates one
  occurrence, which is found once;
- no occurrence is at second 60, and two occurrences that straddle a
  leap second are one second further apart than the nominal day.

The result is `@Timestamp`: it is `NONE` where no occurrence lies in the
civil range (R-17-CLOCK-15), that is, for `next_occurrence` when the next
occurrence lies at or after 10000-01-01 UTC, and for `previous_occurrence`
when the previous lies before 0001-01-01 UTC. A `Timestamp` past the civil
range is accepted: nothing follows it, and the last occurrence of the range
precedes it. Both functions are pure and total. A program that waits for
an occurrence reads the clock itself (`next_occurrence(r, now(), z)`, then
`sleep_until_timestamp`), and it handles a `NONE`: a loop that took it for
"now" would never wait.

```brava
use Clock
use Memory
use Time

function every_morning(z: Zone) require none ensure none is
    seven: DailyTime = daily(TimeOfDay(hour = 7, minute = 0, second = 0, microsecond = 0))
    while TRUE
        found: @Timestamp = next_occurrence(seven, now(), z)
        exit when not found?
        sleep_until_timestamp(found)
        start_the_day()
    end while
end every_morning
```
