# 13. Time and clocks

Time is a recurring source of bugs in every programming language:
measuring an interval with a clock that can be stepped, an ambiguous
epoch, inconsistent units, counters that wrap, leap seconds, and time
zones mixed into arithmetic. Brava's `Time` and `Clock` packages (spec
§17.14) answer with two time scales and two difference types, each fixed by
the specification and read through a build-bound provider. The positions
this chapter argued before that decision — no Timestamp, civil time
without leap seconds, one signed millisecond `Duration`, no monotonic
clock in `Clock` — are kept, with their arguments, in
[chapter 15](15_what_was_rejected.md) §9.19–§9.22.


## 1. Separate types for separate questions

**The problem.** "How long did this take?" and "when did this happen?"
are different questions. A program that measures a duration with the
wall clock breaks when the wall clock is stepped: an NTP correction
makes a one-second sleep appear to last an hour, and Cloudflare's DNS
outage at the leap second of 1 January 2017 came from a negative
interval read off the wall clock.

**The chosen solution.** Two clocks, two value types:

- `Instant` (§17.14.2) is a monotonic reading, for measuring and
  waiting. Successive reads never decrease, across all tasks; it is
  never stepped, only slewed within a declared bound; it advances
  during system suspend; it has no epoch, no layout, and never leaves
  the process.
- `Timestamp` (§17.14.3) is a count of TAI microseconds since
  0001-01-01 00:00:00 UTC, for recording when things happened.

`Duration` is the difference type: an unsigned count of microseconds,
and the language's only duration — the same type `sleep` and `select
… timeout` take (spec §13.4). `SignedDuration` exists only for
`Timestamp - Timestamp`.

**Why.** Ada (`Ada.Real_Time` and `Ada.Calendar`), `java.time` and Rust
all separate the two questions; collapsing them is the bug. POSIX
`CLOCK_MONOTONIC` — never stepped, may be slewed — is the model the
major runtimes build their monotonic clocks on. A raw clock that also
counts suspend is not available on Linux; slewing has the benefit of
bringing the rate closer to SI seconds, and the provider declares how
far it may differ (`rate_bound`, parts per million). Counting suspend
makes a timeout mean real elapsed time; Windows'
`QueryPerformanceCounter` already behaves so, and Linux's
`CLOCK_BOOTTIME` is `CLOCK_MONOTONIC` plus suspend.


## 2. One unsigned Duration in microseconds

**The problem.** Brava had two Duration types: `Concurrent.Duration`
for `sleep` and `select` timeouts, and a signed millisecond
`Clock.Duration` for calendar arithmetic. Milliseconds are too coarse
for control loops and instrument timing; a signed type lets a timeout
be negative.

**The chosen solution.** One `Duration` in `Clock`: unsigned integer
microseconds from zero to the full span of `Timestamp` (about
3.2 × 10¹⁷ µs, 59 bits). Construction is exact from whole units —
`microseconds`, `milliseconds`, `seconds`, `minutes`,
`hours` and 86,400-second `days`; a fractional number of seconds
converts only through `from_seconds(x, mode)` with a named rounding;
months and years are not Durations, because their length varies.

```brava
use Clock

budget:  Duration = seconds(30) + milliseconds(250)
started: Instant  = mark()
run_job()
spent:   Duration = elapsed(started)
```

**Why unsigned.** A wait cannot be negative, and an interval measured
on a monotonic clock never is: the type states it. The cost is that
subtraction is not total, so the library offers the total forms
instead — `elapsed(since)` and `remaining(until)` — and there is no
`Instant - Instant`. The one place a signed difference is genuinely
needed, the distance between two recorded Timestamps, gets its own
type, so the sign cannot leak into waits.

**Why integer microseconds.** Integers are exact (chapter 02); a
microsecond is finer than a control loop or an instrument reading needs,
and finer than the 16 ms system tick a wait can honour. The first
version chose nanoseconds, and was revised: a nanosecond
count over a 10,000-year span is 69 bits, so every count needed a
128-bit integer, and a difference of two Timestamps more than 292 years
apart (any historical date) would not have fitted a 64-bit nanosecond
`SignedDuration` at all. Microseconds put every count under 2⁶⁰, in a
plain 64-bit integer. The cost is that nothing finer than a microsecond
is representable: a Linux nanosecond clock or a nanosecond packet-capture
timestamp is truncated towards zero where it is read in, and text with
more than six fractional digits is an error, not a rounding. One unit
everywhere in `Clock` — `Timestamp`, `Duration`, `SignedDuration`,
`Instant` and the civil `Time` — means no conversion between units and so
no rounding rule to state or test: a mixed scheme (nanosecond `Duration`
and `Instant`, microsecond `Timestamp`) needs a rounding for
`Timestamp + Duration`, makes `+` non-associative and a round trip
through `Instant` lossy. Every constructor and operator carries its
range proof in `require` (R-00-VERIFY-4), so no counter can wrap — not
Windows' 49.7-day `GetTickCount`, not 32-bit Unix time in 2038.



## 3. Instant: monotonic, provable, private to the run

`mark()` returns the current Instant; every reading lies in the lower
half of `Instant`'s range (`is_reading`), so `mark() + d` is proven in
range for any Duration. `elapsed` and `remaining` are total because
Instant never decreases. A periodic loop anchors on its first reading:

```brava
start: Instant = mark()
while TRUE
    step_controller()
    sleep_until(next_deadline(start, period))
end while
```

`next_deadline(anchor, period)` returns the earliest
`anchor + k × period` after now: missed periods are skipped and the
loop keeps its phase, without accumulating drift from the lateness of
each wake-up.

**Why no epoch.** An Instant counts from an arbitrary origin chosen by
the platform (boot, process start); giving it an epoch would invite
storing or sending it, where it means nothing. So it has no layout, is
not `Formattable`, and crosses no process boundary; `to_timestamp(i)`
is the one, named, impure and approximate bridge to recorded time.


## 4. Timestamp: TAI with a leap-second table

**The problem.** Recorded time needs a scale on which differences are
exact. UTC is not such a scale: it has inserted 27 leap seconds since
1972, so a UTC difference across a leap second is one second short.

**The chosen solution.** `Timestamp` counts TAI microseconds from the
start of UTC year 1 to the end of 9999, in the proleptic Gregorian
calendar. TAI and UTC are related by a leap-second table — versioned
data in the `LeapSeconds` package, not language semantics (spec
§17.14.5). Breaking a Timestamp into a UTC date and time of day is pure
arithmetic through the table and represents a leap second as second 60;
`now()` reads the wall clock as a Timestamp, and `today()` is its UTC
date.

**Why.** Differences between Timestamps are exact, and the breakdown is
still the civil reading people expect. Keeping the table out of the
language means a future whole-second adjustment to UTC is a library
update; an adjustment that whole-second entries cannot express would
need a new decision. (The decision noted that no further entries are
expected; that is not something the design relies on.)


## 5. Waiting runs on Instant time

`sleep(d)`, `sleep_until(i)` and `select … timeout(d)` all measure
Instant time. They never wake early and may wake arbitrarily late:
Brava's tasks are soft real-time (spec §13.10), so lateness cannot be
bounded, and the only fact a provider can honestly state is its timer
granularity. Waiting for a wall-clock time is a library function,
`sleep_until_timestamp(t)`, which waits on Instant time in halving
steps and re-reads the Timestamp clock, so it never returns before `t`
and notices a forward jump of the wall clock at its next re-check.


## 6. Two packages: Time computes, Clock reads

`Time` holds every type of time and every operation that is arithmetic
on its values, zone offsets and conversions included (a `Zone` is data:
its rules are a snapshot); `Clock` holds every operation that reads the
machine — `now`, `mark`, `elapsed`, the waits, loading a zone — and the
slots its provider binds. The division follows purity (R-00-PURITY-1):
every function of `Time` is pure, so a program that only computes with
times has a result that is a function of its inputs; `Clock`'s
operations reach a provider slot, so `use Clock` in a file says that its
result depends on when it runs. The
cost is a second `use` line in a program that reads the clock; the gain
is that the import list answers "does this code read the time?".

The civil time of day is the group `TimeOfDay`: the package's name is
`Time`, and a package that declares several types names none after
itself (R-12-NAME-1). An Instant's count stays private to `Time`;
`instant_at` is the one public way to make a reading from a count,
which is how `Clock.mark()` wraps its provider's count.


## 7. Providers and mock time

The platform part is small and named: a Clock provider (spec §12.14)
supplies exactly an Instant reading, a Timestamp reading, a wait
primitive, its timer granularity and its rate bound. Everything else —
calendar breakdown, arithmetic, `next_deadline`,
`sleep_until_timestamp` — is Brava over those five slots. The two timezone
slots load the host database into zone values. A loaded value carries its
own rules for pure civil conversions (§17.18).

`ClockMocked` supplies virtual time: granularity 1 µs, rate bound
zero. Mock time advances when a test advances it, or automatically to
the earliest pending wake-up once every task is blocked — the approach
of Tokio's paused time and Go's `testing/synctest`. Tests of timeout
logic become deterministic and cannot deadlock on a timer. Panic-sink
budgets are measured on the platform's real Instant even then, so a
mocked clock cannot make a hung sink look prompt.


## 8. Dates, times of day and zones

`Date` and `TimeOfDay` remain transparent groups with ranged fields
(`Year` is `1..9999`, matching Timestamp; `Second` is `0..60`;
`TimeOfDay` carries microseconds), comparable in calendar order by their declared
field lists. Calendar arithmetic is in whole days on `Date`
(`add_days`, `days_between`); a span on the time line is Timestamp
arithmetic, so there is no `Date ± Duration` and no wrap-at-midnight
`TimeOfDay ± Duration`. Zones still enter only through explicit, pure
conversions once a `Zone` is in hand (`to_utc`, `from_utc`,
`convert`); local civil time and the zone database are the subject of
a separate decision, which will keep the zone explicit.


## 9. A recurring time of day

"Every day at 07:00" is a different kind of value from "07:00 on 19
December". The second is a position on the time line and a `TimeOfDay`
with a `Date` names it; the first has no date and recurs, a point on a
circle of one day. `DailyTime` is that point, on the modular scale
`DayCircle` (rationale 38), so that moving it, measuring the wait between
two of them and asking whether one lies in a window that crosses midnight
need no hand-written wrap: `+`, `ahead`, `nearest` and `within` come with
the scale.

**Why the circle is nominal.** A quantity is modular only where its period
is exact. A UTC day is 86 400 s except on a day with a leap second, and a
local day is 23, 24 or 25 hours at a daylight-saving transition, so
neither is a period. The circle is the wall clock's own: one day of
86 400 nominal seconds, in which 02:30 is a reading whether or not it
happened that night. The irregularity is kept where it can be handled, at
the crossing to the time line. `next_occurrence` and `previous_occurrence`
go back through the zone and the leap-second table, and what they do in a
gap and in a fold is what `to_utc` already does there (R-17-CLOCK-8), so
there is one rule for a local time that is skipped or repeated and not two.

**Why `TimeOfDay` is unchanged and `daily` refuses second 60.** `TimeOfDay`
is a UTC reading and has second 60. A leap second recurs on no day, so it
has no point on the circle, and the choices left are to read it as another
time (23:59:59 or 00:00:00), which loses a fact the caller gave, or to
refuse. `daily` refuses, as a precondition the prover discharges for a
program that tested the second: a time of day from `parse_time` is
checked, one built from literals is proven.

**Why microseconds.** Every quantity in `Time` is a count of microseconds
(R-17-CLOCK-10) and the circle keeps that unit, so a `TimeOfDay` and a
`DailyTime` convert without rounding in either direction.

**Why `@Timestamp`, and why `Timestamp`.** An occurrence may lie beyond the
civil range, which ends in 9999: the honest result is "none", and a
saturated value would make a loop that waits for it spin. An `Instant` has
no epoch, no date and no zone (R-17-CLOCK-12), so it cannot say when a
time of day next occurs; the argument is a `Timestamp`, which a program
reads from `now()`.

**What stays awkward.** The amount of a `DailyTime` is a quantity in
microseconds, not a `Duration`, so a program that mixes them writes
`total_microseconds(d) * Microsecond`, and `ahead` is the nominal wait: on
the night the clocks change the wait on the time line is an hour shorter
or longer, and a program that cares takes the difference of two
occurrences. A repeated reading occurs once, so a program that wants the
second 02:30 of the autumn night asks for it as an instant.


## Summary

| Concept | Mechanism | Spec |
|---|---|---|
| Measuring and waiting | `Instant`: monotonic, slewed not stepped, counts suspend, no epoch, no layout | §17.14.2 |
| Recording | `Timestamp`: TAI µs since 0001-01-01 UTC, to 9999 | §17.14.3 |
| Span | `Duration`: unsigned integer µs, the one duration type (also §13) | §17.14.1, §13.4 |
| Signed span | `SignedDuration`, from `Timestamp - Timestamp` only | §17.14.1 |
| Interval reads | `elapsed`, `remaining` (total); no `Instant - Instant` | §17.14.2 |
| Periodic loops | `next_deadline(anchor, period)`: skips missed periods, keeps phase | §17.14.2 |
| Leap seconds | Versioned table in `LeapSeconds`; second 60 in the breakdown | §17.14.5 |
| Waits | On Instant time; never early; provider states granularity | §17.14.4, §13.6 |
| Platform binding | Five provider slots; `ClockMocked` with auto-advance | §17.14.6, §12.14 |
| Two packages | `Time` (pure) computes; `Clock` reads the machine | §17.14, R-00-PURITY-1 |
| Civil calendar | `Date`/`TimeOfDay` groups; whole-day arithmetic; zones explicit | §17.14.3, §17.14.7 |
| Recurring time of day | `DailyTime`, a point on the nominal day's circle; `next_occurrence` / `previous_occurrence` back to the time line | §17.14.8 |
