# modular.brava: a day aboard, in circles

A ship's day goes round. The compass has 360 degrees and no end, the clock
has 24 hours and no 25th, the radio log numbers its packets to 65 535 and
then starts again, the ring buffer that holds them has eight slots, and the
watches follow one another until the last dog watch hands over to the first.
A program that keeps such things on a number line has to wrap them by hand,
at every `+`, and gets the edges wrong in its own way: the heading that
reads 360, the sleep of minus ten hours, the packet that is older because it
is smaller.

This is the worked example for modular scales ([§2.15.2](../../docs/spec/02_types.md#2152-modular-scales),
R-02-MOD-1 to R-02-MOD-8) and cyclic enumerations ([§2.5.5](../../docs/spec/02_types.md#255-cyclic-enumerations),
R-02-CYCLIC-1). It is the program of §8 of the modular scales design, made
real: five
questions that a ship asks of a circle, then a reading that arrives as text
and the day circle that Core ships.

The bearing and rotation program that started the design (2026-12-19) was not
kept as a file, with its `wrap_tau` and its `wrap_pi`. The helmsman's question
below stands for it: the hand-written version is set beside the scale version
under "Where the wrapping went".

## Reading the code

- **A circle is a scale with a period.** `scale Compass as "°" unit Degree
  modulo 360 * Degree` states the circumference once. The units come from
  `Si` (`Degree`, `Hour`, `Microsecond`); `Packet` is the program's own.
- **A type on a circle holds every residue.** `type Heading is delta 0.001
  scale Compass` is the readings 0.000 to 359.999, and the scale supplies the
  range (R-02-MOD-2). `type Sequence is 0..65_535 scale Serial` writes the
  residues of an integer circle out, and the checker checks that they are the
  residues.
- **A point plus an amount is a point, always.** `course + helm` and
  `head + 1` reduce into the residues and carry no range obligation, no panic
  site and no proof (R-02-MOD-3). `n * S` is the point whose reading is `n`,
  so `350.0 * Compass` is a heading and `725.0 * Compass` is 5.000°.
- **The difference of two points is asked for by name.** `ahead(p, to = q)` is
  how far to walk forward, in `[0, P)`; `nearest(p, to = q)` is the short way
  round, signed, in `(-P/2, P/2]` (R-02-MOD-4). Both return amounts, which
  live on a line: `Turn`, `Hours`, `Gap` and `Wait` are ordinary quantity
  types with ordinary ranges, and the prover knows the range of each answer.
- **A circle has no order.** `<`, `max` and sorting on points are rejected;
  `nearest(p, to = q) > 0` asks "is q after p" and `within(p, a, to = b)` asks
  "is p on the arc from a to b" (R-02-MOD-5). `is_news` is written once for
  every circle, over `T: Modular` (R-02-MOD-8).
- **Reduction belongs to the arithmetic the program writes.** A reading that
  enters as data, here a packet number in a log line, is a value where it is
  one of the residues and is refused otherwise; it is never reduced
  (R-02-MOD-7).
- The proof layer proves the program as it stands, with no obligation left
  pending. The program reads no clock, and the day
  circle's `daily` and `ahead` are pure, so it needs no manifest.

## The questions

### The helmsman's question

```brava
start: Heading = 350.0 * Compass
wanted: Heading = 10.0 * Compass
mutable course: Heading = start
helm: Turn = nearest(course, to = wanted)
course = course + helm
```

A ship heading 350° wants 10°. On a number line the difference is −340, and a
helmsman who believes it puts the wheel over for most of a lap. `nearest` is
**+20.000°**: twenty to starboard, the short way. Added to the course it
gives 10.000°, and nobody wrote a wrap. Coming back is **−20.000°**. Dead
astern there is no short way, and `nearest` reads **+180.000°** (R-02-MOD-4:
exactly opposite is +P/2, as on a `centred` scale), which is what a navigator
would have said unprompted: starboard, by convention.

`within(course, start, to = wanted)` asks whether the course lies in the 20°
around north, the arc from 350° forward through the cut to 10°, both ends
included: **TRUE**. Due west (270°) is not on that arc: **FALSE**. The other
340° of the circle is not the arc that was meant, and `within` says which one
it is by taking the first point and then `to`.

### The alarm clock's question

```brava
now: Alarm = 19.0 * Daily
wake: Alarm = 9.0 * Daily
sleep: Hours = ahead(now, to = wake)
```

Asked at 19:00 for 09:00, `ahead` gives **14.000 h**: forward only, as alarm
clocks are. `nearest` would have said −10, which was this morning, and the
one answer an alarm clock cannot use. The type `Hours` is `0.0..24.0`, and
the prover accepts the binding because `ahead` is in `[0, P)`.

### The receiver's question

```brava
function is_news(last: T: Modular, candidate: T) return Boolean
    require none
    ensure  none
is
    return nearest(last, to = candidate) > 0
end is_news
```

Packet 4 arrives after packet 65 530. Compared as numbers it is older. On the
circle it is **10 pkt** ahead (`Gap`), so it is news (**TRUE**), and `last` is
now 4. Asked the other way round, packet 65 530 after packet 4 is 10 behind:
**FALSE**. `packet > last` is not an alternative: the compiler refuses it,
because any order on a circle depends on where the cut lies (E_MODULAR_ORDER).

RFC 1982 leaves one case undefined: two sequence numbers exactly half the
circle apart. `nearest` is total and reads +P/2 there, so `is_news(zero,
opposite)` is **TRUE**, and so is the question the other way round. Two
senders half a circle apart each look new to the other; the contract is
defined and the situation is still unwise.

### The ring buffer's question

```brava
mutable head: Slot = 7 * Ring
head = head + 1
```

Slot 7 and one more is **slot 0**: the ring is a ring. Twenty steps from slot
0 end at **slot 4** (20 = 2·8 + 4). The loop that takes them is a plain loop
(see "What the compiler emits").

### The navy's question

```brava
type Watch is Cyclic (First, Middle, Morning, Forenoon, Afternoon, FirstDog, LastDog)

on: Watch = succ(LastDog)
away: Watches = ahead(Afternoon, to = Middle)
for w in arc(FirstDog, to = Morning)
```

A day in four-hour watches would have six. The dog watch is split in two, by
long tradition and to everyone's mild confusion, which makes seven, a circle
of seven members. `succ(LastDog)` is **First**, as it was yesterday, and needs no
`require` (R-02-CYCLIC-1). From the afternoon watch it is **4** watches to the
middle (`ahead` counts steps on a cyclic enumeration: plain numbers in
`0..'count - 1`). `arc(FirstDog, to = Morning)` yields the night, both ends
included, across the end of the declaration: FirstDog, LastDog, First, Middle,
Morning (R-17-DISC-5). Where the list starts is where the cut lies, and it
lies where `Watch` was declared; no member is less than another.

### A reading from outside

```brava
found: Result(Sequence, String) = try_parse(Sequence, text)
```

A packet number copied out of a log line is a `Sequence` where it is one of
the residues. `65535` is. `65536` is not, and is refused instead of becoming
packet 0, which would be a wrong answer with a straight face. `-1` is refused
for the same reason (R-02-MOD-7). Program arithmetic wraps, because wrapping
is what the program means; text from outside does not, because it did not
say so. A `delta` circle such as `Heading` reads from outside through
`Json.decode_as` and `Layout.decode`, with the same rule.

### The day circle Core ships

```brava
evening: DailyTime = daily(TimeOfDay(hour = 19, minute = 0, second = 0, microsecond = 0))
morning: DailyTime = daily(TimeOfDay(hour = 7, minute = 0, second = 0, microsecond = 0))
pause: Wait = ahead(evening, to = morning)
```

`Time.DailyTime` is a point on a circle of 86 400 nominal seconds of one
microsecond each. From 19:00 to 07:00 is **43 200 000 000 µs**, twelve hours
nominal; the instant-line (leap seconds, daylight saving) is the business of
`next_occurrence`, not of the circle. Adding 450 minutes to 19:00 gives
**02:30:00**, the next day, with no day written anywhere. The local type
`Wait` is `0..86_400_000_000 unit Microsecond`, the amount type that
`ahead` returns on this circle.

## Where the wrapping went

The same helmsman's question, in whole degrees, written without scales. The
type `Residue` exists only to say what `remainder` returns; the `if`s repair
its sign and its tie; the conversion `Bearing(residue)` is where the prover
has to be convinced. Every program with a circle writes these functions again.

```brava
type Bearing is 0..359
type Offset  is -179..180
type Total   is -1_000_000..1_000_000
type Residue is -359..359

function wrap_bearing(x: Total) return Bearing
    require none
    ensure  none
is
    residue: Residue = Residue(Math.remainder(x, 360))
    if residue < 0
        residue = residue + 360
    end if
    return Bearing(residue)
end wrap_bearing

function turn_to(course: Bearing, wanted: Bearing) return Offset
    require none
    ensure  none
is
    gap: Residue = Residue(Math.remainder(wanted - course, 360))
    if gap <= -180
        gap = gap + 360
    end if
    if gap > 180
        gap = gap - 360
    end if
    return Offset(gap)
end turn_to

# at the call:
helm: Offset = turn_to(course, wanted)
total: Total = course + helm
course = wrap_bearing(total)
```

That program was compiled and run for this note: it proves and prints
`20 10`. With the scale the same question is

```brava
helm: Turn = nearest(course, to = wanted)
course = course + helm
```

and the functions, the helper types, the sign repair and the tie repair are
the declaration `scale Compass as "°" unit Degree modulo 360 * Degree`. The
scale version also handles a `delta` grid and a point 360° past the cut
(`725.0 * Compass` is 5.000°) without a `Total` wide enough to hold it.

## What the compiler refuses

Each line below was compiled against the program's declarations.

| Line | Diagnostic |
|---|---|
| `if packet > last` (or `<`, `max`, `min`, a sort) | `E_MODULAR_ORDER`: the points of a circle have no order; the message offers `nearest(p, to = q) > 0` and `within` |
| `d: Turn = start - wanted` | `E_MODULAR_DIFFERENCE`: the difference is a residue class; the message offers `ahead(q, to = p)` and `nearest(q, to = p)` |
| `nearest(start, wanted)` | `E_MODULAR_DIRECTION`: the second point is the named argument `to` |
| `bad: Heading = 350.0` | `E_UNIT_MISSING`: 350 of what? write `350.0 * Compass` |

## What the compiler emits

A point is stored as its residue, and the reduction after `p + d` is the only
code a move adds (design §7.7). Two loops, compiled from small functions
(`for step in 1..steps`, one move per step) and optimised with `opt -O2`:

The ring, period 2³ on an integer circle: one `and`.

```
%3 = add i64 %o.v2.05, 1
%4 = and i64 %3, 7
```

The compass, a `delta` grid of 0.001° (readings in thousandths, so 7.5° is
7 500 and the period is 360 000): an add, a compare and a conditional
subtract, which is the compare and select shape of an amount proven below one
period.

```
%3 = add i128 %o.v2.05, 7500
%4 = icmp sgt i128 %3, 359999
%5 = add i128 %o.v2.05, -352500
%6 = select i1 %4, i128 %5, i128 %3
```

Neither loop body holds a panic site or a call.

## Limits seen while writing it

Three compiler gaps came up. The program uses the supported form of each, and
each has a finding.

- **#2890**: `nearest` or `ahead` of two fractional literal points on a
  `delta` circle (`nearest(0.0 * Compass, to = 180.0 * Compass)`) is not
  proven to lie in its range. The program binds the points to `Heading`
  variables first (`north`, `south`), as a program does anyway.
- **#2891**: `Discrete.try_parse` of a `delta` type is accepted by the checker
  and stops in lowering; reading a packet number into an integer circle is
  what the program does, and `Json.decode_as` reads a `delta` circle.
- **#2892**: a call of a `T: Modular` function with `n * S` literal points
  (`is_news(0 * Serial, 32_768 * Serial)`) is accepted by the checker and stops
  in lowering. The program binds `zero` and `opposite` to `Sequence` first.

## How the output was checked

Every line was derived by hand from the rules, then compared with the
program's output.

- helmsman: 10 − 350 = −340, plus 360 is **+20**; 350 − 10 gives −20 the other
  way; 180 − 0 is exactly half a circle, which `nearest` reads as +180; 350 +
  20 = 370, minus 360 is **10**. `within`: the arc from 350 forward is 20°
  long; 10° is at the end of it (distance 20 ≤ 20), 270° is 280° from 350.
- alarm: 9 − 19 = −10, plus 24 is **14**.
- receiver: 4 − 65 530 = −65 526, plus 65 536 is **+10**, so news, and the
  reverse is −10; 32 768 − 0 is half the circle, +32 768 > 0, so **TRUE**.
- ring: 7 + 1 = 8 ≡ **0**; 0 + 20 = 20 ≡ **4** (mod 8).
- watches: `First` follows `LastDog`; `Afternoon` is member 5 and `Middle` is
  member 2, so (2 − 5) mod 7 = **4**; the arc from member 6 to member 3
  passes members 7, 1 and 2.
- readings: 65 535 is the last residue; 65 536 and −1 are not residues.
- core: 07:00 − 19:00 = −12 h, plus 24 h is 12 h = 43 200 000 000 µs; 19:00 +
  7.5 h is 26:30, which reads **02:30:00**.

The example checker in CI runs the compiled program and compares its stdout
with the block below.

## Expected output

```
helmsman  20.000° the short way, -20.000° the other, 180.000° dead astern
helmsman  course now 10.000°; in the 20° around north: TRUE; due west in it: FALSE
alarm     14.000 h of sleep
receiver  TRUE FALSE TRUE, 10 pkt ahead, last is now 4 pkt
ring      0 slot 4 slot
watches   First, 4 watches to the middle, the night: FirstDog LastDog First Middle Morning
readings  65535 pkt, refused, refused
core      19:00:00 to 07:00:00 is 43200000000 µs; 450 minutes after 19:00:00 is 02:30:00
```
