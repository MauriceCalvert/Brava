# 38. Modular scales

Why a Brava scale can be a circle, why moving along it cannot fail, and why
the difference of two points on it is asked for by name. The rules are
§2.15.2 and §2.5.5, with R-17-DISC-5 and the collection key rule R-07-COLL-KEY-1.
This chapter is the reasoning in short; the full design study, with its
sources and decisions, is not yet published. The facility is specified and not yet implemented.

## The problem

A compass heading, a phase, a time of day, a ring-buffer slot, a TCP
sequence number and a pitch class live on a circle. On a straight scale
(§2.15.1) `p + d` can run off the end of the type, so the program wraps by
hand and proves that its wrapping lands in range. Every program with a
circle in it writes a `wrap_tau` and a `wrap_pi`, a clamp at each end where
`floor` leaves a rounding error, and an `ensure` so the prover can see the
result is in range, and each gets the edges wrong in its own way.

On a circle two more things stop being true. The difference of two points has
two honest answers: from 350° to 10° is +20°, and also −340°. And `350° < 10°`
is a statement about where the cut lies, not about the headings.

## What others did

Ada's modular types wrap every operation, `*` and `/` included, and define `<`
on the residues; positions and amounts are one type. Rust's `Wrapping<T>`
wraps by operation or by type, for powers of two only. Linux compares two
wrapping tick counts by the sign of their difference, a macro each caller must
remember instead of `<`; RFC 1982 defines serial-number comparison the same
way and leaves the half-period tie undefined. Game engines offer a wrap helper
and a shortest-angle helper over plain floats. C++20's `weekday` wraps on `+`,
has no `<`, and lets `a - b` mean the forward distance.

## What Brava chose

A scale declared `modulo P` is a circle of period `P`, with a zero and a cut.
Points are modular and amounts never are. `p + d`, `p - d` and `n * S` reduce
into the residues, so they are total: no proof, no panic site. The difference
is `ahead(p, to = q)`, the forward representative in `[0, P)`, or
`nearest(p, to = q)`, the shortest signed one in `(-P/2, P/2]`, and plain
`p - q` is rejected. There is no order: `<`, ranges, `min`, `max` and `sort`
are `E_MODULAR_ORDER`, and the two questions programs mean are `nearest(p, to
= q) > 0` and `within(p, a, to = b)`. Enumerations can be circles too, with
`Cyclic` in the place of `Comparable`.

## Why this, and why not that

**Why a clause on the scale, and not an Ada-style type.** A modular type of
its own would duplicate the point and amount machinery and repeat Ada's mixing
of the two. A scale already says whether a number is a position or an amount
and where zero lies; `modulo` adds the shape of the space, and a unit still
says only what a number counts. A ring-buffer slot wraps with the unit one.

**Why amounts do not wrap.** A rotation of three and a half turns is three
and a half turns. A wrapped amount would make it indistinguishable from half a
turn.

**Why `p - q` has no default.** A heading wants the short way and an alarm
clock the forward way, so each default is wrong for half the programs that
would use it. C++ chose the forward distance, which suits a calendar and sends
a helmsman the long way round. The two names state which is meant.

**Why the destination is always `to =`.** `ahead(a, b)` reads as "a is ahead of
b" and means the reverse. A reversed difference is a wrong sign that compiles
and runs, so the call states its direction.

**Why exactly opposite is `+P/2`.** `nearest` has to return something at the
tie; RFC 1982 leaves it undefined and a language cannot, because an undefined
result in a total function is a result chosen by the hardware. `+P/2` matches
`centred`, which includes `+P/2` and excludes `-P/2`, so one rule serves every
period. On a power-of-two scale it differs from two's complement by one
`select`.

**Why no order, and no range values.** Any total order on a circle depends on
where the cut is placed. A range `22..2` would be five hours long where every
other descending range of the language is empty (R-09-RANGE-5), so the arc is
`within` for a test and `arc` for a walk.

**Why a Set or Map key needs a storage order and not `<`.** A collection keeps
its keys in an order that depends only on its contents, so equal collections
iterate alike. That is a storage order. `slice` and `lower_bound` hand the order
to the program, and those need `<`. Every enumeration has a declaration order,
so every enumeration is a key; `Map(Day, Hours)` works for a cyclic `Day` and
gives no way to compare days.

**Why validate data and reduce arithmetic.** A heading of 400 in a message is a
fault in the message. Reduction belongs to arithmetic the program writes,
where wrapping is the meaning.

**Why UTC time of day is not modular.** A UTC day is not always 86 400 s: a
leap second makes 23:59:60 a real reading. A quantity is modular only where its
period is exact. A recurring time ("every day at 07:00") is, and `Time` has a
type for it, `DailyTime` (§17.14.8, rationale 13 §9).

## What stays awkward

A mean of 350° and 10° is not arithmetic on points. Its midpoint is
`a + nearest(a, to = b) / 2`, and a mean of many goes through unit vectors.
`nearest(p, to = q) > 0` is right only within half a period, which is the
protocol's contract and not the language's; at exactly half a period each point
is newer than the other. A `digits` period of 2π is rounded once and every
reduction inherits it, so a phase is stored in degrees or revolutions and
converted at the trigonometric call. Latitude looks circular and is not. A
mirror is not an offset: compass and mathematical bearings differ by a
reflection that `from` cannot express. A circle is not a ring: a checksum modulo
97 stays with `Math.remainder`, since points have no product.
