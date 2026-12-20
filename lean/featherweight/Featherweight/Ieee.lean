/-
Featherweight Brava — IEEE 754 binary32 and binary64 arithmetic, on bits.

R-02-FLOAT-1 gives a `digits N a..b` type the binary32 format for `N` 1..6
and binary64 for 7..15; R-02-FLOAT-ROUNDING fixes round-to-nearest-even for
every operation, and R-02-FLOAT-STRICT makes each operation one rounding of
the exact result in its own format (no wider intermediate, no fusion).

A float value is stored as the bits of an IEEE binary64 value whatever its
format: every binary32 value is exactly a binary64 value, so one encoding,
one order (`fltKey`) and one set of bounds serve both formats. A binary32
value is one whose binary64 value lies on the binary32 grid; the format
travels with the value (`Val.flt fmt bits`) and selects the rounding of
each operation.

The arithmetic is defined here, transparently, as total functions on the
bits: decode each operand to its exact value (an integer count of `2^-1074`,
the least binary64 subnormal), compute the exact result as a rational, round
it once to the operation's format (`rnd`), encode the result. Nothing here
calls Lean's `Float` or `Float32`, so every fact about an operation is a fact
about these definitions and can be proven (`IeeeSound`); the run-time
agreement with the hardware's `double` and `float` is checked on random
operands (`Gen.ieeeCheck`, `featherweight ieee`).
-/

namespace Core

/-- The two IEEE formats of `digits N a..b` (R-02-FLOAT-1): binary32 for
`N` 1..6, binary64 for 7..15. -/
inductive Fmt where
  | single
  | double
  deriving Repr, DecidableEq, Inhabited

namespace Fmt

def ofDigits (d : Nat) : Fmt := if d ≤ 6 then .single else .double

/-- The most digits the format provides (`ofDigits f.digits = f`). -/
def digits : Fmt → Nat
  | .single => 6
  | .double => 15

/-- Significand bits, the implicit bit included. -/
def prec : Fmt → Nat
  | .single => 24
  | .double => 53

/-- The quantum of the subnormals, `2^qmin` units of `2^-1074`
(binary32: `2^-149`; binary64: `2^-1074`). -/
def qmin : Fmt → Nat
  | .single => 925
  | .double => 0

/-- The first magnitude, in units of `2^-1074`, that is not finite: `2^prec`
times the quantum of the top binade (binary32 `2^128`, binary64 `2^1024`). A
result that rounds to it or above overflows to ±∞ (round to nearest). -/
def ovf : Fmt → Nat
  | .single => 2 ^ 1202
  | .double => 2 ^ 2098

end Fmt

/-! ## Bits -/

/-- The sign bit. -/
def signBit : UInt64 := 0x8000000000000000

/-- The magnitude bits of `+∞`: an exponent of all ones and no fraction. -/
def infMag : Nat := 0x7FF0000000000000

/-- The magnitude bits (all but the sign), as a number. -/
def fmag (b : UInt64) : Nat := (b &&& 0x7FFFFFFFFFFFFFFF).toNat

/-- Is the sign bit set? -/
def fneg? (b : UInt64) : Bool := b >>> 63 == 1

/-- NaN: an exponent of all ones and a non-zero fraction. -/
def fnan? (b : UInt64) : Bool := infMag < fmag b

/-- ±∞. -/
def finf? (b : UInt64) : Bool := fmag b == infMag

/-- The quiet NaN every NaN-producing operation returns. -/
def nanBits : UInt64 := 0x7FF8000000000000

/-- Floats are finite, not NaN, and have one zero (R-02-FLOAT-*). Read off
the IEEE binary64 bits: an exponent of all ones is NaN or ±∞, and `-0.0`
becomes `+0.0` (all bits zero). -/
def normFloat (bits : UInt64) : Option UInt64 :=
  if (bits >>> 52) &&& 0x7FF == 0x7FF then none
  else if bits &&& 0x7FFFFFFFFFFFFFFF == 0 then some 0
  else some bits

/-- The IEEE order on binary64 values, read off the bits (sign and
magnitude): for two values that are not NaN, `fltKey a ≤ fltKey b` exactly
when `a ≤ b` in IEEE arithmetic. The unsigned order of the low 63 bits is the
order of magnitudes (subnormals, normals and ∞ alike), and both zeros have
key 0. Defined on bits, not through Lean's `Float` comparisons, so the
proofs can reason about it. -/
def fltKey (bits : UInt64) : Int :=
  let m : Int := (bits &&& 0x7FFFFFFFFFFFFFFF).toNat
  if bits >>> 63 == 0 then m else -m

/-! ## Exact values

A finite binary64 value is an integer number of units `2^-1074`: with
exponent field `e` and fraction `m`, a subnormal (`e = 0`) is `m` units and a
normal one `(2^52 + m) · 2^(e-1)` units. -/

/-- The units of a finite magnitude (the low 63 bits, below `infMag`). -/
def units (mg : Nat) : Nat :=
  if mg / 2 ^ 52 = 0 then mg % 2 ^ 52 else (2 ^ 52 + mg % 2 ^ 52) * 2 ^ (mg / 2 ^ 52 - 1)

/-- The exact value of a finite float, in units, from its key. -/
def keyVal (k : Int) : Int := if 0 ≤ k then (units k.toNat : Int) else -(units (-k).toNat : Int)

/-! ## Rounding (R-02-FLOAT-ROUNDING) -/

/-- Round a non-negative rational to an integer, ties to even. -/
def rne (x : Rat) : Nat :=
  let n := x.floor
  let r := x - n
  (if r < 1 / 2 then n else if 1 / 2 < r then n + 1 else if n % 2 = 0 then n else n + 1).toNat

/-- The exponent of the quantum (a power of two, in units) of the format's
values near `x ≥ 0`: `prec` significant bits below the leading bit of `x`,
never below the subnormal quantum. -/
def qexp (f : Fmt) (x : Rat) : Nat := max f.qmin (Nat.log2 x.floor.toNat + 1 - f.prec)

/-- `x ≥ 0` rounded to the nearest value of the format, ties to even, in
units, as if the exponent were unbounded above (overflow is `encPos`'s). -/
def rnd (f : Fmt) (x : Rat) : Nat :=
  let k := qexp f x
  rne (x / (2 : Rat) ^ k) * 2 ^ k

/-- The binary64 magnitude bits of `u` units: exponent field `s`, fraction
`u / 2^s - 2^52` (`s = 0`: a subnormal or the first binade). `u` must be on
the binary64 grid (every rounded value is). -/
def encMag (u : Nat) : Nat :=
  let s := Nat.log2 u - 52
  s * 2 ^ 52 + u / 2 ^ s

/-- A non-negative rounded magnitude as bits: `+∞` from the overflow
threshold up. -/
def encPos (f : Fmt) (u : Nat) : UInt64 :=
  if f.ovf ≤ u then UInt64.ofNat infMag else UInt64.ofNat (encMag u)

/-- The exact result `r` of an operation, rounded once to the format `f`
(R-02-FLOAT-ROUNDING) and encoded. An exact zero has the sign `zneg` (the
operation's rule for the sign of zero); a non-zero result keeps the sign of
`r`, also when its magnitude rounds to zero. -/
def fround (f : Fmt) (zneg : Bool) (r : Rat) : UInt64 :=
  if r = 0 then (if zneg then signBit else 0)
  else if 0 < r then encPos f (rnd f r)
  else encPos f (rnd f (-r)) + signBit

/-- The key (`fltKey`) of `encPos f u`: `+∞`'s from the overflow threshold up. -/
def posKey (f : Fmt) (u : Nat) : Int := if f.ovf ≤ u then (infMag : Int) else (encMag u : Int)

/-- The key of `fround f z r`: the rounded exact result, in the IEEE order. The proof
layer computes its float intervals with it (`IeeeSound.fltKey_fround`, `rkey_mono`). -/
def rkey (f : Fmt) (r : Rat) : Int := if 0 ≤ r then posKey f (rnd f r) else -posKey f (rnd f (-r))

/-- `2^1074`: one unit squared is `2^-1074` units. -/
def unitScale : Nat := 2 ^ 1074

/-! ## The operations (IEEE 754 §6, §7: NaN and ∞ rules) -/

/-- Negation flips the sign bit (adding `2^63` modulo `2^64` flips exactly that bit). -/
def fltNeg (b : UInt64) : UInt64 := b + signBit

def fltAdd (f : Fmt) (a b : UInt64) : UInt64 :=
  if fnan? a || fnan? b then nanBits
  else if finf? a then (if finf? b && fneg? a != fneg? b then nanBits else a)
  else if finf? b then b
  else
    -- an exact zero sum is `+0.0` unless both operands are `-0.0`
    fround f (a == signBit && b == signBit) ((keyVal (fltKey a) + keyVal (fltKey b) : Int) : Rat)

def fltSub (f : Fmt) (a b : UInt64) : UInt64 := fltAdd f a (fltNeg b)

def fltMul (f : Fmt) (a b : UInt64) : UInt64 :=
  if fnan? a || fnan? b then nanBits
  else if finf? a || finf? b then
    if (finf? a && fmag b == 0) || (finf? b && fmag a == 0) then nanBits
    else if fneg? a != fneg? b then UInt64.ofNat infMag + signBit else UInt64.ofNat infMag
  else
    fround f (fneg? a != fneg? b)
      (((keyVal (fltKey a) * keyVal (fltKey b) : Int) : Rat) / (unitScale : Rat))

def fltDiv (f : Fmt) (a b : UInt64) : UInt64 :=
  let s := fneg? a != fneg? b
  if fnan? a || fnan? b then nanBits
  else if finf? a then (if finf? b then nanBits else if s then UInt64.ofNat infMag + signBit else UInt64.ofNat infMag)
  else if finf? b then (if s then signBit else 0)
  else if fmag b == 0 then
    (if fmag a == 0 then nanBits else if s then UInt64.ofNat infMag + signBit else UInt64.ofNat infMag)
  else
    fround f s (((keyVal (fltKey a) * unitScale : Int) : Rat) / ((keyVal (fltKey b) : Int) : Rat))

/-- `a ** n` (R-00-REALPOW-1, `Math.power` with an `Integral` exponent): the
exact power `x^n` of the operand's exact value `x`, rounded once. In units of
`2^-1074` it is `x^n · 2^1074 / 2^(1074·n)`. A zero result keeps the sign of
an odd power of `-0.0`; `±∞` and NaN follow IEEE `pown`. -/
def fltPow (f : Fmt) (n : Nat) (a : UInt64) : UInt64 :=
  let s := fneg? a && n % 2 == 1
  if fnan? a then nanBits
  else if finf? a then
    (if n = 0 then fround f false (unitScale : Rat)
     else if s then UInt64.ofNat infMag + signBit else UInt64.ofNat infMag)
  else
    fround f s (((keyVal (fltKey a) ^ n * unitScale : Int) : Rat) / ((unitScale ^ n : Nat) : Rat))

/-- `a ** -n` for `n > 0` (R-00-REALPOW-1, `Math.power` with a negative `Integral`
exponent): the exact power `x^-n = 1 / x^n`, rounded once. In units of `2^-1074` it is
`2^(1074·(n+1)) / k^n` for the key value `k` of `x`. A zero base gives `±∞` (the sign of
an odd power of `-0.0`), an infinite base `±0`, NaN stays NaN (IEEE `pown`); the domain
`x <> 0.0` (R-17-MATH-4) keeps an accepted program off the zero base. -/
def fltPowNeg (f : Fmt) (n : Nat) (a : UInt64) : UInt64 :=
  let s := fneg? a && n % 2 == 1
  if fnan? a then nanBits
  else if finf? a then (if s then signBit else 0)
  else if fmag a == 0 then (if s then UInt64.ofNat infMag + signBit else UInt64.ofNat infMag)
  else
    fround f s ((((unitScale ^ (n + 1) : Nat) : Int) : Rat) / ((keyVal (fltKey a) ^ n : Int) : Rat))

/-- The largest finite value of the format, as bits (binary32 `(2 - 2^-23) · 2^127`). -/
def fltMaxBits : Fmt → UInt64
  | .single => 0x47EFFFFFE0000000
  | .double => 0x7FEFFFFFFFFFFFFF

/-- Is the binary64 value on the format's grid (a binary32 value, for
`single`)? Every value is a binary64 value. -/
def onGrid (f : Fmt) (b : UInt64) : Bool :=
  fnan? b || finf? b || fround f (fneg? b) ((keyVal (fltKey b) : Int) : Rat) == b

end Core

namespace Core

@[simp] theorem Fmt.ofDigits_digits (f : Fmt) : Fmt.ofDigits f.digits = f := by
  cases f <;> rfl

end Core
