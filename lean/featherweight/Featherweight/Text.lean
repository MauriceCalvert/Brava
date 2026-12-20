/-
Featherweight Brava — default text of decimals, floats and code points (R-17-FORMAT-1..4).

`to_string` and every f-string interpolation print a value exactly: a decimal with exactly its
own number of places (and at least one, `5.0`), a float as the shortest decimal string that reads
back to the same value, in plain notation when the decimal exponent `n` of `0.d × 10^n` is in
`-6 < n <= 21` and scientific (`1.5e-7`, `1.0e+22`) otherwise, always with a decimal point, and a
code point as itself. Defined on exact values (`Rat`, `Nat`), like the arithmetic in `Ieee`; the
formatting never calls Lean's `Float.toString` or a platform `printf`.
-/
import Featherweight.Ieee

namespace Core

/-! ## Decimals (R-17-FORMAT-3) -/

/-- `n` as a string of exactly `w` digits (zero padded on the left). -/
def padDigits (w n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (w - s.length) '0') ++ s

/-- A decimal of `p` places holding `u` units of `10^-p`: all `p` places, and at least one
(`5.00`, `5.0` for `p = 0`), with a leading `-` when negative. -/
def fmtDec (u : Int) (p : Nat) : String :=
  let a := u.natAbs
  let ip := a / 10 ^ p
  let fp := a % 10 ^ p
  (if u < 0 then "-" else "") ++ toString ip ++ "." ++ (if p = 0 then "0" else padDigits p fp)

/-! ## Floats (R-17-FORMAT-2) -/

/-- Steps `k` up from `k` until `v * 10^k` reaches `1/10`. -/
def decExpGo (v : Rat) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k => if v * (10 : Rat) ^ k < 1 / 10 then decExpGo v fuel (k + 1) else k

/-- The decimal exponent `n` of `0.d × 10^n = v` for `v > 0`: the least `n` with `v < 10^n`. -/
def decExp (v : Rat) : Int :=
  if 1 ≤ v then ((toString v.floor.toNat).length : Int) else -((decExpGo v 400 0 : Nat) : Int)

/-- The decimal `D × 10^e` as a rational. -/
def decVal (D : Nat) (e : Int) : Rat :=
  if 0 ≤ e then ((D * 10 ^ e.toNat : Nat) : Rat) else (D : Rat) / ((10 ^ (-e).toNat : Nat) : Rat)

/-- The digits of the shortest decimal that rounds back to the magnitude `v` (exactly `u` units
of `2^-1074`) in the format `f`, and its exponent `n` (`v = 0.d × 10^n`). Tries `1, 2, …`
digits; at each, the two decimals either side of `v` (`D` and `D + 1` units of the last place),
and takes the first that reads back (`rnd f c = u`), the closer one when both do. -/
def shortest (f : Fmt) (u : Nat) (v : Rat) : String × Int :=
  let n := decExp v
  let rec go : Nat → Nat → String × Int
    | 0, _ => (toString (v * (10 : Rat) ^ 17 |>.floor.toNat), n)
    | fuel + 1, d =>
      let e : Int := n - d
      let D : Nat := (v / decVal 1 e).floor.toNat
      let c0 := decVal D e
      let c1 := decVal (D + 1) e
      let sc : Rat := ((2 ^ 1074 : Nat) : Rat)
      let ok0 := D ≠ 0 && rnd f (c0 * sc) == u
      let ok1 := rnd f (c1 * sc) == u
      let pick (D' : Nat) : String × Int :=
        -- `D'` may be `10^d` (carry): then it has `d + 1` digits and the exponent grows by one
        let s := toString D'
        (s, if s.length > d then n + 1 else n)
      if ok0 && ok1 then
        (if v - c0 < c1 - v then pick D else if c1 - v < v - c0 then pick (D + 1)
         else if D % 2 == 0 then pick D else pick (D + 1))
      else if ok0 then pick D
      else if ok1 then pick (D + 1)
      else go fuel (d + 1)
  go 18 1

/-- Drop trailing `0`s from a digit string (at least one digit stays). -/
def stripZeros (s : String) : String :=
  let l := s.toList.reverse.dropWhile (· == '0') |>.reverse
  if l.isEmpty then "0" else String.ofList l

/-- A finite float, given by its bits, in its default form. -/
def fmtFlt (f : Fmt) (b : UInt64) : String :=
  let neg := fneg? b
  let mg := fmag b
  let u := units mg
  let sign := if neg then "-" else ""
  if u = 0 then sign ++ "0.0"
  else
    let v : Rat := ((u : Nat) : Rat) / ((2 ^ 1074 : Nat) : Rat)
    let (ds, n) := shortest f u v
    let s := stripZeros ds
    let L : Int := s.length
    let body :=
      if -6 < n ∧ n ≤ 21 then
        if n ≤ 0 then "0." ++ String.ofList (List.replicate (-n).toNat '0') ++ s
        else if n < L then String.ofList (s.toList.take n.toNat) ++ "." ++ String.ofList (s.toList.drop n.toNat)
        else s ++ String.ofList (List.replicate (n - L).toNat '0') ++ ".0"
      else
        let ex := n - 1
        String.ofList (s.toList.take 1) ++ "." ++ (if L > 1 then String.ofList (s.toList.drop 1) else "0") ++ "e" ++ (if 0 ≤ ex then "+" else "-") ++
          toString ex.natAbs
    sign ++ body

/-! ## Code points -/

/-- A code point as the string of that one character (a surrogate cannot occur: the type
`CodePoint` excludes them, R-02-CODE-2). -/
def fmtCp (c : Int) : String := String.singleton (Char.ofNat c.toNat)

end Core

/-! ### Checks against the hardware's shortest round-trip printing (Ryū's results) -/
open Core in
#guard fmtDec 500 2 = "5.00"
open Core in
#guard fmtDec (-5) 1 = "-0.5"
open Core in
#guard fmtDec 5 0 = "5.0"
open Core in
#guard fmtDec 7 3 = "0.007"
open Core in
#guard fmtCp 65 = "A"
open Core in
#guard fmtFlt .double 0x3FF0000000000000 = "1.0"
open Core in
#guard fmtFlt .double 0x3FB999999999999A = "0.1"
open Core in
#guard fmtFlt .double 0xC004000000000000 = "-2.5"
open Core in
#guard fmtFlt .double 0x4097700000000000 = "1500.0"
open Core in
#guard fmtFlt .double 0x3EB0C6F7A0B5ED8D = "0.000001"
open Core in
#guard fmtFlt .double 0x4480F0CF064DD592 = "1.0e+22"
open Core in
#guard fmtFlt .double 0x3E8421F5F40D8376 = "1.5e-7"
open Core in
#guard fmtFlt .double 0 = "0.0"
open Core in
#guard fmtFlt .single 0x3FB99999A0000000 = "0.1"
open Core in
#guard fmtFlt .double 0x3FD5555555555555 = "0.3333333333333333"

-- the proofs treat the formatting as a black box: its value is never unfolded
attribute [irreducible] Core.fmtDec Core.fmtFlt Core.fmtCp
