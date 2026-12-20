import Featherweight.Ieee
import Featherweight.Core

/-!
# The host-hardware gateways (finding #2032, rationale 27 section 8)

The float intrinsics of the `Math` package (`llvm_sqrt`, `llvm_fabs`, `llvm_floor`, `llvm_ceil`,
`llvm_trunc`, `llvm_round`, `llvm_fma`, `llvm_minnum`, `llvm_maxnum`) and the bit-pattern conversions
`f64_to_bits` / `bits_to_f64` are the host's instructions (LLVM intrinsics, a bitcast): the core has no
primitive for them. The translation reads each call as one gateway step named `Hardware.<intrinsic>`
(`Hardware.math_sqrt`, `Hardware.bitcast_i64_to_f64`, ...), declared with the intrinsic's signature, so
the oracle answers it like every gateway: the answer is adversarial input (finding #2050), and the
guard (`guardOracle`) refuses an answer outside the declared result type (a NaN, an infinity or
`-0.0` for a `Real64`, an integer outside `0..2^64-1` for a `BitPattern`), so every theorem holds
for every answer. No axiom is added: the entries below are the premises `featherweight run` answers
by the host's own instruction, and the only assumption the table states for each is the one a
reader may rely on when the answer is in range: what the operation computes. An implementation
that answers otherwise is the gateway's defect, not the proof's.

* `Hardware.bitcast_f64_to_i64 (x)`: the 64 bits of `x`, as an unsigned integer.
* `Hardware.bitcast_i64_to_f64 (n)`: the float whose 64 bits are `n` (`n < 2^64`).
* `Hardware.math_sqrt (x)`: the correctly rounded square root of `x >= 0.0`.
* `Hardware.math_fabs (x)`: `|x|`.
* `Hardware.math_floor`, `math_ceil`, `math_trunc`, `math_round (x)`: the integral value toward
  `-inf`, toward `+inf`, toward zero, to nearest with ties away from zero.
* `Hardware.math_fma (x, y, z)`: `x * y + z` rounded once.
* `Hardware.math_minnum`, `math_maxnum (x, y)`: the smaller, the larger.
-/

namespace Core

/-- The hardware gateways the translation declares, each with what the oracle's answer is assumed
to compute (rationale 27 section 8; a table, not an axiom). -/
def hardwareGateways : List (String × String) :=
  [ ("Hardware.bitcast_f64_to_i64", "the 64 bits of the float, as an unsigned integer"),
    ("Hardware.bitcast_i64_to_f64", "the float whose 64 bits are the argument"),
    ("Hardware.math_sqrt", "the correctly rounded square root"),
    ("Hardware.math_fabs", "the magnitude"),
    ("Hardware.math_floor", "the integral value toward -inf"),
    ("Hardware.math_ceil", "the integral value toward +inf"),
    ("Hardware.math_trunc", "the integral value toward zero"),
    ("Hardware.math_round", "the integral value to nearest, ties away from zero"),
    ("Hardware.math_fma", "x * y + z rounded once"),
    ("Hardware.math_minnum", "the smaller of two"),
    ("Hardware.math_maxnum", "the larger of two") ]

/-- A float value of binary64 from bits, `none` for a NaN or an infinity (a `Real64` holds neither),
`-0.0` read as `0.0` (`normFloat`). -/
def hwFloat (b : UInt64) : Option Val :=
  (normFloat b).map fun b' => .flt .double b'

/-- The host's answer to a hardware gateway: Lean's `Float` (the machine's own instruction) for the
unary operations and the bit conversions, the exact rational `x * y + z` rounded once for `fma`.
`none` where the host has no answer for the arguments (the run then ends in `ForeignFault`). -/
def hwAnswer (g : String) (vs : List Val) : Option Val :=
  match g, vs with
  | "Hardware.bitcast_f64_to_i64", [.flt _ b] => some (.int b.toNat)
  | "Hardware.bitcast_i64_to_f64", [.int n] =>
      if 0 ≤ n && n < 18446744073709551616 then hwFloat (UInt64.ofNat n.toNat) else none
  | "Hardware.math_sqrt", [.flt _ b] => hwFloat (Float.sqrt (Float.ofBits b)).toBits
  | "Hardware.math_fabs", [.flt _ b] => hwFloat (b &&& 0x7FFFFFFFFFFFFFFF)
  | "Hardware.math_floor", [.flt _ b] => hwFloat (Float.floor (Float.ofBits b)).toBits
  | "Hardware.math_ceil", [.flt _ b] => hwFloat (Float.ceil (Float.ofBits b)).toBits
  | "Hardware.math_trunc", [.flt _ b] =>
      let x := Float.ofBits b
      hwFloat (if x < 0.0 then Float.ceil x else Float.floor x).toBits
  | "Hardware.math_round", [.flt _ b] => hwFloat (Float.round (Float.ofBits b)).toBits
  | "Hardware.math_fma", [.flt _ a, .flt _ b, .flt _ c] =>
      if fnan? a || finf? a || fnan? b || finf? b || fnan? c || finf? c then none
      else
        hwFloat (fround .double false
          ((((keyVal (fltKey a) * keyVal (fltKey b) : Int) : Rat) / (unitScale : Rat))
            + ((keyVal (fltKey c) : Int) : Rat)))
  | "Hardware.math_minnum", [.flt _ a, .flt _ b] => some (.flt .double (if fltKey b < fltKey a then b else a))
  | "Hardware.math_maxnum", [.flt _ a, .flt _ b] => some (.flt .double (if fltKey a < fltKey b then b else a))
  | _, _ => none

end Core
