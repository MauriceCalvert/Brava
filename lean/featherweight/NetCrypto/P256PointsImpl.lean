import NetCrypto.MontgomeryImpl
import NetCrypto.DerImpl
import NetCrypto.Sha256Impl

/-!
Word-level transcriptions of the point functions of
`standard_source/NetP256/net_p256.brava` and of `verify_ecdsa_sha256`,
running on the Montgomery residues of
`standard_source/NetMontgomery/net_montgomery.brava`.

A residue is a little-endian list of 32-bit limbs (`List Nat`), a ring is
a `MontgomeryImpl.Mont`. The NetMontgomery functions reuse the existing
models (`multiplyWords`, `addMod`, `residueSubtract`, `reduce`, `subLoop`,
`decodeWords`, `MontgomeryRing.powerWords`, `MontgomeryImpl.fromBytes`,
`MontgomeryImpl.toBytes`, `P256Encode.zeroMask`); the ones not modelled
before (`limb_at`, `fit_words`, `select_words`, `residue_select`,
`residue_one`, `residue_zero`, `residue_add`, `from_bytes_reduced`) are
added here. As in the existing models, residue operands are at the ring
width (`fit_words` is the identity there, `P256PointsProof.fitWords_self`).

`tools/check_p256_points.py` pins the source statements of every function
modelled here and writes `NetCrypto/P256PointsSource.lean`, which states
that the translated `double_point` and `add_points` bodies and the source
constants are these definitions.
-/
namespace NetCrypto.P256PointsImpl

open NetCrypto.P256Words NetCrypto.P256Domain NetCrypto.P256Scalar NetCrypto.P256Encode
open NetCrypto.MontgomeryRing NetCrypto.MontgomeryBytes NetCrypto.MontgomeryImpl

local notation "radix" => (4294967296 : Nat)

/-! ### NetMontgomery -/

/-- `LIMB_MASK: Word64 = LIMB_RADIX - 1`. -/
def LIMB_MASK : Nat := radix - 1

/-- `limb_at(words, index)`: limb `index` (1-based), `ZERO` past the end. -/
def limbAtW (ws : List Nat) (index : Nat) : Nat := ws.getD (index - 1) 0

/-- `fit_words(words, width)`: the words when they already have the width,
otherwise limbs `1 .. width` read with `limb_at`. -/
def fitWords (ws : List Nat) (width : Nat) : List Nat :=
  if ws.length = width then ws else (List.range width).map fun i => limbAtW ws (i + 1)

/-- `select_words(left, right, width, flag)`: limb by limb,
`first xor ((first xor second) * enabled)` with `enabled = flag and 1`. -/
def selectWords (left right : List Nat) (width flag : Nat) : List Nat :=
  let leftWords := fitWords left width
  let rightWords := fitWords right width
  let enabled := flag &&& 1
  (List.range width).map fun i =>
    let first := limbAtW leftWords (i + 1) &&& LIMB_MASK
    let second := limbAtW rightWords (i + 1) &&& LIMB_MASK
    let difference := (first ^^^ second) * enabled
    (first ^^^ difference) % radix

/-- `residue_one(ring)`. -/
def residueOne (r : Mont) : List Nat := fitWords r.one r.width
/-- `residue_zero(ring)`: `zero_words(width)`. -/
def residueZero (r : Mont) : List Nat := zeros r.width
/-- `residue_add(ring, left, right)`: `add_mod` at the ring width. -/
def residueAdd (r : Mont) (a b : List Nat) : List Nat := addMod a b r.modulus
/-- `residue_subtract(ring, left, right)`. -/
def residueSub (r : Mont) (a b : List Nat) : List Nat := residueSubtract a b r.modulus
/-- `multiply(ring, lhs, rhs)`: `multiply_words` at the ring width. -/
def multiply (r : Mont) (a b : List Nat) : List Nat := multiplyWords r.factor r.modulus a b
/-- `residue_select(ring, left, right, flag)`. -/
def residueSelect (r : Mont) (a b : List Nat) (flag : Nat) : List Nat := selectWords a b r.width flag
/-- `residue_power(ring, base, exponent)`: `power_words`, from `residue_one(ring)`. -/
def residuePower (r : Mont) (base exponent : List Nat) : List Nat :=
  MontgomeryRing.powerWords r.factor r.modulus (residueOne r) base exponent

/-- `from_bytes_reduced(ring, value)`: at most `4 width` octets, reduced
once by `reduce`, then the `from_bytes` borrow test and the conversion. -/
def fromBytesReduced (r : Mont) (value : List Nat) : Option (List Nat) :=
  if r.width * 4 < value.length then none
  else
    let words := P256Words.reduce (decodeWords value r.width) r.modulus 0
    if (subLoop words r.modulus 0).2 = 0 then none
    else some (multiplyWords r.factor r.modulus words r.rr)

/-! ### NetP256 constants -/

def P256_SCALAR_BYTES : Nat := 32
def ECDSA_COMPONENTS : Nat := 2
def UNCOMPRESSED : Nat := 0x04
def SEC1_BYTES : Nat := 1 + 2 * P256_SCALAR_BYTES
def OCTET_BITS : Nat := 8
def ONE_OCTET : Nat := 1

def CURVE_B : List Nat := [0x5a, 0xc6, 0x35, 0xd8, 0xaa, 0x3a, 0x93, 0xe7, 0xb3, 0xeb, 0xbd, 0x55,
  0x76, 0x98, 0x86, 0xbc, 0x65, 0x1d, 0x06, 0xb0, 0xcc, 0x53, 0xb0, 0xf6,
  0x3b, 0xce, 0x3c, 0x3e, 0x27, 0xd2, 0x60, 0x4b]
def BASE_X : List Nat := [0x6b, 0x17, 0xd1, 0xf2, 0xe1, 0x2c, 0x42, 0x47, 0xf8, 0xbc, 0xe6, 0xe5,
  0x63, 0xa4, 0x40, 0xf2, 0x77, 0x03, 0x7d, 0x81, 0x2d, 0xeb, 0x33, 0xa0,
  0xf4, 0xa1, 0x39, 0x45, 0xd8, 0x98, 0xc2, 0x96]
def BASE_Y : List Nat := [0x4f, 0xe3, 0x42, 0xe2, 0xfe, 0x1a, 0x7f, 0x9b, 0x8e, 0xe7, 0xeb, 0x4a,
  0x7c, 0x0f, 0x9e, 0x16, 0x2b, 0xce, 0x33, 0x57, 0x6b, 0x31, 0x5e, 0xce,
  0xcb, 0xb6, 0x40, 0x68, 0x37, 0xbf, 0x51, 0xf5]
def PRIME_MINUS_TWO : List Nat := [0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff,
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfd]
def ORDER_MINUS_TWO : List Nat := [0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff,
  0xff, 0xff, 0xff, 0xff, 0xbc, 0xe6, 0xfa, 0xad, 0xa7, 0x17, 0x9e, 0x84,
  0xf3, 0xb9, 0xca, 0xc2, 0xfc, 0x63, 0x25, 0x4f]

/-! ### NetP256 point functions -/

/-- `JacobianPoint`: three residues. -/
structure WPoint where
  x : List Nat
  y : List Nat
  z : List Nat

/-- `square(ring, value)`. -/
def square (r : Mont) (a : List Nat) : List Nat := multiply r a a
/-- `twice(ring, value)`. -/
def twice (r : Mont) (a : List Nat) : List Nat := residueAdd r a a

/-- `choose_point(ring, left, right, flag)`. -/
def choosePoint (r : Mont) (l rt : WPoint) (flag : Nat) : WPoint :=
  ⟨residueSelect r l.x rt.x flag, residueSelect r l.y rt.y flag, residueSelect r l.z rt.z flag⟩

/-- `double_point(ring, point)`, line for line. -/
def doublePoint (r : Mont) (pt : WPoint) : WPoint :=
  let zz := square r pt.z
  let yy := square r pt.y
  let xy := multiply r pt.x yy
  let crossed := multiply r (residueSub r pt.x zz) (residueAdd r pt.x zz)
  let triple := residueAdd r (twice r crossed) crossed
  let fourXy := twice r (twice r xy)
  let nextX := residueSub r (square r triple) (twice r fourXy)
  let nextZ := residueSub r (residueSub r (square r (residueAdd r pt.y pt.z)) yy) zz
  let yyyy := square r yy
  let nextY := residueSub r (multiply r triple (residueSub r fourXy nextX)) (twice r (twice r (twice r yyyy)))
  ⟨nextX, nextY, nextZ⟩

/-- `add_points(ring, left, right)`, line for line. -/
def addPoints (r : Mont) (l rt : WPoint) : WPoint :=
  let leftZz := square r l.z
  let rightZz := square r rt.z
  let leftX := multiply r l.x rightZz
  let rightX := multiply r rt.x leftZz
  let leftY := multiply r l.y (multiply r rt.z rightZz)
  let rightY := multiply r rt.y (multiply r l.z leftZz)
  let difference := residueSub r rightX leftX
  let fourSquared := square r (twice r difference)
  let cubed := multiply r difference fourSquared
  let rise := twice r (residueSub r rightY leftY)
  let shifted := multiply r leftX fourSquared
  let nextX := residueSub r (residueSub r (square r rise) cubed) (twice r shifted)
  let nextY := residueSub r (multiply r rise (residueSub r shifted nextX)) (twice r (multiply r leftY cubed))
  let zSquare := square r (residueAdd r l.z rt.z)
  let zDiff := residueSub r (residueSub r zSquare leftZz) rightZz
  let nextZ := multiply r zDiff difference
  let ordinary : WPoint := ⟨nextX, nextY, nextZ⟩
  let equal := zeroMask difference &&& zeroMask rise
  let combined := choosePoint r ordinary (doublePoint r l) equal
  let combined := choosePoint r combined l (zeroMask rt.z)
  choosePoint r combined rt (zeroMask l.z)

/-- `scalar_multiply(ring, base, scalar)`: from `(one, one, zero)`, for each
octet and each `i in 0..OCTET_BITS - 1`, double, add the base, and keep the
sum when bit `OCTET_BITS - 1 - i` of the octet is set. -/
def scalarMultiply (r : Mont) (base : WPoint) (scalar : List Nat) : WPoint :=
  let zero := residueZero r
  let one := residueOne r
  scalar.foldl (fun result octet =>
    (List.range OCTET_BITS).foldl (fun result i =>
      let bit := (octet >>> (OCTET_BITS - 1 - i)) &&& ONE_OCTET
      let doubled := doublePoint r result
      let added := addPoints r doubled base
      choosePoint r doubled added bit) result) ⟨one, one, zero⟩

/-- `affine(ring, point)`: `NONE` when `zero_mask` reports `z = 0`; otherwise
`z^(p - 2)` by `residue_power`, and the two coordinates by `to_bytes`. -/
def affine (r : Mont) (pt : WPoint) : Option (List Nat × List Nat) :=
  if zeroMask pt.z = 1 then none
  else
    let inverse := residuePower r pt.z PRIME_MINUS_TWO
    let squared := square r inverse
    match toBytes r (multiply r pt.x squared) P256_SCALAR_BYTES,
        toBytes r (multiply r pt.y (multiply r squared inverse)) P256_SCALAR_BYTES with
    | some cx, some cy => some (cx, cy)
    | _, _ => none

/-! ### The domain, the public key and the verification -/

/-- `P256Domain`: the field and order rings, the residue of `b`, the base point. -/
structure Domain where
  field : Mont
  order : Mont
  curveB : List Nat
  base : WPoint

/-- `p256_domain()`. -/
def p256Domain : Option Domain :=
  match montgomery PRIME, montgomery ORDER with
  | some field, some order =>
    match fromBytes field CURVE_B, fromBytes field BASE_X, fromBytes field BASE_Y with
    | some coefficient, some baseX, some baseY =>
      some ⟨field, order, coefficient, ⟨baseX, baseY, residueOne field⟩⟩
    | _, _, _ => none
  | _, _ => none

/-- `public_key_point(domain, peer)`. `peer[1]` is read only when the count
test passed (`or` short-circuits), so it is the first octet. -/
def publicKeyPoint (d : Domain) (peer : List Nat) : Option WPoint :=
  if peer.length ≠ SEC1_BYTES ∨ peer.headD 0 ≠ UNCOMPRESSED then none
  else
    match fromBytes d.field (DerImpl.slice peer 2 (P256_SCALAR_BYTES + 1)),
        fromBytes d.field (DerImpl.right peer P256_SCALAR_BYTES) with
    | some cx, some cy =>
      let xx := square d.field cx
      let xxx := multiply d.field cx xx
      let tripled := residueAdd d.field (twice d.field cx) cx
      let onCurve := residueAdd d.field (residueSub d.field xxx tripled) d.curveB
      if square d.field cy ≠ onCurve then none
      else some ⟨cx, cy, residueOne d.field⟩
    | _, _ => none

/-- `sha_256(data)` of `standard_source/Hash/hash.brava`:
`Digest(bytes = sha_256_bytes(data))`; the digest octets. -/
def sha256 (data : List Nat) : List Nat := Sha256Impl.sha256Bytes data

/-- `verify_ecdsa_sha256(domain, peer, message, signature)`. The DER
statements (`read_der`, `universal`, `children`, the member count,
`unsigned_integer` of `parts[1]` and `parts[ECDSA_COMPONENTS]`) are
`DerImpl.derPair`; the source tests `signer?` in the same `if` as `top?`,
and every failing branch returns `FALSE`. -/
def verifyEcdsaWith (d : Domain) (peer message signature : List Nat) : Bool :=
  match publicKeyPoint d peer, DerImpl.derPair signature with
  | some signer, some (rawR, rawS) =>
    match fromBytes d.order rawR, fromBytes d.order rawS with
    | some componentR, some componentS =>
      if zeroMask componentR = 1 ∨ zeroMask componentS = 1 then false
      else
        let hashed := sha256 message
        match fromBytesReduced d.order hashed with
        | none => false
        | some digest =>
          let inverse := residuePower d.order componentS ORDER_MINUS_TWO
          match toBytes d.order (multiply d.order digest inverse) P256_SCALAR_BYTES,
              toBytes d.order (multiply d.order componentR inverse) P256_SCALAR_BYTES with
          | some uFirst, some uSecond =>
            let first := scalarMultiply d.field d.base uFirst
            let second := scalarMultiply d.field signer uSecond
            match affine d.field (addPoints d.field first second) with
            | none => false
            | some sum =>
              match fromBytesReduced d.order sum.1 with
              | some coordinate => coordinate == componentR
              | none => false
          | _, _ => false
    | _, _ => false
  | _, _ => false

/-- `verify_ecdsa_sha256` on the domain `p256_domain()` builds. -/
def verifyEcdsa (peer message signature : List Nat) : Bool :=
  match p256Domain with
  | none => false
  | some d => verifyEcdsaWith d peer message signature

end NetCrypto.P256PointsImpl
