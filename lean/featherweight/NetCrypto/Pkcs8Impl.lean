import NetCrypto.DerImpl
/-!
`standard_source/NetPkcs8/net_pkcs8.brava`: the PKCS#8 reader of a server
identity's private key (R-17-NET-15, finding #2242): `read_pkcs8`,
`key_algorithm`, `named_curve`, `ed25519_key` and `p256_key`, and the three
NetDer readers they call that `DerImpl` does not transcribe
(`integer_octets`, `bit_string`, `object_identifier`), transcribed statement
by statement. `tools/check_pkcs8.py` pins their statements and constants
(`NetCrypto/Pkcs8Source.lean`).

Reading of the source (as `DerImpl`):
* octets are `Nat`, lists 1-based through `getAt`; `fields[i]` of a list
  whose count the code has just checked is `fields[i - 1]?` with the `none`
  branch unreachable (it returns the failure the code would);
* `Result(PrivateKeyMaterial, Pkcs8Failure)` is `Except Failure Material`;
* the `for position in EC_KEY_FIELDS + 1..count(parts)` loop of `p256_key`
  is a fold over `parts.drop EC_KEY_FIELDS` with state `(next_tag,
  public_key)`, an `.error` an early `return`;
* the `for octet in bytes` loop of `object_identifier` is a fold with state
  `first_digit`, `none` an early `return NONE`;
* `UnusedBits'try(first)` is `none` above `UNUSED_LAST`, and
  `Byte(shift_left(Word64(1), unused) - 1)` is `2 ^ unused - 1` (below 128).
-/
namespace NetCrypto.Pkcs8Impl
open NetCrypto.DerImpl

/-! ### Constants -/

def TAG_BIT_STRING : Nat := 3
def TAG_OCTET_STRING : Nat := 4
def TAG_OID : Nat := 6
def UNUSED_LAST : Nat := 7
def ALL_ONES : Nat := 0xFF

def PRIVATE_KEY_OCTETS : Nat := 32
def P256_POINT_OCTETS : Nat := 65
def OID_EC_PUBLIC_KEY : List Nat := [0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01]
def OID_SECP256R1 : List Nat := [0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07]
def OID_ED25519 : List Nat := [0x2B, 0x65, 0x70]

def KEY_FIELDS : Nat := 3
def MAX_KEY_FIELDS : Nat := 4
def ALGORITHM_FIELDS : Nat := 2
def EC_KEY_FIELDS : Nat := 2
def MAX_EC_KEY_FIELDS : Nat := 4
def ATTRIBUTES_TAG : Nat := 0
def EC_PARAMETERS_TAG : Nat := 0
def VERSION_ZERO : List Nat := [0x00]
def EC_KEY_VERSION : List Nat := [0x01]
def UNCOMPRESSED : Nat := 0x04

/-! ### Types -/

inductive Kind | p256 | ed25519
  deriving DecidableEq, Repr

inductive Failure | malformed | unsupported
  deriving DecidableEq, Repr

structure Material where
  kind : Kind
  secret : List Nat
  publicKey : Option (List Nat)
  deriving DecidableEq, Repr

inductive KeyAlgorithm | p256 | ed25519 | other
  deriving DecidableEq, Repr

structure DerBits where
  octets : List Nat
  unused : Nat
  deriving DecidableEq, Repr

/-! ### NetDer readers -/

/-- `integer_octets(source, item)`. -/
def integerOctets (source : List Nat) (item : DerItem) : Option (List Nat) :=
  if !universal item TAG_INTEGER false then none
  else match valueBytes source item with
  | none => none
  | some bytes =>
    if bytes.length = 0 then none
    else if 1 < bytes.length then
      match getAt bytes 1, getAt bytes 2 with
      | some first, some second =>
        if (first = 0 ∧ second < CONTINUATION_BIT) ∨ (first = ALL_ONES ∧ CONTINUATION_BIT ≤ second) then none
        else some bytes
      | _, _ => none
    else some bytes

/-- `bit_and(last, mask)` of `bit_string`, `mask = 2 ^ unused - 1`. -/
def lastMask (last unused : Nat) : Nat := last &&& (2 ^ unused - 1)

/-- `bit_string(source, item)`. -/
def bitString (source : List Nat) (item : DerItem) : Option DerBits :=
  if !universal item TAG_BIT_STRING false then none
  else match valueBytes source item with
  | none => none
  | some bytes =>
    match getAt bytes 1 with
    | none => none
    | some first =>
      if UNUSED_LAST < first then none
      else
        let bits := right bytes (bytes.length - 1)
        if bits.length = 0 then
          if first ≠ 0 then none else some ⟨bits, first⟩
        else
          match getAt bits bits.length with
          | none => none
          | some last => if lastMask last first ≠ 0 then none else some ⟨bits, first⟩

/-- One iteration of the `for octet in bytes` loop of `object_identifier`. -/
def oidStep (st : Option Bool) (octet : Nat) : Option Bool :=
  match st with
  | none => none
  | some firstDigit => if firstDigit ∧ octet = CONTINUATION_BIT then none else some (decide (octet < CONTINUATION_BIT))

/-- `object_identifier(source, item)`. -/
def objectIdentifier (source : List Nat) (item : DerItem) : Option (List Nat) :=
  if !universal item TAG_OID false then none
  else match valueBytes source item with
  | none => none
  | some bytes =>
    if bytes.length = 0 then none
    else match bytes.foldl oidStep (some true) with
      | none => none
      | some firstDigit => if firstDigit then some bytes else none

/-! ### NetPkcs8 -/

/-- `named_curve(source, item)`. -/
def namedCurve (source : List Nat) (item : DerItem) : Option (List Nat) :=
  if !universal item TAG_OID false then none else objectIdentifier source item

/-- `key_algorithm(source, item)`. -/
def keyAlgorithm (source : List Nat) (item : DerItem) : Option KeyAlgorithm :=
  if !universal item TAG_SEQUENCE true then none
  else match boundedChildren source item ALGORITHM_FIELDS with
  | none => none
  | some parts =>
    if parts.length = 0 then none
    else match parts[0]? with
      | none => none
      | some first =>
        match objectIdentifier source first with
        | none => none
        | some oid =>
          if oid = OID_ED25519 then
            if parts.length ≠ 1 then none else some .ed25519
          else if oid = OID_EC_PUBLIC_KEY then
            if parts.length ≠ ALGORITHM_FIELDS then none
            else match parts[ALGORITHM_FIELDS - 1]? with
              | none => none
              | some second =>
                match namedCurve source second with
                | some curve => if curve = OID_SECP256R1 then some .p256 else some .other
                | none => some .other
          else some .other

/-- `ed25519_key(private_octets)`. -/
def ed25519Key (po : List Nat) : Except Failure Material :=
  match readDer po with
  | none => .error .malformed
  | some inner =>
    if !universal inner TAG_OCTET_STRING false then .error .malformed
    else match valueBytes po inner with
      | none => .error .malformed
      | some seed => if seed.length ≠ PRIVATE_KEY_OCTETS then .error .malformed else .ok ⟨.ed25519, seed, none⟩

/-- One iteration of the `for position in EC_KEY_FIELDS + 1..count(parts)`
loop of `p256_key`; state `(next_tag, public_key)`. -/
def p256Step (po : List Nat) (st : Except Failure (Nat × Option (List Nat))) (part : DerItem) :
    Except Failure (Nat × Option (List Nat)) :=
  match st with
  | .error e => .error e
  | .ok (nextTag, publicKey) =>
    if part.kind ≠ .contextTag ∨ !part.constructed ∨ part.tag < nextTag then .error .malformed
    else match boundedChildren po part 1 with
      | none => .error .malformed
      | some wrapped =>
        if wrapped.length ≠ 1 then .error .malformed
        else match wrapped[0]? with
          | none => .error .malformed
          | some content =>
            if part.tag = 0 then
              match namedCurve po content with
              | none => .error .malformed
              | some curve => if curve ≠ OID_SECP256R1 then .error .unsupported else .ok (part.tag + 1, publicKey)
            else if part.tag = 1 then
              match bitString po content with
              | none => .error .malformed
              | some bits =>
                if bits.unused ≠ 0 ∨ bits.octets.length ≠ P256_POINT_OCTETS then .error .malformed
                else match getAt bits.octets 1 with
                  | none => .error .malformed
                  | some head => if head ≠ UNCOMPRESSED then .error .malformed else .ok (part.tag + 1, some bits.octets)
            else .error .malformed

/-- `p256_key(private_octets)`. -/
def p256Key (po : List Nat) : Except Failure Material :=
  match readDer po with
  | none => .error .malformed
  | some inner =>
    if !universal inner TAG_SEQUENCE true then .error .malformed
    else match boundedChildren po inner MAX_EC_KEY_FIELDS with
      | none => .error .malformed
      | some parts =>
        if parts.length < EC_KEY_FIELDS then .error .malformed
        else match parts[0]?, parts[EC_KEY_FIELDS - 1]? with
          | some first, some second =>
            let version := integerOctets po first
            let scalar := if universal second TAG_OCTET_STRING false then valueBytes po second else none
            match version, scalar with
            | some v, some s =>
              if v ≠ EC_KEY_VERSION ∨ s.length ≠ PRIVATE_KEY_OCTETS then .error .malformed
              else match (parts.drop EC_KEY_FIELDS).foldl (p256Step po) (.ok (EC_PARAMETERS_TAG, none)) with
                | .error e => .error e
                | .ok (_, publicKey) => .ok ⟨.p256, s, publicKey⟩
            | _, _ => .error .malformed
          | _, _ => .error .malformed

/-- `read_pkcs8(der)`. -/
def readPkcs8 (der : List Nat) : Except Failure Material :=
  match readDer der with
  | none => .error .malformed
  | some root =>
    if !universal root TAG_SEQUENCE true then .error .malformed
    else match boundedChildren der root MAX_KEY_FIELDS with
      | none => .error .malformed
      | some fields =>
        if fields.length < KEY_FIELDS then .error .malformed
        else if KEY_FIELDS < fields.length then
          match fields[KEY_FIELDS]? with
          | some extra =>
            if extra.kind = .contextTag ∧ extra.tag = ATTRIBUTES_TAG ∧ extra.constructed = true then .error .unsupported
            else .error .malformed
          | none => .error .malformed
        else match fields[0]?, fields[1]?, fields[KEY_FIELDS - 1]? with
          | some f1, some f2, some f3 =>
            let version := integerOctets der f1
            let algorithm := keyAlgorithm der f2
            let po := if universal f3 TAG_OCTET_STRING false then valueBytes der f3 else none
            match version, algorithm, po with
            | some v, some a, some p =>
              if v ≠ VERSION_ZERO then .error .malformed
              else match a with
                | .p256 => p256Key p
                | .ed25519 => ed25519Key p
                | .other => .error .unsupported
            | _, _, _ => .error .malformed
          | _, _, _ => .error .malformed

end NetCrypto.Pkcs8Impl
