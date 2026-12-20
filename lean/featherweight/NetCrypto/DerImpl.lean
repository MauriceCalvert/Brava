/-!
`standard_source/NetDer/net_der.brava`: the DER reader the TLS stack uses
for `rsa_public_key` (NetRsa) and `verify_ecdsa_sha256` (NetP256):
`read_der`, `read_item`, `read_identifier`, `read_tag_class`, `read_length`,
`children`, `bounded_children`, `universal`, `value_bytes` and
`unsigned_integer`, transcribed statement by statement.
`tools/check_der.py` pins their statements and constants
(`NetCrypto/DerSource.lean`).

Reading of the source:
* cursors (`DerCursor`, `1..MAX_LENGTH + 1`) and counts are `Nat`; Brava
  lists are 1-based, so `get(s, i)` is `s[i - 1]?` for `i ≥ 1` (`getAt`),
  `slice(s, a..b)` the elements `a` to `b`, `right(s, n)` the last `n`;
* Brava integer arithmetic is exact: the two comparisons with a difference
  (`width > limit - cursor`, `size.length > limit - size.after`) are taken in
  `Int`;
* `T'try(x)` is `none` outside `T`'s range (`DerTagNumber` `0..2^32 - 1`,
  `ElementCount` `0..MAX_LENGTH`, `DerCursor` `1..MAX_LENGTH + 1`);
* `bytes[first]` of `read_item` is in range by its guard
  (`first < limit ≤ count(bytes) + 1`, and every caller passes `first ≥ 1`);
  the model reads it with `getD 0`;
* the `while` loops are recursive functions, the `for _ in 1..width` loop
  of `read_length` is a fold over `1..width` with `none` for an early
  `return NONE`.
-/
namespace NetCrypto.DerImpl

/-! ### Constants -/

def MAX_LENGTH : Nat := 2 ^ 32
/-- `DerCursor'last`, `ElementCount'last`, `DerTagNumber'last`. -/
def CURSOR_LAST : Nat := MAX_LENGTH + 1
def ELEMENT_COUNT_LAST : Nat := MAX_LENGTH
def TAG_NUMBER_LAST : Nat := 4294967295

def TAG_INTEGER : Nat := 2
def TAG_SEQUENCE : Nat := 16
def CLASS_SHIFT : Nat := 6
def CONSTRUCTED_BIT : Nat := 0x20
def LOW_TAG_MASK : Nat := 0x1F
def HIGH_TAG_FORM : Nat := LOW_TAG_MASK
def CONTINUATION_BIT : Nat := 0x80
def LOW_SEVEN_MASK : Nat := 0x7F
def EOC_TAG : Nat := 0
def SHORT_LENGTH_LIMIT : Nat := 128
def LENGTH_RADIX : Nat := 256
def LONG_LENGTH_MAX_OCTETS : Nat := 4
def TAG_RADIX : Nat := 128
/-- `RSAPUBLICKEY_FIELDS` (NetRsa) and `ECDSA_COMPONENTS` (NetP256). -/
def FIELDS : Nat := 2

/-! ### Types -/

inductive DerClass
  | universalTag | applicationTag | contextTag | privateTag
  deriving DecidableEq, Repr

structure DerItem where
  kind : DerClass
  tag : Nat
  constructed : Bool
  first : Nat
  content : Nat
  after : Nat
  deriving DecidableEq, Repr

structure Identifier where
  kind : DerClass
  tag : Nat
  after : Nat

structure LengthField where
  length : Nat
  after : Nat

/-- `get(s, i)`: element `i` (1-based) or `NONE`. -/
def getAt (s : List Nat) (i : Nat) : Option Nat := if 1 ≤ i then s[i - 1]? else none

/-- `slice(s, a..b)`: elements `a` to `b`. -/
def slice (s : List Nat) (a b : Nat) : List Nat := (s.drop (a - 1)).take (b + 1 - a)

/-- `right(s, n)`: the last `n` elements. -/
def right (s : List Nat) (n : Nat) : List Nat := s.drop (s.length - n)

/-! ### Arithmetic of the source (pinned by `tools/check_der.py`) -/

/-- `shift_right(octet, CLASS_SHIFT)` of `read_tag_class`. -/
def typeCode (octet : Nat) : Nat := octet >>> CLASS_SHIFT
/-- `tag * TAG_RADIX + bit_and(octet, LOW_SEVEN_MASK)` of `read_identifier`. -/
def tagNext (tag octet : Nat) : Nat := tag * TAG_RADIX + (octet &&& LOW_SEVEN_MASK)
/-- `length * LENGTH_RADIX + octet` of `read_length`. -/
def lengthNext (length octet : Nat) : Nat := length * LENGTH_RADIX + octet
/-- `bit_and(initial, CONSTRUCTED_BIT) <> 0` of `read_item`. -/
def constructedOf (initial : Nat) : Bool := initial &&& CONSTRUCTED_BIT ≠ 0

/-! ### The model -/

/-- `read_tag_class(octet)`. -/
def readTagClass (octet : Nat) : DerClass :=
  let code := typeCode octet
  if code = 0 then .universalTag
  else if code = 1 then .applicationTag
  else if code = 2 then .contextTag
  else .privateTag

/-- The `while cursor < limit` loop of `read_identifier`. -/
def identifierLoop (bytes : List Nat) (kind : DerClass) (limit tag cursor : Nat) : Option Identifier :=
  if cursor < limit then
    match getAt bytes cursor with
    | none => none
    | some octet =>
      let next := tagNext tag octet
      if TAG_NUMBER_LAST < next then none
      else if octet < CONTINUATION_BIT then
        if next < HIGH_TAG_FORM then none else some ⟨kind, next, cursor + 1⟩
      else identifierLoop bytes kind limit next (cursor + 1)
  else none
termination_by limit - cursor

/-- `read_identifier(bytes, initial, start, limit)`. -/
def readIdentifier (bytes : List Nat) (initial start limit : Nat) : Option Identifier :=
  let kind := readTagClass initial
  let part := initial &&& LOW_TAG_MASK
  if part ≠ HIGH_TAG_FORM then some ⟨kind, part, start⟩
  else if limit ≤ start then none
  else match getAt bytes start with
    | none => none
    | some head => if head &&& LOW_SEVEN_MASK = 0 then none else identifierLoop bytes kind limit 0 start

/-- One iteration of the `for _ in 1..width` loop of `read_length`;
state `(length, cursor)`, `none` an early `return NONE`. -/
def lengthStep (bytes : List Nat) (start limit : Nat) (st : Option (Nat × Nat)) (_ : Nat) :
    Option (Nat × Nat) :=
  match st with
  | none => none
  | some (length, cursor) =>
    if limit ≤ cursor then none
    else match getAt bytes cursor with
      | none => none
      | some octet =>
        if cursor = start + 1 ∧ octet = 0 then none
        else
          let next := lengthNext length octet
          if ELEMENT_COUNT_LAST < next then none else some (next, cursor + 1)

/-- `read_length(bytes, start, limit)`. -/
def readLength (bytes : List Nat) (start limit : Nat) : Option LengthField :=
  if limit ≤ start then none
  else match getAt bytes start with
  | none => none
  | some initial =>
    let cursor := start + 1
    if initial < SHORT_LENGTH_LIMIT then some ⟨initial, cursor⟩
    else
      let width := initial &&& LOW_SEVEN_MASK
      if width = 0 ∨ LONG_LENGTH_MAX_OCTETS < width ∨ (limit : Int) - cursor < width then none
      else match (List.range' 1 width).foldl (lengthStep bytes start limit) (some (0, cursor)) with
        | none => none
        | some (length, cursor) => if length < SHORT_LENGTH_LIMIT then none else some ⟨length, cursor⟩

/-- `read_item(bytes, first, limit)`. -/
def readItem (bytes : List Nat) (first limit : Nat) : Option DerItem :=
  if limit ≤ first ∨ bytes.length + 1 < limit then none
  else
    let initial := (getAt bytes first).getD 0
    let following := first + 1
    match readIdentifier bytes initial following limit with
    | none => none
    | some tail =>
      if tail.kind = .universalTag ∧ tail.tag = EOC_TAG then none
      else match readLength bytes tail.after limit with
      | none => none
      | some size =>
        if (limit : Int) - size.after < size.length then none
        else
          let reached := size.after + size.length
          if 1 ≤ reached ∧ reached ≤ CURSOR_LAST then
            some ⟨tail.kind, tail.tag, constructedOf initial, first, size.after, reached⟩
          else none

/-- `read_der(bytes)`. -/
def readDer (bytes : List Nat) : Option DerItem :=
  let bound := bytes.length + 1
  match readItem bytes 1 bound with
  | none => none
  | some item => if item.after = bound then some item else none

/-! ### Progress of the readers (needed for the `children` loop) -/

theorem identifierLoop_after (bytes : List Nat) (kind : DerClass) (limit tag cursor : Nat) (id : Identifier)
    (h : identifierLoop bytes kind limit tag cursor = some id) : cursor < id.after ∧ HIGH_TAG_FORM ≤ id.tag := by
  rw [identifierLoop] at h
  split at h
  · split at h
    · exact absurd h (by simp)
    · dsimp only at h
      split at h
      · exact absurd h (by simp)
      · split at h
        · split at h
          · exact absurd h (by simp)
          · cases h; constructor <;> simp <;> omega
        · have := identifierLoop_after bytes kind limit _ _ id h
          omega
  · exact absurd h (by simp)
termination_by limit - cursor

theorem readIdentifier_after (bytes : List Nat) (initial start limit : Nat) (id : Identifier)
    (h : readIdentifier bytes initial start limit = some id) : start ≤ id.after := by
  unfold readIdentifier at h
  dsimp only at h
  split at h
  · cases h; simp
  · split at h
    · exact absurd h (by simp)
    · split at h
      · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · have := identifierLoop_after bytes _ limit 0 start id h; omega

theorem lengthFold_after (bytes : List Nat) (start limit : Nat) :
    ∀ (l : List Nat) (st : Option (Nat × Nat)) (x c' : Nat),
      l.foldl (lengthStep bytes start limit) st = some (x, c') → ∃ y c, st = some (y, c) ∧ c' = c + l.length := by
  intro l
  induction l with
  | nil => intro st x c' h; exact ⟨x, c', by simpa using h, by simp⟩
  | cons i l ih =>
    intro st x c' h
    simp only [List.foldl_cons] at h
    obtain ⟨y1, c1, h1, e1⟩ := ih _ x c' h
    unfold lengthStep at h1
    split at h1
    · exact absurd h1 (by simp)
    · rename_i length cursor
      split at h1
      · exact absurd h1 (by simp)
      · split at h1
        · exact absurd h1 (by simp)
        · split at h1
          · exact absurd h1 (by simp)
          · dsimp only at h1
            split at h1
            · exact absurd h1 (by simp)
            · simp only [Option.some.injEq, Prod.mk.injEq] at h1
              refine ⟨length, cursor, rfl, ?_⟩
              simp only [List.length_cons]; omega

theorem readLength_after (bytes : List Nat) (start limit : Nat) (r : LengthField)
    (h : readLength bytes start limit = some r) : start < r.after := by
  unfold readLength at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · dsimp only at h
      split at h
      · cases h; simp
      · split at h
        · exact absurd h (by simp)
        · split at h
          · exact absurd h (by simp)
          · rename_i length cursor hf
            obtain ⟨y, c, hs, hc⟩ := lengthFold_after bytes start limit _ _ _ _ hf
            simp only [Option.some.injEq, Prod.mk.injEq] at hs
            split at h
            · exact absurd h (by simp)
            · cases h; simp only; omega

theorem readItem_after (bytes : List Nat) (first limit : Nat) (item : DerItem)
    (h : readItem bytes first limit = some item) : first < item.after := by
  unfold readItem at h
  split at h
  · exact absurd h (by simp)
  · dsimp only at h
    split at h
    · exact absurd h (by simp)
    · rename_i tail ht
      have h1 := readIdentifier_after bytes _ _ _ _ ht
      split at h
      · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · rename_i size hs
          have h2 := readLength_after bytes _ _ _ hs
          split at h
          · exact absurd h (by simp)
          · split at h
            · cases h; simp only; omega
            · exact absurd h (by simp)

/-! ### `children` -/

/-- The `while scratch < parent.after` loop of `bounded_children`. -/
def childrenLoop (bytes : List Nat) (parent : DerItem) (limit scratch : Nat) (items : List DerItem) :
    Option (List DerItem) :=
  if scratch < parent.after then
    if limit ≤ items.length then none
    else match h : readItem bytes scratch parent.after with
      | none => none
      | some item => childrenLoop bytes parent limit item.after (items ++ [item])
  else some items
termination_by parent.after - scratch
decreasing_by have := readItem_after bytes scratch parent.after item h; omega

/-- `bounded_children(bytes, parent, limit)`. -/
def boundedChildren (bytes : List Nat) (parent : DerItem) (limit : Nat) : Option (List DerItem) :=
  if !parent.constructed ∨ parent.after < parent.content ∨ bytes.length + 1 < parent.after then none
  else childrenLoop bytes parent limit parent.content []

/-- `children(bytes, parent)`. -/
def children (bytes : List Nat) (parent : DerItem) : Option (List DerItem) :=
  boundedChildren bytes parent MAX_LENGTH

/-! ### Values -/

/-- `universal(item, tag, constructed)`. -/
def universal (item : DerItem) (tag : Nat) (constructed : Bool) : Bool :=
  item.kind = .universalTag && item.tag = tag && item.constructed = constructed

/-- `value_bytes(source, item)`. -/
def valueBytes (source : List Nat) (item : DerItem) : Option (List Nat) :=
  if item.after < item.content ∨ source.length + 1 < item.after then none
  else if item.content = item.after then some []
  else some (slice source item.content (item.after - 1))

/-- `unsigned_integer(source, item)`. -/
def unsignedInteger (source : List Nat) (item : DerItem) : Option (List Nat) :=
  if !universal item TAG_INTEGER false then none
  else match valueBytes source item with
  | none => none
  | some bytes =>
    match getAt bytes 1 with
    | none => none
    | some first =>
      if CONTINUATION_BIT ≤ first then none
      else if first = 0 ∧ 1 < bytes.length then
        match getAt bytes 2 with
        | none => none
        | some second => if second < CONTINUATION_BIT then none else some (right bytes (bytes.length - 1))
      else some bytes

/-! ### The common prefix of `rsa_public_key` and `verify_ecdsa_sha256` -/

/-- `read_der(encoded)`, `universal(top, TAG_SEQUENCE, TRUE)`,
`children(encoded, top)` with exactly `FIELDS` members, and
`unsigned_integer` of the first and the last: the octets of the two
integers, or `none` where the callers return `NONE` / `FALSE`. -/
def derPair (encoded : List Nat) : Option (List Nat × List Nat) :=
  match readDer encoded with
  | none => none
  | some top =>
    if !universal top TAG_SEQUENCE true then none
    else match children encoded top with
    | none => none
    | some members =>
      if members.length ≠ FIELDS then none
      else match members[0]?, members[FIELDS - 1]? with
        | some m1, some m2 =>
          match unsignedInteger encoded m1, unsignedInteger encoded m2 with
          | some a, some b => some (a, b)
          | _, _ => none
        | _, _ => none

end NetCrypto.DerImpl
