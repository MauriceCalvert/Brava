/-!
Bounds and framing logic of the Net wire codecs (finding #1986), transcribed
statement by statement from the Brava source and proved here.
`tools/check_net_codecs.py` pins the transcribed statements and constants
(`NetCrypto/NetCodecSource.lean`).

* `standard_source/NetDns/net_dns.brava`, `decode_name`: the compression
  pointer traversal. **`nameLoop_stable`**: from the initial state the
  `while at <= size` loop ends within `NAME_STEPS` = 144 iterations whatever
  the packet: running it with any larger budget gives the same result.
  **`decodeName_after`**: an accepted name ends inside the packet and after
  its start, so every caller's cursor advances and stays in bounds.
* `standard_source/NetHttpBody/net_http_body.brava`, `hex_value` and
  `decode_chunk_size`: **`decodeChunkSize_valid`**: a chunk-size line is
  `ChunkSizeValid n` exactly when its leading hexadecimal digits (RFC 9112
  section 7.1, `HEXDIG`, either case) number 1 to 16, their value is at most
  64 MiB, the extension part is at most 1 KiB and valid, and then `n` is
  that value. **`decodeChunkSize_bound`**: `n ≤ 64 MiB`.
* The payload branch of `read_body`: **`payloadStep_framed`**: for a fixed
  or chunked payload, once the header admitted it (`total + remaining ≤
  64 MiB`, `chunkHeader_bound`), every step copies `min(remaining,
  available)` input octets, accounts them in `total`, keeps the invariant
  and never returns `BodyLimitExceeded` or `BodyMalformed`.
  **`payloadStep_close`**: a close-delimited payload stops with
  `BodyLimitExceeded` exactly when the input would take the total past
  64 MiB. So the decoded body never exceeds `MAX_HTTP_BODY_BYTES`.
* `standard_source/NetHttpResponse/net_http_response.brava`,
  `length_digits` and the `Content-Length` loop of `choose_frame`:
  **`lengthDigits_value`**: a normalised length has only digits and the
  decimal value of the field; so two values that normalise to the same text
  have the same value (`lengthDigits_same_value`), which is the rule that
  repeated `Content-Length` values must agree. **`decimalLoop_spec`**: the
  size is the decimal value when it is at most 64 MiB, else
  `ExcessiveBody`.

Reading of the source:
* counts, cursors and octets are `Nat`; Brava lists are 1-based, so
  `get(s, i)` is `s[i - 1]?` for `i ≥ 1` (`getAt`);
* Brava integer arithmetic is exact; `T'try(x)` is `none` outside `T`'s
  range, so an expression that could go negative (`size * 10 + code - 48`,
  `remaining - size`, `cursor + size - 1`) is taken in `Int`;
* `name` is the text built so far; `dns_character` is a parameter `ch`
  (any octet to a nonempty text), since the bounds do not depend on it;
* `valid_extensions` is a parameter `validExt` of the chunk-size model;
* a `for` loop is a recursive function over its list, the `while` loop of
  `decode_name` a step function iterated with a budget (`nameLoop`).
-/
namespace NetCrypto.NetCodec

/-! ### Constants -/

/-- `Offset'last` (`type Offset is 1..65_536`). -/
def OFFSET_LAST : Nat := 65536
/-- `PointerHops'last` (`type PointerHops is 0..16`). -/
def POINTER_HOPS_LAST : Nat := 16
/-- `ExpandedLength'first` and `'last` (`type ExpandedLength is 1..255`). -/
def EXPANDED_FIRST : Nat := 1
def EXPANDED_LAST : Nat := 255
/-- `QUESTION_OFFSET = HEADER_BYTES + 1`, `HEADER_BYTES = 12`. -/
def QUESTION_OFFSET : Nat := 13
def POINTER_OCTET_START : Nat := 0xC0
/-- `IP_OCTET_BASE` (NetAddress). -/
def IP_OCTET_BASE : Nat := 256
def MAX_LABEL_OCTETS : Nat := 63
def DNS_WORD_OCTETS : Nat := 2
/-- `IP_ZERO_OCTET` (NetAddress). -/
def IP_ZERO_OCTET : Nat := 0
/-- `ElementCount'last` = `MAX_LENGTH`. -/
def MAX_LENGTH : Nat := 2 ^ 32
def DOT : Nat := 46

/-- `HttpBodyCount'last` = `MAX_HTTP_BODY_BYTES` = 64 MiB. -/
def BODY_LAST : Nat := 64 * 1024 * 1024
/-- `ChunkDigits'last` = `MAX_HTTP_CHUNK_SIZE_DIGITS`. -/
def CHUNK_DIGITS_LAST : Nat := 16
def MAX_HTTP_CHUNK_EXTENSION_BYTES : Nat := 1024
def HEX_RADIX : Nat := 16
def DECIMAL_RADIX : Nat := 10
def ZERO : Nat := 0x30
def NINE : Nat := 0x39
def UPPER_A : Nat := 0x41
def UPPER_F : Nat := 0x46
def LOWER_A : Nat := 0x61
def LOWER_F : Nat := 0x66
def FIRST_HEX_LETTER : Nat := 10

/-- `get(s, i)`: element `i` (1-based) or `NONE`. -/
def getAt (s : List Nat) (i : Nat) : Option Nat := if 1 ≤ i then s[i - 1]? else none

/-- `right(s, n)`: the last `n` elements. -/
def right (s : List Nat) (n : Nat) : List Nat := s.drop (s.length - n)

/-- `slice(s, a..b)`: elements `a` to `b`. -/
def slice (s : List Nat) (a b : Nat) : List Nat := (s.drop (a - 1)).take (b + 1 - a)

/-! ## DNS: `decode_name` -/

structure WireName where
  name : List Nat
  after : Nat
  deriving DecidableEq, Repr

/-- The variables of the `while` loop. -/
structure NameState where
  name : List Nat
  at_ : Nat
  resume : Option Nat
  ceiling : Nat
  hops : Nat
  expanded : Nat

inductive NameStep
  | done (result : Option WireName)
  | next (state : NameState)

/-- `for relative in Byte(1)..tag`: copy the label octets after `at`. -/
def labelLoop (packet : List Nat) (ch : Nat → List Nat) (at_ : Nat) :
    List Nat → List Nat → Option (List Nat)
  | [], name => some name
  | relative :: rest, name =>
    let position := at_ + relative
    if position ≤ MAX_LENGTH then
      match getAt packet position with
      | none => none
      | some member => labelLoop packet ch at_ rest (name ++ ch member)
    else none

/-- `resume` after a pointer: kept, or `Offset'try(at + DNS_WORD_OCTETS)`. -/
def resumeAfter (resume : Option Nat) (at_ : Nat) : Option (Option Nat) :=
  match resume with
  | some r => some (some r)
  | none => if at_ + DNS_WORD_OCTETS ≤ OFFSET_LAST then some (some (at_ + DNS_WORD_OCTETS)) else none

/-- `target: Offset = Offset(...)`: the offset a compression pointer names. -/
abbrev pointerTarget (tag low : Nat) : Nat := (tag - POINTER_OCTET_START) * IP_OCTET_BASE + low + 1

/-- One iteration of the `while at <= size` loop of `decode_name`. -/
def nameStep (packet : List Nat) (ch : Nat → List Nat) (size : Nat) (s : NameState) : NameStep :=
  if s.at_ ≤ size then
    match getAt packet s.at_ with
    | none => .done none
    | some tag =>
      if tag = IP_ZERO_OCTET then
        match s.resume with
        | some r => .done (some ⟨s.name, r⟩)
        | none => if s.at_ + 1 ≤ OFFSET_LAST then .done (some ⟨s.name, s.at_ + 1⟩) else .done none
      else if POINTER_OCTET_START ≤ tag then
        if size ≤ s.at_ ∨ s.ceiling ≤ s.at_ ∨ s.hops = POINTER_HOPS_LAST then .done none
        else
          match getAt packet (s.at_ + 1) with
          | none => .done none
          | some low =>
            let target := pointerTarget tag low
            if target < QUESTION_OFFSET ∨ s.at_ ≤ target then .done none
            else
              match resumeAfter s.resume s.at_ with
              | none => .done none
              | some resume =>
                .next { s with resume := resume, hops := s.hops + 1, ceiling := s.at_, at_ := target }
      else
        if MAX_LABEL_OCTETS < tag ∨ size < s.at_ + tag ∨ EXPANDED_LAST < s.expanded + tag + 1 then .done none
        else
          let dotted := if 0 < s.name.length then s.name ++ [DOT] else s.name
          match labelLoop packet ch s.at_ (List.range' 1 tag) dotted with
          | none => .done none
          | some name =>
            if s.expanded + tag + 1 ≤ EXPANDED_LAST ∧ s.at_ + tag + 1 ≤ OFFSET_LAST then
              .next { s with name := name, expanded := s.expanded + tag + 1, at_ := s.at_ + tag + 1 }
            else .done none
  else .done none

/-- The loop, run for at most `budget` iterations (`none` once it runs out). -/
def nameLoop (packet : List Nat) (ch : Nat → List Nat) (size : Nat) : Nat → NameState → Option WireName
  | 0, _ => none
  | budget + 1, s =>
    match nameStep packet ch size s with
    | .done r => r
    | .next s' => nameLoop packet ch size budget s'

/-- The iterations left from a state: one per remaining pointer hop, one per
two octets of remaining expanded length (a label adds at least two), and the
final one. -/
def stepBound (s : NameState) : Nat := (POINTER_HOPS_LAST - s.hops) + (EXPANDED_LAST - s.expanded) / 2 + 1

/-- The loop invariant the bound needs (the ranges of `PointerHops` and `ExpandedLength`). -/
def NameInv (s : NameState) : Prop := s.hops ≤ POINTER_HOPS_LAST ∧ EXPANDED_FIRST ≤ s.expanded ∧ s.expanded ≤ EXPANDED_LAST

def initialState (start size : Nat) : NameState :=
  { name := [], at_ := start, resume := none, ceiling := size + 1, hops := 0, expanded := EXPANDED_FIRST }

/-- `NAME_STEPS`: the bound from the initial state. -/
def NAME_STEPS : Nat := 144

theorem stepBound_initial (start size : Nat) : stepBound (initialState start size) = NAME_STEPS := by
  simp [stepBound, initialState, POINTER_HOPS_LAST, EXPANDED_LAST, EXPANDED_FIRST, NAME_STEPS]

/-- `decode_name(packet, start)`. -/
def decodeName (packet : List Nat) (ch : Nat → List Nat) (start : Nat) : Option WireName :=
  let size := packet.length
  if (1 ≤ start ∧ start ≤ OFFSET_LAST) ∧ size + 1 ≤ OFFSET_LAST ∧ ¬ size < start then
    nameLoop packet ch size NAME_STEPS (initialState start size)
  else none

theorem resumeAfter_some {resume r : Option Nat} {at_ : Nat} (h : resumeAfter resume at_ = some r) :
    (∀ x, resume = some x → r = some x) ∧ (resume = none → r = some (at_ + DNS_WORD_OCTETS)) := by
  unfold resumeAfter at h
  split at h
  · cases h; simp
  · split at h
    · cases h; simp
    · cases h

theorem resumeAfter_ne_none {resume : Option Nat} {at_ : Nat} : resumeAfter resume at_ ≠ some none := by
  unfold resumeAfter
  split
  · simp
  · split <;> simp

/-- What a step that continues does: follow a pointer strictly backward, or
pass one label of 1 to 63 octets inside the packet. -/
theorem nameStep_next_cases {packet ch size} {s s' : NameState} (h : nameStep packet ch size s = .next s') :
    (s'.at_ < s.at_ ∧ QUESTION_OFFSET ≤ s'.at_ ∧ s.at_ < size ∧ s.at_ < s.ceiling ∧
      s.hops ≠ POINTER_HOPS_LAST ∧ s'.hops = s.hops + 1 ∧ s'.ceiling = s.at_ ∧ s'.expanded = s.expanded ∧
      resumeAfter s.resume s.at_ = some s'.resume) ∨
    (∃ tag, s'.at_ = s.at_ + tag + 1 ∧ s'.expanded = s.expanded + tag + 1 ∧ 1 ≤ tag ∧
      tag ≤ MAX_LABEL_OCTETS ∧ s.at_ + tag ≤ size ∧ s.expanded + tag + 1 ≤ EXPANDED_LAST ∧
      s'.hops = s.hops ∧ s'.resume = s.resume ∧ s'.ceiling = s.ceiling) := by
  unfold nameStep at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; left
       simp only [QUESTION_OFFSET, POINTER_HOPS_LAST, pointerTarget] at *
       exact ⟨by omega, by omega, by omega, by omega, by omega, (by first | rfl | trivial | simp), (by first | rfl | trivial | simp), (by first | rfl | trivial | simp), by assumption⟩)
    | (cases h; right
       simp only [IP_ZERO_OCTET, POINTER_OCTET_START, MAX_LABEL_OCTETS, EXPANDED_LAST] at *
       exact ⟨_, (by first | rfl | trivial | simp), (by first | rfl | trivial | simp), by omega, by omega, by omega, by omega, (by first | rfl | trivial | simp), (by first | rfl | trivial | simp), (by first | rfl | trivial | simp)⟩)

/-- A step that continues keeps the invariant and lowers the bound. -/
theorem nameStep_next {packet ch size} {s s' : NameState} (hinv : NameInv s)
    (h : nameStep packet ch size s = .next s') : NameInv s' ∧ stepBound s' < stepBound s := by
  unfold NameInv stepBound at *
  rcases nameStep_next_cases h with ⟨_, _, _, _, h5, h6, _, h8, _⟩ | ⟨tag, _, h2, h3, _, _, h6, h7, _, _⟩
  · simp only [POINTER_HOPS_LAST, EXPANDED_LAST, EXPANDED_FIRST] at *
    omega
  · simp only [POINTER_HOPS_LAST, EXPANDED_LAST, EXPANDED_FIRST] at *
    omega

/-- The budget does not matter once it covers the bound: the loop ends by
itself within `stepBound` iterations. -/
theorem nameLoop_stable {packet ch size} :
    ∀ (b c : Nat) (s : NameState), NameInv s → stepBound s ≤ b → stepBound s ≤ c →
      nameLoop packet ch size b s = nameLoop packet ch size c s := by
  intro b
  induction b with
  | zero => intro c s _ hb _; simp [stepBound] at hb
  | succ b ih =>
    intro c s hinv hb hc
    cases c with
    | zero => simp [stepBound] at hc
    | succ c =>
      simp only [nameLoop]
      cases hstep : nameStep packet ch size s with
      | done r => rfl
      | next s' =>
        obtain ⟨hinv', hlt⟩ := nameStep_next hinv hstep
        exact ih c s' hinv' (by omega) (by omega)

/-- **The traversal bound.** `decode_name` decides within `NAME_STEPS` = 144
iterations of its loop, whatever the packet and its pointers: any larger
budget gives the same result. -/
theorem decodeName_steps (packet : List Nat) (ch : Nat → List Nat) (start extra : Nat) :
    nameLoop packet ch packet.length (NAME_STEPS + extra) (initialState start packet.length) =
      nameLoop packet ch packet.length NAME_STEPS (initialState start packet.length) := by
  apply nameLoop_stable
  · simp [NameInv, initialState, POINTER_HOPS_LAST, EXPANDED_FIRST, EXPANDED_LAST]
  · rw [stepBound_initial]; omega
  · rw [stepBound_initial]; exact Nat.le_refl _

/-- The position invariant: the cursor stays at or after `start` until the
first pointer, a recorded resume point lies after `start` and inside the
packet. -/
def PosInv (start size : Nat) (s : NameState) : Prop :=
  1 ≤ s.at_ ∧ (s.resume = none → start ≤ s.at_) ∧ (∀ r, s.resume = some r → start < r ∧ r ≤ size + 1)

/-- What a step that ends with a name returns. -/
theorem nameStep_done_cases {packet ch size} {s : NameState} {w : WireName}
    (h : nameStep packet ch size s = .done (some w)) :
    s.at_ ≤ size ∧ ((∃ r, s.resume = some r ∧ w.after = r) ∨ (s.resume = none ∧ w.after = s.at_ + 1)) := by
  unfold nameStep at h
  dsimp only at h
  repeat' split at h
  all_goals (first | (cases h; done) | skip)
  · cases h; rename_i r hr; exact ⟨by omega, Or.inl ⟨r, hr, rfl⟩⟩
  · cases h; rename_i hr _; exact ⟨by omega, Or.inr ⟨hr, rfl⟩⟩

theorem nameStep_pos {packet ch size start} {s : NameState} (hp : PosInv start size s) :
    (∀ s', nameStep packet ch size s = .next s' → PosInv start size s') ∧
    (∀ w, nameStep packet ch size s = .done (some w) → start < w.after ∧ w.after ≤ size + 1) := by
  obtain ⟨hat, hnone, hsome⟩ := hp
  constructor
  · intro s' h
    rcases nameStep_next_cases h with ⟨h1, h2, h3, _, _, _, _, _, h9⟩ | ⟨tag, h1, _, _, _, h5, _, _, h8, _⟩
    · have hr := resumeAfter_some h9
      refine ⟨by simp [QUESTION_OFFSET] at h2; omega, by intro hn; rw [hn] at h9; exact absurd h9 resumeAfter_ne_none, ?_⟩
      intro r hr'
      cases hres : s.resume
      · have := hr.2 hres
        rw [hr'] at this; cases this
        have := hnone hres
        simp [DNS_WORD_OCTETS]; omega
      · rename_i x
        have := hr.1 x hres
        rw [hr'] at this; cases this
        exact hsome _ hres
    · refine ⟨by omega, ?_, ?_⟩
      · intro hn; rw [h8] at hn; have := hnone hn; omega
      · intro r hr; rw [h8] at hr; exact hsome r hr
  · intro w h
    obtain ⟨hle, ⟨r, hr, hw⟩ | ⟨hr, hw⟩⟩ := nameStep_done_cases h
    · rw [hw]; exact hsome r hr
    · rw [hw]; have := hnone hr; omega

theorem nameLoop_after {packet ch size start} :
    ∀ (b : Nat) (s : NameState) (w : WireName), PosInv start size s →
      nameLoop packet ch size b s = some w → start < w.after ∧ w.after ≤ size + 1 := by
  intro b
  induction b with
  | zero => intro s w _ h; simp [nameLoop] at h
  | succ b ih =>
    intro s w hp h
    simp only [nameLoop] at h
    have hstep := nameStep_pos (packet := packet) (ch := ch) hp
    cases hs : nameStep packet ch size s with
    | done r =>
      rw [hs] at h
      cases r with
      | none => cases h
      | some w' => cases h; exact hstep.2 w hs
    | next s' =>
      rw [hs] at h
      exact ih s' w (hstep.1 s' hs) h

/-- An accepted name ends after its start and inside the packet. -/
theorem decodeName_after (packet : List Nat) (ch : Nat → List Nat) (start : Nat) (w : WireName)
    (h : decodeName packet ch start = some w) : start < w.after ∧ w.after ≤ packet.length + 1 := by
  unfold decodeName at h
  dsimp only at h
  split at h
  · rename_i hc
    apply nameLoop_after NAME_STEPS (initialState start packet.length) w _ h
    refine ⟨by simp [initialState]; omega, by simp [initialState], by simp [initialState]⟩
  · cases h

/-! ## HTTP: `hex_value` and `decode_chunk_size` -/

/-- `hex_value(octet)`. -/
def hexValue (octet : Nat) : Option Nat :=
  if octet ≥ ZERO ∧ octet ≤ NINE then some (octet - ZERO)
  else if octet ≥ UPPER_A ∧ octet ≤ UPPER_F then some (octet - UPPER_A + FIRST_HEX_LETTER)
  else if octet ≥ LOWER_A ∧ octet ≤ LOWER_F then some (octet - LOWER_A + FIRST_HEX_LETTER)
  else none

/-- RFC 5234 `HEXDIG` read case-insensitively (RFC 9112 section 7.1): the
octets of `0-9`, `A-F`, `a-f` and their values. -/
def hexdig (octet : Nat) : Option Nat :=
  if 48 ≤ octet ∧ octet ≤ 57 then some (octet - 48)
  else if 65 ≤ octet ∧ octet ≤ 70 then some (octet - 55)
  else if 97 ≤ octet ∧ octet ≤ 102 then some (octet - 87)
  else none

theorem hexValue_eq (octet : Nat) : hexValue octet = hexdig octet := by
  unfold hexValue hexdig
  simp only [ZERO, NINE, UPPER_A, UPPER_F, LOWER_A, LOWER_F, FIRST_HEX_LETTER, ge_iff_le]
  by_cases h1 : 48 ≤ octet ∧ octet ≤ 57
  · simp [h1]
  · by_cases h2 : 65 ≤ octet ∧ octet ≤ 70
    · simp [h1, h2]; omega
    · by_cases h3 : 97 ≤ octet ∧ octet ≤ 102
      · simp [h1, h2, h3]; omega
      · simp [h1, h2, h3]

theorem hexValue_lt {octet d : Nat} (h : hexValue octet = some d) : d < 16 := by
  rw [hexValue_eq] at h
  unfold hexdig at h
  split at h
  · cases h; omega
  · split at h
    · cases h; omega
    · split at h
      · cases h; omega
      · cases h

inductive ChunkSize
  | valid (size : Nat)
  | invalid
  | excessive
  deriving DecidableEq, Repr

/-- `next: @HttpBodyCount = HttpBodyCount'try(...)` of `decode_chunk_size`. -/
abbrev hexNext (size digit : Nat) : Nat := size * HEX_RADIX + digit

/-- The `for octet in line` loop: `none` is the early `return ChunkSizeExcessive`,
otherwise the final `(size, digit_count, excessive)`. -/
def digitLoop : List Nat → Nat → Nat → Bool → Option (Nat × Nat × Bool)
  | [], size, count, excessive => some (size, count, excessive)
  | octet :: rest, size, count, excessive =>
    match hexValue octet with
    | none => some (size, count, excessive)
    | some digit =>
      if count = CHUNK_DIGITS_LAST then none
      else
        let next := hexNext size digit
        if next ≤ BODY_LAST then digitLoop rest next (count + 1) excessive
        else digitLoop rest size (count + 1) true

/-- `decode_chunk_size(line)`. -/
def decodeChunkSize (validExt : List Nat → Bool) (line : List Nat) : ChunkSize :=
  match digitLoop line 0 0 false with
  | none => .excessive
  | some (size, count, excessive) =>
    if line.length < count then .invalid
    else
      let extension := line.length - count
      if MAX_HTTP_CHUNK_EXTENSION_BYTES < extension then .excessive
      else if count = 0 ∨ validExt (right line extension) = false then .invalid
      else if excessive then .excessive
      else .valid size

/-- The leading hexadecimal digits of a line, as values. -/
def leadingHex : List Nat → List Nat
  | [] => []
  | octet :: rest =>
    match hexdig octet with
    | none => []
    | some d => d :: leadingHex rest

/-- The value of hexadecimal digits, most significant first. -/
def hexFold (acc : Nat) (digits : List Nat) : Nat := digits.foldl (fun a d => a * 16 + d) acc

theorem hexFold_ge (acc : Nat) : ∀ digits, acc ≤ hexFold acc digits := by
  intro digits
  induction digits generalizing acc with
  | nil => simp [hexFold]
  | cons d rest ih =>
    simp only [hexFold, List.foldl] at *
    have := ih (acc * 16 + d)
    omega

theorem leadingHex_length_le : ∀ line, (leadingHex line).length ≤ line.length := by
  intro line
  induction line with
  | nil => simp [leadingHex]
  | cons o rest ih =>
    simp only [leadingHex]
    split <;> simp <;> omega

theorem leadingHex_none {o : Nat} {rest : List Nat} (h : hexdig o = none) : leadingHex (o :: rest) = [] := by
  simp [leadingHex, h]
theorem leadingHex_some {o d : Nat} {rest : List Nat} (h : hexdig o = some d) :
    leadingHex (o :: rest) = d :: leadingHex rest := by
  simp [leadingHex, h]
theorem digitLoop_none {o : Nat} {rest : List Nat} {size count ex} (h : hexdig o = none) :
    digitLoop (o :: rest) size count ex = some (size, count, ex) := by
  simp [digitLoop, hexValue_eq, h]
theorem digitLoop_some {o d : Nat} {rest : List Nat} {size count ex} (h : hexdig o = some d) :
    digitLoop (o :: rest) size count ex =
      if count = CHUNK_DIGITS_LAST then none
      else if size * HEX_RADIX + d ≤ BODY_LAST then digitLoop rest (size * HEX_RADIX + d) (count + 1) ex
      else digitLoop rest size (count + 1) true := by
  simp [digitLoop, hexValue_eq, h, hexNext]

/-- Over 16 digits: the early return. -/
theorem digitLoop_long : ∀ (line : List Nat) (size count : Nat) (ex : Bool),
    count ≤ CHUNK_DIGITS_LAST → CHUNK_DIGITS_LAST < count + (leadingHex line).length →
    digitLoop line size count ex = none := by
  intro line
  induction line with
  | nil => intro _ _ _ _ h; simp [leadingHex] at h; omega
  | cons o rest ih =>
    intro size count ex hc h
    simp only [digitLoop, leadingHex] at *
    rw [hexValue_eq]
    cases hd : hexdig o with
    | none => rw [hd] at h; simp at h; omega
    | some d =>
      rw [hd] at h
      simp only [List.length_cons] at h
      simp only
      by_cases heq : count = CHUNK_DIGITS_LAST
      · simp [heq]
      · simp only [heq, ite_false]
        split
        · exact ih _ _ _ (by omega) (by omega)
        · exact ih _ _ _ (by omega) (by omega)

/-- At most 16 digits: the loop reads them all, and flags an excess exactly
when the value passes 64 MiB (or an excess was flagged before). -/
theorem digitLoop_short : ∀ (line : List Nat) (size count : Nat) (ex : Bool),
    size ≤ BODY_LAST → count + (leadingHex line).length ≤ CHUNK_DIGITS_LAST →
    ∃ size', digitLoop line size count ex =
      some (size', count + (leadingHex line).length,
            ex || decide (BODY_LAST < hexFold size (leadingHex line))) ∧
      (ex = false → hexFold size (leadingHex line) ≤ BODY_LAST → size' = hexFold size (leadingHex line)) := by
  intro line
  induction line with
  | nil =>
    intro size count ex hs _
    refine ⟨size, ?_, fun _ _ => by simp [leadingHex, hexFold]⟩
    have : ¬ BODY_LAST < size := by omega
    simp [digitLoop, leadingHex, hexFold, this]
  | cons o rest ih =>
    intro size count ex hs hc
    cases hd : hexdig o with
    | none =>
      rw [leadingHex_none hd] at hc ⊢
      rw [digitLoop_none hd]
      refine ⟨size, ?_, fun _ _ => by simp [hexFold]⟩
      have : ¬ BODY_LAST < size := by omega
      simp [hexFold, this]
    | some d =>
      rw [leadingHex_some hd] at hc ⊢
      rw [digitLoop_some hd]
      simp only [List.length_cons] at hc ⊢
      have hne : ¬ count = CHUNK_DIGITS_LAST := by omega
      simp only [hne, ite_false]
      have hfold : hexFold size (d :: leadingHex rest) = hexFold (size * HEX_RADIX + d) (leadingHex rest) := by
        simp [hexFold, HEX_RADIX]
      split
      · rename_i hnext
        obtain ⟨s', h1, h2⟩ := ih (size * HEX_RADIX + d) (count + 1) ex hnext (by omega)
        refine ⟨s', ?_, ?_⟩
        · rw [h1, hfold]; simp; omega
        · intro hex hle; rw [hfold] at hle ⊢; exact h2 hex hle
      · rename_i hnext
        obtain ⟨s', h1, _⟩ := ih size (count + 1) true hs (by omega)
        have hge := hexFold_ge (size * HEX_RADIX + d) (leadingHex rest)
        refine ⟨s', ?_, ?_⟩
        · rw [h1, hfold]
          have : BODY_LAST < hexFold (size * HEX_RADIX + d) (leadingHex rest) := by omega
          simp [this]; omega
        · intro _ hle; rw [hfold] at hle; omega

/-- **Chunk size.** A chunk-size line is `ChunkSizeValid n` exactly when it
starts with 1 to 16 hexadecimal digits whose value is at most 64 MiB, the
rest (the extensions) is at most 1 KiB and valid, and `n` is that value. -/
theorem decodeChunkSize_valid (validExt : List Nat → Bool) (line : List Nat) (n : Nat) :
    decodeChunkSize validExt line = .valid n ↔
      (1 ≤ (leadingHex line).length ∧ (leadingHex line).length ≤ CHUNK_DIGITS_LAST ∧
       hexFold 0 (leadingHex line) ≤ BODY_LAST ∧
       line.length - (leadingHex line).length ≤ MAX_HTTP_CHUNK_EXTENSION_BYTES ∧
       validExt (right line (line.length - (leadingHex line).length)) = true ∧
       n = hexFold 0 (leadingHex line)) := by
  have hlen := leadingHex_length_le line
  unfold decodeChunkSize
  by_cases hshort : (leadingHex line).length ≤ CHUNK_DIGITS_LAST
  · obtain ⟨s', h1, h2⟩ := digitLoop_short line 0 0 false (by simp [BODY_LAST]) (by omega)
    rw [h1]
    simp only [Nat.zero_add, Bool.false_or]
    have hnotlt : ¬ line.length < (leadingHex line).length := by omega
    simp only [hnotlt, ite_false]
    constructor
    · intro h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
            rename_i hext hok hex
            simp only [decide_eq_true_eq, Nat.not_lt] at hex
            refine ⟨by omega, hshort, hex, by omega, ?_, (h2 rfl hex)⟩
            simp only [not_or, Bool.not_eq_false] at hok
            exact hok.2
    · intro ⟨hpos, _, hval, hext, hok, hn⟩
      have : ¬ MAX_HTTP_CHUNK_EXTENSION_BYTES < line.length - (leadingHex line).length := by omega
      simp only [this, ite_false]
      have hne : (leadingHex line).length ≠ 0 := by omega
      have : ¬ ((leadingHex line).length = 0 ∨ validExt (right line (line.length - (leadingHex line).length)) = false) := by
        simp [hok, hne]
      simp only [this, ite_false]
      have : decide (BODY_LAST < hexFold 0 (leadingHex line)) = false := by simp; omega
      simp only [this]
      rw [h2 rfl hval, hn]
      simp
  · have := digitLoop_long line 0 0 false (by simp [CHUNK_DIGITS_LAST]) (by omega)
    rw [this]
    constructor
    · intro h; cases h
    · intro ⟨_, h, _⟩; exact absurd h hshort

theorem decodeChunkSize_bound {validExt line n} (h : decodeChunkSize validExt line = .valid n) : n ≤ BODY_LAST := by
  obtain ⟨_, _, hv, _, _, hn⟩ := (decodeChunkSize_valid validExt line n).1 h
  omega

/-! ## HTTP: the payload branch of `read_body` -/

inductive Stage
  | fixedPayload | closePayload | chunkPayload | chunkDataCr | complete
  deriving DecidableEq, Repr

/-- The variables of `read_body` the payload branch changes. -/
structure BodyVars where
  stage : Stage
  remaining : Nat
  total : Nat
  cursor : Nat
  output : List Nat

inductive PayloadStep
  | limit
  | malformed
  | next (v : BodyVars)

/-- `available`, `next_total`, `through` and `next_remaining` of the payload branch. -/
abbrev availableOf (count cursor : Nat) : Nat := count - cursor + 1
abbrev totalOf (total size : Nat) : Nat := total + size
abbrev throughOf (cursor size : Nat) : Int := (cursor : Int) + (size : Int) - 1
abbrev leftOf (remaining size : Nat) : Int := (remaining : Int) - (size : Int)

/-- The `when FixedPayload | ClosePayload | ChunkPayload` branch, entered with
`cursor <= count(input)`. -/
def payloadStep (input : List Nat) (v : BodyVars) : PayloadStep :=
  let available : Nat := availableOf input.length v.cursor
  let wanted0 : Option Nat := if available ≤ BODY_LAST then some available else none
  let wanted : Option Nat :=
    if v.stage ≠ .closePayload ∧ available ≥ v.remaining then some v.remaining else wanted0
  match wanted with
  | none => .limit
  | some size =>
    if totalOf v.total size ≤ BODY_LAST then
      let through : Int := throughOf v.cursor size
      if 1 ≤ through ∧ through ≤ (MAX_LENGTH : Int) + 1 then
        let last := through.toNat
        if last < v.cursor ∨ input.length < last then .malformed
        else
          let output := v.output ++ slice input v.cursor last
          let cursor := last + 1
          if v.stage ≠ .closePayload then
            let left : Int := leftOf v.remaining size
            if 0 ≤ left ∧ left ≤ BODY_LAST then
              let remaining := left.toNat
              let stage := if remaining = 0 then (if v.stage = .fixedPayload then .complete else .chunkDataCr)
                           else v.stage
              .next { stage := stage, remaining := remaining, total := v.total + size, cursor := cursor,
                      output := output }
            else .malformed
          else .next { v with total := v.total + size, cursor := cursor, output := output }
      else .malformed
    else .limit

/-- `remaining = chunk.size; if total + remaining > HttpBodyCount'last return
BodyLimitExceeded`: `none` is the limit; otherwise the admitted size. -/
def chunkHeader (total size : Nat) : Option Nat :=
  if total + size > BODY_LAST then none else some size

/-- The header admits a chunk only within the body limit. -/
theorem chunkHeader_bound {total size r : Nat} (h : chunkHeader total size = some r) :
    r = size ∧ total + r ≤ BODY_LAST := by
  unfold chunkHeader at h
  split at h
  · cases h
  · cases h; constructor <;> omega

theorem slice_length (input : List Nat) (a b : Nat) (ha : 1 ≤ a) (hb : b ≤ input.length) (hab : a ≤ b + 1) :
    (slice input a b).length = b + 1 - a := by
  simp [slice, List.length_take, List.length_drop]; omega

/-- **Fixed and chunked payloads.** Once the header admitted the payload
(`total + remaining ≤ 64 MiB`, `remaining ≥ 1`), a step copies
`min(remaining, available)` octets, accounts them, keeps
`total + remaining` unchanged and never returns `BodyLimitExceeded` or
`BodyMalformed`. -/
theorem payloadStep_framed (input : List Nat) (v : BodyVars)
    (hstage : v.stage = .fixedPayload ∨ v.stage = .chunkPayload)
    (hc : 1 ≤ v.cursor) (hcl : v.cursor ≤ input.length) (hlen : input.length ≤ MAX_LENGTH)
    (hr : 1 ≤ v.remaining) (hinv : v.total + v.remaining ≤ BODY_LAST) :
    ∃ v', payloadStep input v = .next v' ∧
      let size := min v.remaining (input.length - v.cursor + 1)
      1 ≤ size ∧ v'.total = v.total + size ∧ v'.remaining = v.remaining - size ∧
      v'.total + v'.remaining = v.total + v.remaining ∧
      v'.output = v.output ++ slice input v.cursor (v.cursor + size - 1) ∧
      (slice input v.cursor (v.cursor + size - 1)).length = size ∧ v'.cursor = v.cursor + size ∧
      (v'.remaining = 0 → v'.stage = .complete ∨ v'.stage = .chunkDataCr) ∧
      (v'.remaining ≠ 0 → v'.stage = v.stage) := by
  have hnc : v.stage ≠ .closePayload := by cases hstage <;> simp [*]
  unfold payloadStep
  simp only [availableOf, totalOf, throughOf, leftOf]
  simp only [hnc, ne_eq, not_false_eq_true, true_and]
  by_cases hge : input.length - v.cursor + 1 ≥ v.remaining
  · simp only [hge, ite_true]
    have h1 : v.total + v.remaining ≤ BODY_LAST := hinv
    simp only [h1, ite_true]
    have h2 : (1 : Int) ≤ (v.cursor : Int) + v.remaining - 1 ∧ (v.cursor : Int) + v.remaining - 1 ≤ (MAX_LENGTH : Int) + 1 := by
      constructor <;> omega
    simp only [h2, and_self, ite_true]
    have h3 : ¬ (((v.cursor : Int) + v.remaining - 1).toNat < v.cursor ∨ input.length < ((v.cursor : Int) + v.remaining - 1).toNat) := by
      omega
    simp only [h3, ite_false]
    have h4 : (0 : Int) ≤ (v.remaining : Int) - v.remaining ∧ (v.remaining : Int) - v.remaining ≤ (BODY_LAST : Int) := by
      constructor <;> omega
    simp only [h4, and_self, ite_true]
    refine ⟨_, rfl, ?_⟩
    have hmin : min v.remaining (input.length - v.cursor + 1) = v.remaining := by omega
    simp only [hmin]
    have hto : ((v.cursor : Int) + v.remaining - 1).toNat = v.cursor + v.remaining - 1 := by omega
    have hz : ((v.remaining : Int) - v.remaining).toNat = 0 := by omega
    simp only [hto, hz]
    refine ⟨hr, (by first | rfl | trivial | simp), by omega, by omega, (by first | rfl | trivial | simp), ?_, by omega, ?_, ?_⟩
    · rw [slice_length] <;> omega
    · intro _; cases hstage with
      | inl h => simp [h]
      | inr h => simp [h]
    · intro h; simp at h
  · simp only [hge, ite_false]
    have havail : input.length - v.cursor + 1 ≤ BODY_LAST := by omega
    simp only [havail, ite_true]
    have h1 : v.total + (input.length - v.cursor + 1) ≤ BODY_LAST := by omega
    simp only [h1, ite_true]
    have h2 : (1 : Int) ≤ (v.cursor : Int) + (input.length - v.cursor + 1 : Nat) - 1 ∧
        (v.cursor : Int) + (input.length - v.cursor + 1 : Nat) - 1 ≤ (MAX_LENGTH : Int) + 1 := by
      constructor <;> omega
    simp only [h2, and_self, ite_true]
    have h3 : ¬ (((v.cursor : Int) + (input.length - v.cursor + 1 : Nat) - 1).toNat < v.cursor ∨
        input.length < ((v.cursor : Int) + (input.length - v.cursor + 1 : Nat) - 1).toNat) := by
      omega
    simp only [h3, ite_false]
    have h4 : (0 : Int) ≤ (v.remaining : Int) - (input.length - v.cursor + 1 : Nat) ∧
        (v.remaining : Int) - (input.length - v.cursor + 1 : Nat) ≤ (BODY_LAST : Int) := by
      constructor <;> omega
    simp only [h4, and_self, ite_true]
    refine ⟨_, rfl, ?_⟩
    have hmin : min v.remaining (input.length - v.cursor + 1) = input.length - v.cursor + 1 := by omega
    simp only [hmin]
    have hto : ((v.cursor : Int) + (input.length - v.cursor + 1 : Nat) - 1).toNat =
        v.cursor + (input.length - v.cursor + 1) - 1 := by omega
    have hleft : ((v.remaining : Int) - (input.length - v.cursor + 1 : Nat)).toNat =
        v.remaining - (input.length - v.cursor + 1) := by omega
    have hnz : v.remaining - (input.length - v.cursor + 1) ≠ 0 := by omega
    simp only [hto, hleft, hnz, ite_false]
    refine ⟨by omega, (by first | rfl | trivial | simp), (by first | rfl | trivial | simp), by omega, (by first | rfl | trivial | simp), ?_, by omega, fun h => h.elim, fun _ => (by first | rfl | trivial | simp)⟩
    rw [slice_length] <;> omega

/-- **Close-delimited payloads.** A step stops with `BodyLimitExceeded`
exactly when the input would take the total past 64 MiB; otherwise it
copies the rest of the input and accounts it. -/
theorem payloadStep_close (input : List Nat) (v : BodyVars) (hstage : v.stage = .closePayload)
    (hc : 1 ≤ v.cursor) (hcl : v.cursor ≤ input.length) (hlen : input.length ≤ MAX_LENGTH) :
    (payloadStep input v = .limit ↔ BODY_LAST < v.total + (input.length - v.cursor + 1)) ∧
    (v.total + (input.length - v.cursor + 1) ≤ BODY_LAST →
      payloadStep input v = .next ⟨v.stage, v.remaining, v.total + (input.length - v.cursor + 1),
        input.length + 1, v.output ++ slice input v.cursor input.length⟩) := by
  unfold payloadStep
  simp only [availableOf, totalOf, throughOf, leftOf]
  simp only [hstage, ne_eq, not_true_eq_false, false_and, ite_false]
  by_cases hsum : v.total + (input.length - v.cursor + 1) ≤ BODY_LAST
  · have havail : input.length - v.cursor + 1 ≤ BODY_LAST := by omega
    simp only [havail, ite_true, hsum]
    have h2 : (1 : Int) ≤ (v.cursor : Int) + (input.length - v.cursor + 1 : Nat) - 1 ∧
        (v.cursor : Int) + (input.length - v.cursor + 1 : Nat) - 1 ≤ (MAX_LENGTH : Int) + 1 := by
      constructor <;> omega
    simp only [h2, and_self, ite_true]
    have hto : ((v.cursor : Int) + (input.length - v.cursor + 1 : Nat) - 1).toNat = input.length := by omega
    simp only [hto]
    have h3 : ¬ (input.length < v.cursor ∨ input.length < input.length) := by omega
    simp only [h3, ite_false]
    constructor
    · constructor
      · intro h; cases h
      · intro h; omega
    · intro _; trivial
  · constructor
    · constructor
      · intro _; omega
      · intro _
        by_cases havail : input.length - v.cursor + 1 ≤ BODY_LAST
        · simp only [havail, ite_true, hsum, ite_false]
        · simp only [havail, ite_false]
    · intro h; exact absurd h hsum

/-! ## HTTP: `Content-Length` -/

/-- `DIGITS`: the code points of `"0123456789"`. -/
def DIGITS : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57]
def ZERO_TEXT : Nat := 48

/-- The `for glyph in value` loop of `length_digits`. -/
def lengthDigitsLoop : List Nat → List Nat → Option (List Nat)
  | [], normalized => some normalized
  | glyph :: rest, normalized =>
    if DIGITS.contains glyph = false then none
    else if glyph ≠ ZERO_TEXT ∨ normalized.length ≠ 0 then lengthDigitsLoop rest (normalized ++ [glyph])
    else lengthDigitsLoop rest normalized

/-- `length_digits(value)`. -/
def lengthDigits (value : List Nat) : Option (List Nat) :=
  if value.length = 0 then none
  else
    match lengthDigitsLoop value [] with
    | none => none
    | some normalized => if normalized.length = 0 then some [ZERO_TEXT] else some normalized

/-- The decimal value of digit code points. -/
def decFold (acc : Nat) (digits : List Nat) : Nat := digits.foldl (fun a c => a * 10 + (c - 48)) acc

def IsDigit (c : Nat) : Prop := 48 ≤ c ∧ c ≤ 57

theorem digits_contains (c : Nat) : DIGITS.contains c = true ↔ IsDigit c := by
  simp only [DIGITS, IsDigit, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
  omega

theorem decFold_append (acc : Nat) (a b : List Nat) : decFold acc (a ++ b) = decFold (decFold acc a) b := by
  simp [decFold, List.foldl_append]

theorem lengthDigitsLoop_value : ∀ (value normalized d : List Nat),
    lengthDigitsLoop value normalized = some d → (∀ c ∈ normalized, IsDigit c) →
      (∀ c ∈ value, IsDigit c) ∧ (∀ c ∈ d, IsDigit c) ∧ decFold 0 d = decFold (decFold 0 normalized) value := by
  intro value
  induction value with
  | nil => intro normalized d h hn; simp [lengthDigitsLoop] at h; subst h; simp [decFold]; exact hn
  | cons g rest ih =>
    intro normalized d h hn
    simp only [lengthDigitsLoop] at h
    split at h
    · cases h
    · rename_i hdig
      have hg : IsDigit g := (digits_contains g).1 (by simpa using hdig)
      split at h
      · have hn' : ∀ c ∈ normalized ++ [g], IsDigit c := by
          intro c hc; simp at hc; rcases hc with hc | rfl; exact hn c hc; exact hg
        obtain ⟨hall, hd, hv⟩ := ih _ _ h hn'
        refine ⟨?_, hd, ?_⟩
        · intro c hc; simp at hc; rcases hc with rfl | hc; exact hg; exact hall c hc
        · rw [hv, decFold_append]; simp [decFold]
      · obtain ⟨hall, hd, hv⟩ := ih _ _ h hn
        rename_i hz
        simp only [ne_eq, not_or, Decidable.not_not] at hz
        refine ⟨?_, hd, ?_⟩
        · intro c hc; simp at hc; rcases hc with rfl | hc; exact hg; exact hall c hc
        · rw [hv]
          have : normalized = [] := List.eq_nil_of_length_eq_zero hz.2
          subst this
          simp [decFold, hz.1, ZERO_TEXT]

/-- A normalised length is digits only and carries the field's decimal value. -/
theorem lengthDigits_value (value d : List Nat) (h : lengthDigits value = some d) :
    (∀ c ∈ value, IsDigit c) ∧ (∀ c ∈ d, IsDigit c) ∧ decFold 0 d = decFold 0 value := by
  unfold lengthDigits at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i normalized hloop
      obtain ⟨hall, hnorm, hv⟩ := lengthDigitsLoop_value value [] normalized hloop (by simp)
      split at h
      · cases h
        rename_i hz
        have : normalized = [] := List.eq_nil_of_length_eq_zero hz
        subst this
        refine ⟨hall, by intro c hc; simp [ZERO_TEXT] at hc; subst hc; simp [IsDigit], ?_⟩
        simp only [decFold, List.foldl_nil] at hv
        simp [decFold, ZERO_TEXT, ← hv]
      · cases h
        exact ⟨hall, hnorm, by simpa [decFold] using hv⟩

/-- Two `Content-Length` values that normalise to the same text have the same
decimal value: `choose_frame` accepts repeated values only when they agree. -/
theorem lengthDigits_same_value {a b d : List Nat} (ha : lengthDigits a = some d) (hb : lengthDigits b = some d) :
    decFold 0 a = decFold 0 b := by
  rw [← (lengthDigits_value a d ha).2.2, (lengthDigits_value b d hb).2.2]

/-- `next: @HttpBodyCount = HttpBodyCount'try(...)` of `choose_frame`. -/
abbrev decimalNext (size code : Nat) : Int := (size : Int) * (DECIMAL_RADIX : Int) + (code : Int) - (ZERO : Int)

/-- The size loop of `choose_frame` (`none` is `return ExcessiveBody`). -/
def decimalLoop : List Nat → Nat → Option Nat
  | [], size => some size
  | code :: rest, size =>
    let next : Int := decimalNext size code
    if 0 ≤ next ∧ next ≤ BODY_LAST then decimalLoop rest next.toNat else none

theorem decFold_ge (acc : Nat) : ∀ digits, acc ≤ decFold acc digits := by
  intro digits
  induction digits generalizing acc with
  | nil => simp [decFold]
  | cons d rest ih =>
    simp only [decFold, List.foldl] at *
    have := ih (acc * 10 + (d - 48))
    omega

/-- **Content-Length.** Over digits, the size is the decimal value when it is
at most 64 MiB, and `ExcessiveBody` otherwise. -/
theorem decimalLoop_spec : ∀ (digits : List Nat) (size : Nat), size ≤ BODY_LAST → (∀ c ∈ digits, IsDigit c) →
    decimalLoop digits size = if decFold size digits ≤ BODY_LAST then some (decFold size digits) else none := by
  intro digits
  induction digits with
  | nil => intro size hs _; simp [decimalLoop, decFold, hs]
  | cons c rest ih =>
    intro size _ hall
    have hc := hall c (by simp)
    have hrest : ∀ x ∈ rest, IsDigit x := fun x hx => hall x (by simp [hx])
    simp only [decimalLoop, decimalNext]
    have hstep : decFold size (c :: rest) = decFold (size * 10 + (c - 48)) rest := by simp [decFold]
    unfold IsDigit at hc
    by_cases hle : size * 10 + (c - 48) ≤ BODY_LAST
    · have hcond : (0 : Int) ≤ (size : Int) * DECIMAL_RADIX + c - ZERO ∧ (size : Int) * DECIMAL_RADIX + c - ZERO ≤ BODY_LAST := by
        simp only [DECIMAL_RADIX, ZERO]; constructor <;> omega
      simp only [hcond, and_self, ite_true]
      have hto : ((size : Int) * DECIMAL_RADIX + c - ZERO).toNat = size * 10 + (c - 48) := by
        simp only [DECIMAL_RADIX, ZERO]; omega
      rw [hto, ih _ hle hrest, hstep]
    · have hcond : ¬ ((0 : Int) ≤ (size : Int) * DECIMAL_RADIX + c - ZERO ∧ (size : Int) * DECIMAL_RADIX + c - ZERO ≤ BODY_LAST) := by
        simp only [DECIMAL_RADIX, ZERO]; omega
      simp only [hcond, ite_false]
      have := decFold_ge (size * 10 + (c - 48)) rest
      rw [hstep]
      have : ¬ decFold (size * 10 + (c - 48)) rest ≤ BODY_LAST := by omega
      simp [this]

/-- **Content-Length, end to end.** For a field value that `length_digits`
accepts, the size loop of `choose_frame` yields the field's decimal value
when it is at most 64 MiB, and `ExcessiveBody` otherwise. -/
theorem contentLength_size {value d : List Nat} (h : lengthDigits value = some d) :
    decimalLoop d 0 = if decFold 0 value ≤ BODY_LAST then some (decFold 0 value) else none := by
  obtain ⟨_, hd, hv⟩ := lengthDigits_value value d h
  rw [decimalLoop_spec d 0 (by simp [BODY_LAST]) hd, hv]

/-! ## HTTP: line assembly, chunk delimiters and the trailer stage of `read_body` (#2233)

The branches `when ChunkDataCr | ChunkDataLf` and `when ChunkSizeLine |
TrailerLine` of the `read_body` loop, for the octet `input[cursor]` (the
cursor advance `cursor = Cursor(cursor + 1)` is the loop's), and the
end of `read_body` after the loop. `parse_field` is a parameter
`parseField` (a line to the field name, or `NONE`); `forbidden_trailer` is
transcribed. -/

def CR : Nat := 0x0D
def LF : Nat := 0x0A
/-- `NetHttpLimits`. -/
def MAX_HTTP_FIELD_LINE_BYTES : Nat := 16 * 1024
def MAX_HTTP_TRAILER_FIELDS : Nat := 64
def MAX_HTTP_HEAD_BYTES : Nat := 64 * 1024
/-- `MAX_CHUNK_LINE_BYTES = MAX_HTTP_CHUNK_SIZE_DIGITS + MAX_HTTP_CHUNK_EXTENSION_BYTES`. -/
def MAX_CHUNK_LINE_BYTES : Nat := CHUNK_DIGITS_LAST + MAX_HTTP_CHUNK_EXTENSION_BYTES

/-- `BodyStage`. -/
inductive BodyStage
  | fixedPayload | closePayload | chunkSizeLine | chunkPayload | chunkDataCr | chunkDataLf | trailerLine | complete
  deriving DecidableEq, Repr

/-- The variables of `read_body` these branches use. -/
structure LineVars where
  stage : BodyStage
  remaining : Nat
  total : Nat
  line : List Nat
  haveCr : Bool
  protocolBytes : Nat
  trailers : Nat

inductive LineStep
  | limit
  | malformed
  | next (v : LineVars)

/-- `forbidden_trailer(name)`. -/
def forbiddenTrailer (name : String) : Bool :=
  name == "content-length" || name == "transfer-encoding" || name == "host" ||
  name == "connection" || name == "trailer" || name == "upgrade"

/-- The two branches for one octet. -/
def lineStep (validExt : List Nat → Bool) (parseField : List Nat → Option String) (v : LineVars) (octet : Nat) :
    LineStep :=
  match v.stage with
  | .chunkDataCr => if octet ≠ CR then .malformed else .next { v with stage := .chunkDataLf }
  | .chunkDataLf => if octet ≠ LF then .malformed else .next { v with stage := .chunkSizeLine }
  | .chunkSizeLine | .trailerLine =>
    if v.protocolBytes = MAX_HTTP_HEAD_BYTES then .limit
    else
      let v := { v with protocolBytes := v.protocolBytes + 1 }
      if !v.haveCr then
        if octet = CR then .next { v with haveCr := true }
        else if octet = LF then .malformed
        else if v.stage = .chunkSizeLine then
          if v.line.length = MAX_CHUNK_LINE_BYTES then .limit
          else .next { v with line := v.line ++ [octet] }
        else if v.line.length = MAX_HTTP_FIELD_LINE_BYTES then .limit
        else if v.line.length = 0 then
          if v.trailers = MAX_HTTP_TRAILER_FIELDS then .limit
          else .next { v with trailers := v.trailers + 1, line := v.line ++ [octet] }
        else .next { v with line := v.line ++ [octet] }
      else if octet ≠ LF then .malformed
      else if v.stage = .chunkSizeLine then
        match decodeChunkSize validExt v.line with
        | .invalid => .malformed
        | .excessive => .limit
        | .valid size =>
          if v.total + size > BODY_LAST then .limit
          else .next { v with remaining := size, stage := if size = 0 then .trailerLine else .chunkPayload,
                              protocolBytes := 0, line := [], haveCr := false }
      else if v.line.length = 0 then .next { v with stage := .complete, line := [], haveCr := false }
      else
        match parseField v.line with
        | none => .malformed
        | some name => if forbiddenTrailer name then .malformed else .next { v with line := [], haveCr := false }
  | _ => .next v

/-- A line ends only at CR LF: a bare LF is malformed. -/
theorem lineStep_bare_lf (validExt parseField) (v : LineVars)
    (hs : v.stage = .chunkSizeLine ∨ v.stage = .trailerLine) (hcr : v.haveCr = false) :
    lineStep validExt parseField v LF = .malformed ∨ lineStep validExt parseField v LF = .limit := by
  unfold lineStep
  rcases hs with h | h <;> simp only [h, hcr] <;> split <;> simp [CR, LF]

/-- A CR inside a line must be followed by LF. -/
theorem lineStep_cr_not_lf (validExt parseField) (v : LineVars) (octet : Nat)
    (hs : v.stage = .chunkSizeLine ∨ v.stage = .trailerLine) (hcr : v.haveCr = true) (ho : octet ≠ LF) :
    lineStep validExt parseField v octet = .malformed ∨ lineStep validExt parseField v octet = .limit := by
  unfold lineStep
  rcases hs with h | h <;> simp only [h, hcr] <;> split <;> simp

/-- After the chunk data, exactly CR then LF. -/
theorem lineStep_delimiters (validExt parseField) (v : LineVars) (octet : Nat) :
    (v.stage = .chunkDataCr →
      lineStep validExt parseField v octet = if octet = CR then .next { v with stage := .chunkDataLf } else .malformed) ∧
    (v.stage = .chunkDataLf →
      lineStep validExt parseField v octet = if octet = LF then .next { v with stage := .chunkSizeLine } else .malformed) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> unfold lineStep <;> simp only [h]
  · by_cases ho : octet = CR <;> simp [ho]
  · by_cases ho : octet = LF <;> simp [ho]

set_option hygiene false in
/-- Closes the goals of `lineStep_inv` after the case split. -/
macro "line_close" : tactic => `(tactic| first
  | omega
  | (simp; done)
  | (intro; omega)
  | (intro; simp; done)
  | (intro; intro; simp; done)
  | (simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨by assumption, fun e => absurd e.symm (by assumption)⟩)
  | (intro; simp only [List.length_append, List.length_singleton]; have := c1 rfl; omega)
  | (intro; simp only [List.length_append, List.length_singleton]; have := f1 rfl; omega)
  | (intro; have := c1 rfl; omega)
  | (intro; have := f1 rfl; omega)
  | (exfalso; simp at *; done)
  | (intro; intro; exact i1 (by simp) (by simp))
  | (intro; rw [(i1 (by simp) (by simp)).1]; simp))

/-- The invariant of the line variables: a line holds no CR or LF and stays
within its limit, the trailer count and the metadata octets stay within
theirs, and outside the line stages there is no partial line. -/
structure LineInv (v : LineVars) : Prop where
  noCr : CR ∉ v.line
  noLf : LF ∉ v.line
  chunkLine : v.stage = .chunkSizeLine → v.line.length ≤ MAX_CHUNK_LINE_BYTES
  fieldLine : v.stage = .trailerLine → v.line.length ≤ MAX_HTTP_FIELD_LINE_BYTES
  trailers : v.trailers ≤ MAX_HTTP_TRAILER_FIELDS
  metadata : v.protocolBytes ≤ MAX_HTTP_HEAD_BYTES
  idle : v.stage ≠ .chunkSizeLine → v.stage ≠ .trailerLine → v.line = [] ∧ v.haveCr = false

/-- **`lineStep_inv`**: every step keeps the invariant, so in every state
`read_body` reaches from `new_body` (empty line, no CR, counts 0) a chunk-size
line has at most 1040 octets, a trailer line at most 16 KiB, there are at
most 64 trailer fields and 64 KiB of metadata octets per section, and no line
holds CR or LF. -/
theorem lineStep_inv (validExt parseField) (v v' : LineVars) (octet : Nat) (hi : LineInv v)
    (h : lineStep validExt parseField v octet = .next v') : LineInv v' := by
  obtain ⟨n1, n2, c1, f1, t1, m1, i1⟩ := hi
  rcases v with ⟨stage, remaining, total, line, haveCr, pb, trailers⟩
  simp only at n1 n2 c1 f1 t1 m1 i1
  cases stage <;> cases haveCr <;> unfold lineStep at h <;> simp only at h <;> (repeat' split at h) <;> (try cases h)
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (dsimp only at *)
  all_goals line_close

/-- **`lineStep_chunk_header`**: a chunk-size line is accepted only when it
ends in CR LF, `decode_chunk_size` finds a valid size and the body limit
admits it; the size becomes `remaining`, and a zero size starts the trailer
section. -/
theorem lineStep_chunk_header (validExt parseField) (v v' : LineVars) (octet : Nat)
    (hs : v.stage = .chunkSizeLine) (h : lineStep validExt parseField v octet = .next v') (hd : v'.stage ≠ .chunkSizeLine) :
    v.haveCr = true ∧ octet = LF ∧ decodeChunkSize validExt v.line = .valid v'.remaining ∧
      v.total + v'.remaining ≤ BODY_LAST ∧
      v'.stage = (if v'.remaining = 0 then .trailerLine else .chunkPayload) ∧ v'.protocolBytes = 0 := by
  rcases v with ⟨stage, remaining, total, line, haveCr, pb, trailers⟩
  dsimp only at hs; subst hs
  cases haveCr <;> unfold lineStep at h <;> dsimp only at h <;> (repeat' split at h) <;> (try cases h)
  all_goals (dsimp only at *)
  all_goals first
    | exact absurd rfl hd
    | (exfalso; simp at *; done)
    | exact ⟨rfl, Classical.byContradiction (by assumption), by assumption, by omega, by simp [*], rfl⟩

/-- **`lineStep_trailer`**: in the trailer section a line ends only at CR
LF; the empty line ends the body, and any other line is accepted only if it
parses as a field whose name is not a framing or routing field. -/
theorem lineStep_trailer (validExt parseField) (v v' : LineVars) (octet : Nat)
    (hs : v.stage = .trailerLine) (h : lineStep validExt parseField v octet = .next v') (hend : v'.line = [])
    (hlen : v.line ≠ [] ∨ v'.stage = .complete) :
    v.haveCr = true ∧ octet = LF ∧
      ((v.line = [] ∧ v'.stage = .complete) ∨
       (v.line ≠ [] ∧ v'.stage = .trailerLine ∧ ∃ name, parseField v.line = some name ∧ forbiddenTrailer name = false)) := by
  rcases v with ⟨stage, remaining, total, line, haveCr, pb, trailers⟩
  dsimp only at hs; subst hs
  cases haveCr <;> unfold lineStep at h <;> dsimp only at h <;> (repeat' split at h) <;> (try cases h)
  all_goals (dsimp only at *)
  all_goals first
    | (exfalso; simp at *; done)
    | (exfalso; rcases hlen with hl | hl <;> simp_all; done)
    | exact ⟨rfl, Classical.byContradiction (by assumption), Or.inl ⟨List.eq_nil_of_length_eq_zero (by assumption), rfl⟩⟩
    | (refine ⟨rfl, Classical.byContradiction (by assumption), Or.inr ⟨fun e => by simp_all, rfl, _, by assumption, ?_⟩⟩
       simp_all)

/-- The end of `read_body`, after the loop. -/
inductive BodyEnd
  | ready
  | malformed
  | pending

def bodyEnd (stage : BodyStage) (eof : Bool) : BodyEnd :=
  if stage = .complete ∨ (stage = .closePayload ∧ eof = true) then .ready
  else if eof then .malformed
  else .pending

/-- **`bodyEnd_ready`**: a body is returned only complete (the last chunk
and the empty line after the trailers, or the fixed length reached) or, for a
close-delimited body, at end of input; end of input anywhere else (inside a
chunk, a line or the trailer section) is malformed. -/
theorem bodyEnd_ready (stage : BodyStage) (eof : Bool) :
    (bodyEnd stage eof = .ready ↔ stage = .complete ∨ (stage = .closePayload ∧ eof = true)) ∧
    (eof = true → bodyEnd stage eof ≠ .pending) := by
  unfold bodyEnd
  constructor
  · split
    · simp_all
    · rename_i h; split <;> simp_all
  · intro he; split
    · simp
    · simp

/-! ## DNS: `read_word`, `decode_record`, `decode_section` and the section limit (#2233) -/

def RR_TRAILER_BYTES : Nat := 10
def RR_LENGTH_OFFSET : Nat := RR_TRAILER_BYTES - DNS_WORD_OCTETS
def INTERNET_CLASS : Nat := 1
def RECORD_A : Nat := 1
def RECORD_AAAA : Nat := 28
def RECORD_CNAME : Nat := 5
/-- `NetAddress`. -/
def IPV4_OCTETS : Nat := 4
def IPV6_OCTETS : Nat := 16
def MAX_SECTION_RECORDS : Nat := 64
def QUESTION_TRAILER_BYTES : Nat := DNS_WORD_OCTETS * 2
def ID_OFFSET : Nat := 1
def FLAGS_OFFSET : Nat := ID_OFFSET + DNS_WORD_OCTETS
def QUESTION_COUNT_OFFSET : Nat := FLAGS_OFFSET + DNS_WORD_OCTETS
def ANSWER_COUNT_OFFSET : Nat := QUESTION_COUNT_OFFSET + DNS_WORD_OCTETS
def AUTHORITY_COUNT_OFFSET : Nat := ANSWER_COUNT_OFFSET + DNS_WORD_OCTETS
def ADDITIONAL_COUNT_OFFSET : Nat := AUTHORITY_COUNT_OFFSET + DNS_WORD_OCTETS
def TRUNCATED_FLAG : Nat := 0x0200
def RESPONSE_CODE_MASK : Nat := 0x000F
def NO_ERROR : Nat := 0
def NAME_ERROR : Nat := 3

/-- `read_word(packet, start)` (`DnsWord(high * IP_OCTET_BASE + low)`). -/
def readWord (packet : List Nat) (start : Nat) : Option Nat :=
  if start ≤ MAX_LENGTH ∧ start ≠ 0 ∧ start + 1 ≤ MAX_LENGTH then
    match getAt packet start, getAt packet (start + 1) with
    | some high, some low => some (high * IP_OCTET_BASE + low)
    | _, _ => none
  else none

/-- `DnsRecord`; an address is what `from_network_octets` returns (`ip`). -/
inductive DnsRecord
  | address (owner : List Nat) (address : Nat)
  | alias (owner target : List Nat)

structure WireRecord where
  record : Option DnsRecord
  after : Nat

structure WireSection where
  records : List DnsRecord
  after : Nat

/-- `for relative in DnsWord(1)..octet_count` of `decode_record`. -/
def addressLoop (packet : List Nat) (data : Nat) : List Nat → List Nat → Option (List Nat)
  | [], octets => some octets
  | relative :: rest, octets =>
    let position := data + relative - 1
    if position ≤ MAX_LENGTH then
      match getAt packet position with
      | none => none
      | some member => addressLoop packet data rest (octets ++ [member])
    else none

/-- `decode_record(packet, start, keep_address)`. -/
def decodeRecord (packet : List Nat) (ch : Nat → List Nat) (ip : List Nat → Option Nat) (start : Nat)
    (keep : Bool) : Option WireRecord :=
  match decodeName packet ch start with
  | none => none
  | some owner =>
    let size := packet.length
    if owner.after + RR_TRAILER_BYTES - 1 > packet.length then none
    else
      match readWord packet owner.after, readWord packet (owner.after + DNS_WORD_OCTETS),
          readWord packet (owner.after + RR_LENGTH_OFFSET) with
      | some code, some recordClass, some length =>
        let data := owner.after + RR_TRAILER_BYTES
        if data ≤ OFFSET_LAST ∧ ¬ (data + length - 1 > size) then
          let later := data + length
          if later ≤ OFFSET_LAST then
            if !keep ∨ recordClass ≠ INTERNET_CLASS then some ⟨none, later⟩
            else if code = RECORD_CNAME then
              match decodeName packet ch data with
              | none => none
              | some target =>
                if target.after ≠ later then none else some ⟨some (.alias owner.name target.name), later⟩
            else if code = RECORD_A ∨ code = RECORD_AAAA then
              if (code = RECORD_A ∧ length ≠ IPV4_OCTETS) ∨ (code = RECORD_AAAA ∧ length ≠ IPV6_OCTETS) then none
              else
                match addressLoop packet data (List.range' 1 length) [] with
                | none => none
                | some octets =>
                  match ip octets with
                  | none => none
                  | some address => some ⟨some (.address owner.name address), later⟩
            else some ⟨none, later⟩
          else none
        else none
      | _, _, _ => none

/-- `for index in 1..amount` of `decode_section`, `n` iterations left. -/
def sectionLoop (packet : List Nat) (ch : Nat → List Nat) (ip : List Nat → Option Nat) (keep : Bool) :
    Nat → Nat → List DnsRecord → Option WireSection
  | 0, at_, records => some ⟨records, at_⟩
  | n + 1, at_, records =>
    match decodeRecord packet ch ip at_ keep with
    | none => none
    | some wire =>
      let records := match wire.record with
        | some answer => records ++ [answer]
        | none => records
      sectionLoop packet ch ip keep n wire.after records

/-- `decode_section(packet, start, amount, keep_addresses)`. -/
def decodeSection (packet : List Nat) (ch : Nat → List Nat) (ip : List Nat → Option Nat) (start amount : Nat)
    (keep : Bool) : Option WireSection :=
  if 1 ≤ start ∧ start ≤ OFFSET_LAST then sectionLoop packet ch ip keep amount start [] else none

theorem addressLoop_length (packet : List Nat) (data : Nat) :
    ∀ (rs acc octets : List Nat), addressLoop packet data rs acc = some octets → octets.length = acc.length + rs.length := by
  intro rs
  induction rs with
  | nil => intro acc octets h; simp [addressLoop] at h; subst h; simp
  | cons r rest ih =>
    intro acc octets h
    simp only [addressLoop] at h
    split at h
    · split at h
      · cases h
      · have := ih _ _ h; simp at this ⊢; omega
    · cases h

/-- **`decodeRecord_some`**: an accepted record starts with a name that
ends after `start`, has its 10-octet trailer and its RDATA inside the
packet, and the cursor moves to just after the RDATA (`start + 11 ≤ after ≤
size + 1`). An address record has exactly 4 (A) or 16 (AAAA) RDATA octets; a
CNAME target name fills the RDATA exactly. -/
theorem decodeRecord_some (packet : List Nat) (ch : Nat → List Nat) (ip : List Nat → Option Nat) (start : Nat)
    (keep : Bool) (w : WireRecord) (h : decodeRecord packet ch ip start keep = some w) :
    start + 1 + RR_TRAILER_BYTES ≤ w.after ∧ w.after ≤ packet.length + 1 ∧
      (∀ o a, w.record = some (.address o a) → ∃ octets, ip octets = some a ∧
        (octets.length = IPV4_OCTETS ∨ octets.length = IPV6_OCTETS)) ∧
      (∀ o t, w.record = some (.alias o t) → ∃ data target, start < data ∧ decodeName packet ch data = some target ∧
        target.after = w.after ∧ target.name = t) := by
  unfold decodeRecord at h
  split at h
  · cases h
  · rename_i owner hown
    have ha := decodeName_after packet ch start owner hown
    simp only at h
    split at h
    · cases h
    · split at h
      · rename_i code cls length _ _ _
        split at h
        · rename_i hd
          split at h
          · rename_i hl
            have hb : start + 1 + RR_TRAILER_BYTES ≤ owner.after + RR_TRAILER_BYTES + length ∧
                owner.after + RR_TRAILER_BYTES + length ≤ packet.length + 1 := by
              unfold RR_TRAILER_BYTES at *; omega
            split at h
            · cases h; exact ⟨hb.1, hb.2, by simp, by simp⟩
            · split at h
              · split at h
                · cases h
                · rename_i target ht
                  split at h
                  · cases h
                  · rename_i hta
                    cases h
                    refine ⟨hb.1, hb.2, by simp, ?_⟩
                    intro o t hr
                    simp only [Option.some.injEq, DnsRecord.alias.injEq] at hr
                    exact ⟨_, target, by unfold RR_TRAILER_BYTES; omega, ht, Classical.byContradiction hta, hr.2⟩
              · split at h
                · split at h
                  · cases h
                  · split at h
                    · cases h
                    · rename_i octets hoct
                      split at h
                      · cases h
                      · rename_i address hip
                        cases h
                        refine ⟨hb.1, hb.2, ?_, by simp⟩
                        intro o a hr
                        simp only [Option.some.injEq, DnsRecord.address.injEq] at hr
                        refine ⟨octets, hr.2 ▸ hip, ?_⟩
                        have := addressLoop_length packet _ _ [] octets hoct
                        simp at this
                        rename_i hcode hlen
                        unfold IPV4_OCTETS IPV6_OCTETS at *
                        omega
                · cases h; exact ⟨hb.1, hb.2, by simp, by simp⟩
          · cases h
        · cases h
      · cases h

theorem sectionLoop_some (packet : List Nat) (ch : Nat → List Nat) (ip : List Nat → Option Nat) (keep : Bool) :
    ∀ n at_ records sec, 1 ≤ at_ → at_ ≤ packet.length + 1 → sectionLoop packet ch ip keep n at_ records = some sec →
      sec.records.length ≤ records.length + n ∧ at_ + (1 + RR_TRAILER_BYTES) * n ≤ sec.after ∧
        sec.after ≤ packet.length + 1 := by
  intro n
  induction n with
  | zero => intro at_ records sec h1 h2 h; simp [sectionLoop] at h; subst h; simp; omega
  | succ n ih =>
    intro at_ records sec h1 h2 h
    simp only [sectionLoop] at h
    split at h
    · cases h
    · rename_i wire hw
      obtain ⟨a1, a2, -, -⟩ := decodeRecord_some packet ch ip at_ keep wire hw
      have := ih _ _ sec (by omega) a2 h
      have hl : (match wire.record with | some answer => records ++ [answer] | none => records).length ≤
          records.length + 1 := by split <;> simp
      refine ⟨by omega, ?_, this.2.2⟩
      have := this.2.1
      rw [Nat.mul_succ]; omega

/-- **`decodeSection_some`**: a section of `amount` records yields at most
`amount` records, every record inside the packet, and its cursor advances at
least 11 octets per record (so `amount` is also bounded by the packet). -/
theorem decodeSection_some (packet : List Nat) (ch : Nat → List Nat) (ip : List Nat → Option Nat) (start amount : Nat)
    (keep : Bool) (sec : WireSection) (hs : start ≤ packet.length + 1)
    (h : decodeSection packet ch ip start amount keep = some sec) :
    sec.records.length ≤ amount ∧ start + (1 + RR_TRAILER_BYTES) * amount ≤ sec.after ∧ sec.after ≤ packet.length + 1 := by
  unfold decodeSection at h
  split at h
  · rename_i hc
    have := sectionLoop_some packet ch ip keep amount start [] sec hc.1 hs h
    simpa using this
  · cases h

inductive DnsReply
  | ignore | retry | nameError | serverError
  | answer (records : List DnsRecord)

/-- `decode_reply` from the section counts on (`after` is the question name's
`after`, `flags` the header flags). -/
def replySections (packet : List Nat) (ch : Nat → List Nat) (ip : List Nat → Option Nat) (after flags : Nat) :
    DnsReply :=
  match readWord packet ANSWER_COUNT_OFFSET, readWord packet AUTHORITY_COUNT_OFFSET,
      readWord packet ADDITIONAL_COUNT_OFFSET with
  | some answerCount, some authorityCount, some additionalCount =>
    if answerCount > MAX_SECTION_RECORDS ∨ authorityCount > MAX_SECTION_RECORDS ∨
        additionalCount > MAX_SECTION_RECORDS then .ignore
    else if flags &&& TRUNCATED_FLAG ≠ 0 then .retry
    else
      match decodeSection packet ch ip (after + QUESTION_TRAILER_BYTES) answerCount true with
      | none => .ignore
      | some answers =>
        match decodeSection packet ch ip answers.after authorityCount false with
        | none => .ignore
        | some authority =>
          match decodeSection packet ch ip authority.after additionalCount false with
          | none => .ignore
          | some extra =>
            if extra.after ≠ packet.length + 1 then .ignore
            else
              let responseCode := flags &&& RESPONSE_CODE_MASK
              if responseCode = NO_ERROR then .answer answers.records
              else if responseCode = NAME_ERROR then .nameError
              else .serverError
  | _, _, _ => .ignore

/-- **`replySections_answer`**: an answer holds at most `MAX_SECTION_RECORDS`
= 64 records, the three sections (each of at most 64 records) are decoded in
order from the end of the question, and they end exactly at the end of the
packet (no trailing octets). -/
theorem replySections_answer (packet : List Nat) (ch : Nat → List Nat) (ip : List Nat → Option Nat) (after flags : Nat)
    (records : List DnsRecord) (hq : after + QUESTION_TRAILER_BYTES ≤ packet.length + 1)
    (h : replySections packet ch ip after flags = .answer records) :
    records.length ≤ MAX_SECTION_RECORDS ∧
    ∃ answerCount authorityCount additionalCount answers authority extra,
      answerCount ≤ MAX_SECTION_RECORDS ∧ authorityCount ≤ MAX_SECTION_RECORDS ∧
      additionalCount ≤ MAX_SECTION_RECORDS ∧
      decodeSection packet ch ip (after + QUESTION_TRAILER_BYTES) answerCount true = some answers ∧
      decodeSection packet ch ip answers.after authorityCount false = some authority ∧
      decodeSection packet ch ip authority.after additionalCount false = some extra ∧
      extra.after = packet.length + 1 ∧ records = answers.records := by
  unfold replySections at h
  split at h
  · rename_i an au ad _ _ _
    split at h
    · cases h
    · rename_i hc
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i answers ha
          split at h
          · cases h
          · rename_i authority hau
            split at h
            · cases h
            · rename_i extra hex
              split at h
              · cases h
              · rename_i he
                simp only at h
                split at h
                · cases h
                  have hb := decodeSection_some packet ch ip _ _ true answers hq ha
                  refine ⟨by omega, an, au, ad, answers, authority, extra, by omega, by omega, by omega, ha, hau, hex,
                    Classical.byContradiction he, rfl⟩
                · split at h <;> cases h
  · cases h

#print axioms decodeName_steps
#print axioms decodeName_after
#print axioms decodeChunkSize_valid
#print axioms decodeChunkSize_bound
#print axioms chunkHeader_bound
#print axioms payloadStep_framed
#print axioms payloadStep_close
#print axioms lengthDigits_value
#print axioms lengthDigits_same_value
#print axioms decimalLoop_spec
#print axioms contentLength_size
#print axioms lineStep_bare_lf
#print axioms lineStep_cr_not_lf
#print axioms lineStep_delimiters
#print axioms lineStep_inv
#print axioms lineStep_chunk_header
#print axioms lineStep_trailer
#print axioms bodyEnd_ready
#print axioms decodeRecord_some
#print axioms decodeSection_some
#print axioms replySections_answer

end NetCrypto.NetCodec
