import Lean
import NetCrypto.X25519Ladder

namespace NetCrypto.CounterMode

abbrev Octet := BitVec 8

def transform (bytes mask : List Octet) : List Octet :=
  List.zipWith (· ^^^ ·) bytes mask

theorem transform_length (bytes mask : List Octet) (available : bytes.length ≤ mask.length) :
    (transform bytes mask).length = bytes.length := by
  simp [transform, Nat.min_eq_left available]

theorem transform_twice (bytes mask : List Octet) (available : bytes.length ≤ mask.length) :
    transform (transform bytes mask) mask = bytes := by
  induction bytes generalizing mask with
  | nil => rfl
  | cons b bytes ih =>
    cases mask with
    | nil => simp at available
    | cons k mask =>
      have shortened : bytes.length ≤ mask.length := by simpa using available
      have cancel : (b ^^^ k) ^^^ k = b := by
        rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      unfold transform at *
      simp only [List.zipWith_cons_cons, cancel, ih mask shortened]

def tagDifference (left right : List Octet) : List Nat :=
  List.zipWith (fun a b => (a ^^^ b).toNat) left right

theorem tagDifference_zero (left right : List Octet) (sameSize : left.length = right.length) :
    (tagDifference left right).foldl (· ||| ·) 0 = 0 ↔ left = right := by
  rw [X25519Ladder.allZeroCheck]
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => simp [tagDifference]
    | cons _ _ => simp at sameSize
  | cons a left ih =>
    cases right with
    | nil => simp at sameSize
    | cons b right =>
      have shorter : left.length = right.length := by simpa using sameSize
      have first : (a ^^^ b).toNat = 0 ↔ a = b := by
        change (a ^^^ b).toNat = (0 : Octet).toNat ↔ a = b
        rw [BitVec.toNat_inj]
        exact BitVec.xor_eq_zero_iff
      change (∀ x ∈ (a ^^^ b).toNat :: tagDifference left right, x = 0) ↔
        a :: left = b :: right
      simp only [List.mem_cons, forall_eq_or_imp, List.cons.injEq, first, ih right shorter]

/-- Zero-based byte offsets are mapped to an AES-GCM payload counter and offset.
Payload counters start after the reserved tag-mask counter. -/
def aesCounter (offset : Nat) : Nat := 2 + offset / 16

/-- RFC 8439 reserves counter zero for the authenticator key. -/
def chachaCounter (offset : Nat) : Nat := 1 + offset / 64

theorem aesCounter_bounds (offset : Nat) (inList : offset < 2 ^ 32) :
    2 ≤ aesCounter offset ∧ aesCounter offset < 2 ^ 32 := by
  unfold aesCounter
  omega

theorem chachaCounter_bounds (offset : Nat) (inList : offset < 2 ^ 32) :
    1 ≤ chachaCounter offset ∧ chachaCounter offset < 2 ^ 32 := by
  unfold chachaCounter
  omega

theorem aesCounter_coordinates (first second : Nat) :
    (aesCounter first, first % 16) = (aesCounter second, second % 16) → first = second := by
  intro same
  have quot := congrArg Prod.fst same
  have rem := congrArg Prod.snd same
  simp [aesCounter] at quot rem
  omega

theorem chachaCounter_coordinates (first second : Nat) :
    (chachaCounter first, first % 64) = (chachaCounter second, second % 64) → first = second := by
  intro same
  have quot := congrArg Prod.fst same
  have rem := congrArg Prod.snd same
  simp [chachaCounter] at quot rem
  omega

end NetCrypto.CounterMode
