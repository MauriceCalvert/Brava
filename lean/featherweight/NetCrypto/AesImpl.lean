import NetCrypto.AesSpec

/-!
The Brava AES (`standard_source/AesCore/aes_core.brava`) as a Lean model,
and the proof that it computes FIPS 197 (`AesSpec.lean`).

Each definition transcribes one Brava function. A `for` loop that updates
state is a `foldl` over `List.range' a n`; a `while count(result) < 16`
loop is `loopWhile` with sixteen iterations of fuel (each iteration appends
one octet, so the loop stops by its own test before the fuel runs out).
Brava's 1-based `xs[k]` and `get(xs, k)` read `xs.getD (k - 1) 0`.
`tools/check_aes_gcm.py` pins the Brava statements and proves the
translated expressions equal to these definitions.

Main theorems: `substitute_eq` (the computed S-box is FIPS Figure 7),
`multiplyByX_eq` (`xtime`), `aes128Key_eq` (the AES-128 key schedule is
the FIPS round keys), `encryptBlockFixed_eq` (the cipher with any
schedule of `Nr + 1` round keys is FIPS `Cipher` with `Nr` rounds), and
`encryptBlock_aes128` (end to end: AES-128 for every key and block).
-/
namespace NetCrypto.AesImpl
open NetCrypto.AesSpec

set_option linter.unusedSimpArgs false

/-! ### The Brava functions -/

/-- A Brava `while` loop: at most `fuel` iterations of `step` while `cond`. -/
def loopWhile {σ : Type} (cond : σ → Bool) (step : σ → σ) : Nat → σ → σ
  | 0, s => s
  | n + 1, s => if cond s then loopWhile cond step n (step s) else s

/-- `xs[k]` (1-based). -/
def at1 (xs : List Nat) (k : Nat) : Nat := xs.getD (k - 1) 0

/-- `round_key_at`: `get(keys, index)`, else `List()`. -/
def roundKeyAt (keys : List (List Nat)) (index : Nat) : List Nat := keys.getD (index - 1) []

/-- `key_octet_at`: `get(key, index)`, else `ZERO`. -/
def keyOctetAt (key : List Nat) (index : Nat) : Nat := key.getD (index - 1) 0

/-- `multiply_by_x`. -/
def multiplyByX (value : Nat) : Nat :=
  let word := value
  let high := word >>> 7
  let shifted := (word <<< 1) &&& 255
  (shifted ^^^ 27 * high) &&& 255

/-- One iteration of `multiply`'s loop on `(accum, power, remaining)`. -/
def multiplyStep (st : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let bit := st.2.2 &&& 1
  (st.1 ^^^ st.2.1 * bit, multiplyByX st.2.1, st.2.2 >>> 1)

/-- `multiply`. -/
def multiply (left right : Nat) : Nat :=
  ((List.range' 1 8).foldl (fun st _ => multiplyStep st) (0, left, right)).1

/-- The inversion loop of `substitute` on `(power, inverse)`. -/
def inverseStep (pi : Nat × Nat) : Nat × Nat :=
  let power := multiply pi.1 pi.1
  (power, multiply pi.2 power)

/-- The affine loop of `substitute`. -/
def affineStep (inverse affine shift : Nat) : Nat :=
  let rotated := ((inverse <<< shift) &&& 255) ||| (inverse >>> (8 - shift))
  affine ^^^ (rotated &&& 255)

/-- `substitute`. -/
def substitute (value : Nat) : Nat :=
  let inverse := ((List.range' 1 7).foldl (fun pi _ => inverseStep pi) (value, 1)).2
  (List.range' 1 4).foldl (affineStep inverse) (inverse ^^^ 99)

/-- One iteration of `add_round_key`'s loop. -/
def addRoundKeyStep (state key result : List Nat) : List Nat :=
  let index := result.length + 1
  result ++ [at1 state index ^^^ keyOctetAt key index]

/-- `add_round_key`. -/
def addRoundKeyI (state key : List Nat) : List Nat :=
  loopWhile (fun result => result.length < 16) (addRoundKeyStep state key) 16 []

/-- One iteration of `substitute_and_shift`'s loop. -/
def shiftStep (state result : List Nat) : List Nat :=
  let destination := result.length
  let row := destination &&& 3
  let column := destination >>> 2
  let shiftedColumn := (column + row) &&& 3
  result ++ [substitute (at1 state (shiftedColumn * 4 + row + 1))]

/-- `substitute_and_shift`. -/
def substituteAndShift (state : List Nat) : List Nat :=
  loopWhile (fun result => result.length < 16) (shiftStep state) 16 []

/-- `mix_byte`. -/
def mixByte (a following parity : Nat) : Nat := (a ^^^ parity) ^^^ multiplyByX (a ^^^ following)

/-- `mix_column`. -/
def mixColumnI (state : List Nat) (start : Nat) : List Nat :=
  let top := at1 state start
  let upperMiddle := at1 state (start + 1)
  let lowerMiddle := at1 state (start + 2)
  let bottom := at1 state (start + 3)
  let parity := (top ^^^ upperMiddle) ^^^ (lowerMiddle ^^^ bottom)
  [mixByte top upperMiddle parity, mixByte upperMiddle lowerMiddle parity,
   mixByte lowerMiddle bottom parity, mixByte bottom top parity]

/-- `mix_columns`. -/
def mixColumnsI (state : List Nat) : List Nat :=
  ((mixColumnI state 1 ++ mixColumnI state 5) ++ mixColumnI state 9) ++ mixColumnI state 13

/-- `schedule_word`. -/
def scheduleWord (previous : List Nat) (roundConstant : Nat) : List Nat :=
  [substitute (at1 previous (13 + 1)) ^^^ roundConstant, substitute (at1 previous (13 + 2)),
   substitute (at1 previous (13 + 3)), substitute (at1 previous 13)]

/-- One iteration of `extend_key`'s loop. -/
def extendStep (previous word result : List Nat) : List Nat :=
  let index := result.length + 1
  let seed := if index ≤ 4 then at1 word index else at1 result (index - 4)
  result ++ [at1 previous index ^^^ seed]

/-- `extend_key`. -/
def extendKey (previous word : List Nat) : List Nat :=
  loopWhile (fun result => result.length < 16) (extendStep previous word) 16 []

/-- One iteration of `aes128_key`'s loop on `(keys, previous, constant)`. -/
def keyStep (st : List (List Nat) × List Nat × Nat) : List (List Nat) × List Nat × Nat :=
  let previous := extendKey st.2.1 (scheduleWord st.2.1 st.2.2)
  (st.1 ++ [previous], previous, multiplyByX st.2.2)

/-- `aes128_key`: the schedule is the list of round keys (`AesKey.keys`). -/
def aes128Key (key : List Nat) : Option (List (List Nat)) :=
  if key.length ≠ 16 then none
  else some ((List.range' 1 10).foldl (fun st _ => keyStep st) ([key], key, 1)).1

/-- One round of `encrypt_block_fixed`'s loop. -/
def encryptStep (keys : List (List Nat)) (state : List Nat) (round : Nat) : List Nat :=
  let state := substituteAndShift state
  let state := if round < keys.length then mixColumnsI state else state
  addRoundKeyI state (roundKeyAt keys round)

/-- `encrypt_block_fixed`. -/
def encryptBlockFixed (keys : List (List Nat)) (block : List Nat) : List Nat :=
  (List.range' 2 (keys.length - 1)).foldl (encryptStep keys) (addRoundKeyI block (roundKeyAt keys 1))

/-- `encrypt_block`. -/
def encryptBlock (keys : List (List Nat)) (block : List Nat) : Option (List Nat) :=
  if block.length ≠ 16 then none else some (encryptBlockFixed keys block)

/-! ### Octets and sixteen-element lists -/

def Octets (xs : List Nat) : Prop := ∀ b ∈ xs, b < 256

theorem list16 {α : Type} (l : List α) (h : l.length = 16) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15,
      l = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ |
    ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | ⟨a13, _ | ⟨a14, _ | ⟨a15, _ | ⟨x, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | (simp at h; done) | skip
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, rfl⟩

theorem xor_lt {a b : Nat} (ha : a < 256) (hb : b < 256) : a ^^^ b < 256 :=
  Nat.xor_lt_two_pow (n := 8) ha hb

theorem getD_lt {s : List Nat} (ho : Octets s) (i : Nat) : s.getD i 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : s[i]? with
  | none => simp
  | some v => exact ho v (List.mem_of_getElem? h)

theorem at1_lt {s : List Nat} (ho : Octets s) (i : Nat) : at1 s i < 256 := getD_lt ho _

theorem xlc (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]

theorem xcancel (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-! ### Field operations -/

theorem multiplyByX_table : ∀ b : Fin 256, multiplyByX b.val = xtime b.val := by decide +kernel

/-- `multiply_by_x` is FIPS `xtime` on every octet. -/
theorem multiplyByX_eq {b : Nat} (h : b < 256) : multiplyByX b = xtime b := multiplyByX_table ⟨b, h⟩

theorem substitute_table : ∀ b : Fin 256, substitute b.val = subByte b.val := by decide +kernel

/-- `substitute` (the inverse `x^254` and the affine map) is the FIPS S-box on every octet. -/
theorem substitute_eq {b : Nat} (h : b < 256) : substitute b = subByte b := substitute_table ⟨b, h⟩

theorem xtime_table : ∀ b : Fin 256, xtime b.val < 256 := by decide +kernel
theorem xtime_lt {b : Nat} (h : b < 256) : xtime b < 256 := xtime_table ⟨b, h⟩

set_option maxRecDepth 100000 in
theorem xtime_xor_table : ∀ x y : Fin 256, xtime (x.val ^^^ y.val) = xtime x.val ^^^ xtime y.val := by
  decide +kernel

theorem xtime_xor {a b : Nat} (ha : a < 256) (hb : b < 256) : xtime (a ^^^ b) = xtime a ^^^ xtime b :=
  xtime_xor_table ⟨a, ha⟩ ⟨b, hb⟩

theorem sbox_table : ∀ b : Fin 256, subByte b.val < 256 := by decide +kernel

theorem sbox_length : sbox.length = 256 := by decide +kernel

theorem subByte_lt (b : Nat) : subByte b < 256 := by
  by_cases h : b < 256
  · exact sbox_table ⟨b, h⟩
  · have hl : sbox.length ≤ b := by
      have : sbox.length = 256 := sbox_length
      omega
    simp [subByte, List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]

/-! ### The round operations -/

theorem octets_cons {a : Nat} {s : List Nat} : Octets (a :: s) ↔ a < 256 ∧ Octets s := by
  simp [Octets]

theorem subBytes_octets (s : List Nat) : Octets (subBytes s) := by
  intro b hb
  simp only [subBytes, List.mem_map] at hb
  obtain ⟨a, _, rfl⟩ := hb
  exact subByte_lt a

theorem shiftRows_octets {s : List Nat} (ho : Octets s) : Octets (shiftRows s) := by
  intro b hb
  simp only [shiftRows, List.mem_map] at hb
  obtain ⟨i, _, rfl⟩ := hb
  exact getD_lt ho _

theorem mixColumns_octets {s : List Nat} (ho : Octets s) : Octets (mixColumns s) := by
  have g := getD_lt ho
  have m3 : ∀ i, mul3 (s.getD i 0) < 256 := fun i => xor_lt (xtime_lt (g i)) (g i)
  have xt : ∀ i, xtime (s.getD i 0) < 256 := fun i => xtime_lt (g i)
  intro b hb
  simp only [mixColumns, List.mem_flatMap, List.mem_range, mixColumn, List.mem_cons, List.not_mem_nil,
    or_false] at hb
  obtain ⟨c, _, hb⟩ := hb
  rcases hb with rfl | rfl | rfl | rfl <;>
    exact xor_lt (xor_lt (xor_lt (by first | exact xt _ | exact m3 _ | exact g _)
      (by first | exact xt _ | exact m3 _ | exact g _)) (by first | exact xt _ | exact m3 _ | exact g _))
      (by first | exact xt _ | exact m3 _ | exact g _)

theorem zipWith_octets : ∀ {a b : List Nat}, Octets a → Octets b → Octets (List.zipWith (· ^^^ ·) a b)
  | [], _, _, _ => by simp [Octets]
  | _ :: _, [], _, _ => by simp [Octets]
  | x :: a, y :: b, ha, hb => by
    rw [octets_cons] at ha hb
    simp only [List.zipWith_cons_cons]
    exact octets_cons.2 ⟨xor_lt ha.1 hb.1, zipWith_octets ha.2 hb.2⟩

theorem addRoundKey_octets {s k : List Nat} (hs : Octets s) (hk : Octets k) : Octets (addRoundKey s k) :=
  zipWith_octets hs hk

theorem shiftRows_length (s : List Nat) : (shiftRows s).length = 16 := by simp [shiftRows]
theorem mixColumns_length (s : List Nat) : (mixColumns s).length = 16 := by
  simp [mixColumns, mixColumn, List.range_succ]
theorem subBytes_length (s : List Nat) : (subBytes s).length = s.length := by simp [subBytes]
theorem addRoundKey_length {s k : List Nat} (hs : s.length = 16) (hk : k.length = 16) :
    (addRoundKey s k).length = 16 := by simp [addRoundKey, hs, hk]

theorem addRoundKeyI_eq {s k : List Nat} (hs : s.length = 16) (hk : k.length = 16) :
    addRoundKeyI s k = addRoundKey s k := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, rfl⟩ := list16 s hs
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, rfl⟩ := list16 k hk
  simp [addRoundKeyI, loopWhile, addRoundKeyStep, at1, keyOctetAt, addRoundKey]

theorem substituteAndShift_map {s : List Nat} (hs : s.length = 16) :
    substituteAndShift s = shiftRows (s.map substitute) := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, rfl⟩ := list16 s hs
  simp [substituteAndShift, loopWhile, shiftStep, at1, shiftRows, List.range_succ]

theorem substituteAndShift_eq {s : List Nat} (hs : s.length = 16) (ho : Octets s) :
    substituteAndShift s = shiftRows (subBytes s) := by
  rw [substituteAndShift_map hs, subBytes]
  congr 1
  exact List.map_congr_left fun b hb => substitute_eq (ho b hb)

theorem mixByte_eq {t u : Nat} (p : Nat) (ht : t < 256) (hu : u < 256) :
    mixByte t u p = (t ^^^ p) ^^^ (xtime t ^^^ xtime u) := by
  rw [mixByte, multiplyByX_eq (xor_lt ht hu), xtime_xor ht hu]

theorem mixColumnI_eq (s : List Nat) (start : Nat) (ho : Octets s) :
    mixColumnI s start =
      mixColumn (at1 s start) (at1 s (start + 1)) (at1 s (start + 2)) (at1 s (start + 3)) := by
  have ha := at1_lt ho start
  have hb := at1_lt ho (start + 1)
  have hc := at1_lt ho (start + 2)
  have hd := at1_lt ho (start + 3)
  simp only [mixColumnI]
  generalize at1 s start = a at ha ⊢
  generalize at1 s (start + 1) = b at hb ⊢
  generalize at1 s (start + 2) = c at hc ⊢
  generalize at1 s (start + 3) = d at hd ⊢
  simp only [mixByte_eq _ ha hb, mixByte_eq _ hb hc, mixByte_eq _ hc hd, mixByte_eq _ hd ha, mixColumn, mul3]
  simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcancel, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]

theorem mixColumnsI_eq {s : List Nat} (ho : Octets s) : mixColumnsI s = mixColumns s := by
  rw [mixColumnsI, mixColumnI_eq s 1 ho, mixColumnI_eq s 5 ho, mixColumnI_eq s 9 ho, mixColumnI_eq s 13 ho]
  rfl

/-! ### Loops -/

theorem loopWhile_inv {σ : Type} (P : σ → Prop) (cond : σ → Bool) (step : σ → σ)
    (h : ∀ s, P s → cond s = true → P (step s)) : ∀ n s, P s → P (loopWhile cond step n s)
  | 0, _, hs => hs
  | n + 1, s, hs => by
    rw [loopWhile]
    split
    · exact loopWhile_inv P cond step h n _ (h s hs (by assumption))
    · exact hs

theorem loopWhile_length {α : Type} (n : Nat) (step : List α → List α)
    (hstep : ∀ r, (step r).length = r.length + 1) :
    ∀ fuel r, r.length ≤ n → n ≤ r.length + fuel →
      (loopWhile (fun r => decide (r.length < n)) step fuel r).length = n
  | 0, _, h1, h2 => by simp [loopWhile]; omega
  | fuel + 1, r, h1, h2 => by
    rw [loopWhile]
    by_cases hr : r.length < n
    · rw [if_pos (by simpa using hr)]
      exact loopWhile_length n step hstep fuel _ (by rw [hstep]; omega) (by rw [hstep]; omega)
    · rw [if_neg (by simpa using hr)]; omega

/-! ### Key schedule -/

theorem getD_app {α : Type} (pre L : List α) (j : Nat) (d : α) :
    (pre ++ L).getD (pre.length + j) d = L.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem expandWord_shift (pre L : List (List Nat)) (k : Nat) (hn : pre.length % 4 = 0) (hk : 4 ≤ k) :
    expandWord 4 (pre ++ L) (pre.length + k) =
      pre ++ (L ++ [xorWord (L.getD (k - 4) [])
        (if k % 4 = 0 then xorWord (subWord (rotWord (L.getD (k - 1) []))) (rcon (pre.length / 4 + k / 4))
         else L.getD (k - 1) [])]) := by
  have e1 : pre.length + k - 1 = pre.length + (k - 1) := by omega
  have e2 : pre.length + k - 4 = pre.length + (k - 4) := by omega
  have e3 : (pre.length + k) % 4 = k % 4 := by omega
  have e4 : (pre.length + k) / 4 = pre.length / 4 + k / 4 := by omega
  simp only [expandWord, e1, e2, e3, e4, getD_app, List.append_assoc]
  by_cases hk4 : k % 4 = 0 <;> simp [hk4]

theorem extendKey_length (previous word : List Nat) : (extendKey previous word).length = 16 :=
  loopWhile_length 16 _ (fun r => by simp [extendStep]) 16 [] (by simp) (by simp)

theorem extendKey_octets {previous word : List Nat} (hp : Octets previous) (hw : Octets word) :
    Octets (extendKey previous word) := by
  refine loopWhile_inv Octets _ _ (fun r hr _ => ?_) 16 [] (by simp [Octets])
  intro b hb
  simp only [extendStep, List.mem_append, List.mem_singleton] at hb
  rcases hb with hb | rfl
  · exact hr b hb
  · refine xor_lt (at1_lt hp _) ?_
    split
    · exact at1_lt hw _
    · exact at1_lt hr _

theorem rconByte_lt (r : Nat) : rconByte.getD r 0 < 256 := by
  rcases (by omega : r < 10 ∨ 10 ≤ r) with h | h
  · have : ∀ i : Fin 10, rconByte.getD i.val 0 < 256 := by decide
    exact this ⟨r, h⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [rconByte]; omega)]
    decide

theorem scheduleWord_octets {previous : List Nat} (hp : Octets previous) {rc : Nat} (hrc : rc < 256) :
    Octets (scheduleWord previous rc) := by
  have s : ∀ k, substitute (at1 previous k) < 256 := fun k => by
    rw [substitute_eq (at1_lt hp k)]; exact subByte_lt _
  intro b hb
  simp only [scheduleWord, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact xor_lt (s _) hrc
  all_goals exact s _

theorem rcon_next : ∀ r : Fin 9, multiplyByX (rconByte.getD r.val 0) = rconByte.getD (r.val + 1) 0 := by
  decide

/-- Four FIPS word expansions after the round key `previous` are the next
Brava round key `extend_key(previous, schedule_word(previous, Rcon))`. -/
theorem expand_round (pre : List (List Nat)) (prev : List Nat) (hl : prev.length = 16) (ho : Octets prev)
    (hn : pre.length % 4 = 0) :
    (List.range' (pre.length + 4) 4).foldl (expandWord 4) (pre ++ keyWords 4 prev) =
      pre ++ (keyWords 4 prev ++
        keyWords 4 (extendKey prev (scheduleWord prev (rconByte.getD (pre.length / 4) 0)))) := by
  have hr : List.range' (pre.length + 4) 4 =
      [pre.length + 4, pre.length + 5, pre.length + 6, pre.length + 7] := rfl
  rw [hr]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [expandWord_shift _ _ 4 hn (by omega), expandWord_shift _ _ 5 hn (by omega),
    expandWord_shift _ _ 6 hn (by omega), expandWord_shift _ _ 7 hn (by omega)]
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, rfl⟩ := list16 prev hl
  have h12 := ho p12 (by simp)
  have h13 := ho p13 (by simp)
  have h14 := ho p14 (by simp)
  have h15 := ho p15 (by simp)
  simp [keyWords, xorWord, subWord, rotWord, rcon, extendKey, loopWhile, extendStep, at1, scheduleWord,
    substitute_eq h12, substitute_eq h13, substitute_eq h14, substitute_eq h15, List.range_succ]

theorem keyWords_length (k : List Nat) : (keyWords 4 k).length = 4 := by simp [keyWords]

theorem flatMap_keyWords_length : ∀ ks : List (List Nat), (ks.flatMap (keyWords 4)).length = 4 * ks.length
  | [] => rfl
  | k :: ks => by
    rw [List.flatMap_cons, List.length_append, keyWords_length, flatMap_keyWords_length ks]
    simp; omega

/-- The state of `aes128_key`'s loop after `r` iterations. -/
@[irreducible] def keyRun (key : List Nat) (r : Nat) : List (List Nat) × List Nat × Nat :=
  (List.range' 1 r).foldl (fun st _ => keyStep st) ([key], key, 1)

theorem keyRun_succ (key : List Nat) (r : Nat) :
    keyRun key (r + 1) =
      ((keyRun key r).1 ++ [extendKey (keyRun key r).2.1 (scheduleWord (keyRun key r).2.1 (keyRun key r).2.2)],
       extendKey (keyRun key r).2.1 (scheduleWord (keyRun key r).2.1 (keyRun key r).2.2),
       multiplyByX (keyRun key r).2.2) := by
  unfold keyRun
  rw [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem keySchedule_inv (key : List Nat) (hl : key.length = 16) (ho : Octets key) : ∀ r, r ≤ 10 →
    ∃ ks, (keyRun key r).1 = ks ++ [(keyRun key r).2.1] ∧ ks.length = r ∧
      (r < 10 → (keyRun key r).2.2 = rconByte.getD r 0) ∧
      (∀ k ∈ (keyRun key r).1, k.length = 16 ∧ Octets k) ∧
      (List.range' 4 (4 * r)).foldl (expandWord 4) (keyWords 4 key) = (keyRun key r).1.flatMap (keyWords 4)
  | 0, _ => by unfold keyRun; exact ⟨[], rfl, rfl, fun _ => rfl, by simp [hl, ho], by simp⟩
  | r + 1, hr => by
    obtain ⟨ks, h1, h2, h3, h4, h5⟩ := keySchedule_inv key hl ho r (by omega)
    rw [keyRun_succ]
    generalize keyRun key r = st at h1 h2 h3 h4 h5 ⊢
    obtain ⟨keys, prev, c⟩ := st
    simp only at h1 h3 h4 h5 ⊢
    subst h1
    have hc := h3 (by omega)
    subst hc
    have hp := h4 prev (by simp)
    have hpre : (ks.flatMap (keyWords 4)).length = 4 * r := by rw [flatMap_keyWords_length, h2]
    have hexp := expand_round (ks.flatMap (keyWords 4)) prev hp.1 hp.2 (by omega)
    rw [hpre, show 4 * r / 4 = r by omega] at hexp
    have hnl := extendKey_length prev (scheduleWord prev (rconByte.getD r 0))
    have hno := extendKey_octets hp.2 (scheduleWord_octets hp.2 (rconByte_lt r))
    generalize extendKey prev (scheduleWord prev (rconByte.getD r 0)) = nk at hexp hnl hno ⊢
    refine ⟨ks ++ [prev], rfl, by simp [h2], fun h => rcon_next ⟨r, by omega⟩, ?_, ?_⟩
    · intro k hk
      simp only [List.mem_append, List.mem_singleton] at hk
      rcases hk with hk | rfl
      · exact h4 k (by simpa using hk)
      · exact ⟨hnl, hno⟩
    · rw [show 4 * (r + 1) = 4 * r + 4 by omega, ← List.range'_append_1 (m := 4 * r) (n := 4), List.foldl_append, h5,
        List.flatMap_append, show 4 + 4 * r = 4 * r + 4 by omega]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hexp]
      simp

theorem flatten_keyWords {k : List Nat} (hk : k.length = 16) : (keyWords 4 k).flatten = k := by
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, rfl⟩ := list16 k hk
  rfl

theorem roundKey_flatMap : ∀ (keys : List (List Nat)), (∀ k ∈ keys, k.length = 16) → ∀ r,
    roundKey (keys.flatMap (keyWords 4)) r = keys.getD r []
  | [], _, r => by simp [roundKey]
  | k :: ks, h, 0 => by
    simp only [roundKey, List.flatMap_cons, Nat.mul_zero, List.drop_zero]
    rw [List.take_append_of_le_length (by simp [keyWords_length]),
      List.take_of_length_le (by simp [keyWords_length]), flatten_keyWords (h k (by simp))]
    rfl
  | k :: ks, h, r + 1 => by
    have := roundKey_flatMap ks (fun k hk => h k (by simp [hk])) r
    simp only [roundKey, List.flatMap_cons] at this ⊢
    rw [show 4 * (r + 1) = (keyWords 4 k).length + 4 * r by rw [keyWords_length]; omega, List.drop_append,
      List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left, this]
    rfl

/-- The AES-128 key schedule: for every 16-octet key, `aes128_key` returns
the eleven FIPS 197 round keys `w[4r] … w[4r+3]` of `KeyExpansion`. -/
theorem aes128Key_eq (key : List Nat) (hl : key.length = 16) (ho : Octets key) :
    aes128Key key = some ((List.range 11).map (roundKey (keyExpansion 4 10 key))) := by
  obtain ⟨ks, h1, h2, -, h4, h5⟩ := keySchedule_inv key hl ho 10 (by omega)
  have run : aes128Key key = some (keyRun key 10).1 := by
    rw [aes128Key, if_neg (by omega), keyRun]
  rw [show (4 : Nat) * 10 = 4 * (10 + 1) - 4 from rfl] at h5
  rw [run, keyExpansion, h5]
  apply congrArg some
  generalize (keyRun key 10).1 = keys at h1 h4 ⊢
  have hlen : keys.length = 11 := by rw [h1]; simp [h2]
  apply List.ext_getElem (by simp [hlen])
  intro i hi _
  simp only [List.getElem_map, List.getElem_range]
  rw [roundKey_flatMap keys (fun k hk => (h4 k hk).1), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- `aes128_key` rejects every key that is not 16 octets. -/
theorem aes128Key_none (key : List Nat) (hl : key.length ≠ 16) : aes128Key key = none := by
  rw [aes128Key, if_pos hl]

/-! ### The cipher -/

/-- A state or round key: sixteen octets. -/
def Block (s : List Nat) : Prop := s.length = 16 ∧ Octets s

theorem foldl_inv {α β : Type} (P : α → Prop) (f g : α → β → α) : ∀ (l : List β) (a : α), P a →
    (∀ a x, x ∈ l → P a → f a x = g a x ∧ P (g a x)) → l.foldl f a = l.foldl g a ∧ P (l.foldl g a)
  | [], _, ha, _ => ⟨rfl, ha⟩
  | x :: l, a, ha, h => by
    obtain ⟨e, hp⟩ := h a x (by simp) ha
    simp only [List.foldl_cons, e]
    exact foldl_inv P f g l _ hp (fun a y hy => h a y (by simp [hy]))

theorem round_eq {s k : List Nat} (hs : Block s) (hk : Block k) :
    addRoundKeyI (mixColumnsI (substituteAndShift s)) k = addRoundKey (mixColumns (shiftRows (subBytes s))) k ∧
      Block (addRoundKey (mixColumns (shiftRows (subBytes s))) k) := by
  rw [substituteAndShift_eq hs.1 hs.2, mixColumnsI_eq (shiftRows_octets (subBytes_octets s)),
    addRoundKeyI_eq (mixColumns_length _) hk.1]
  exact ⟨rfl, addRoundKey_length (mixColumns_length _) hk.1,
    addRoundKey_octets (mixColumns_octets (shiftRows_octets (subBytes_octets s))) hk.2⟩

theorem final_eq {s k : List Nat} (hs : Block s) (hk : Block k) :
    addRoundKeyI (substituteAndShift s) k = addRoundKey (shiftRows (subBytes s)) k ∧
      Block (addRoundKey (shiftRows (subBytes s)) k) := by
  rw [substituteAndShift_eq hs.1 hs.2, addRoundKeyI_eq (shiftRows_length _) hk.1]
  exact ⟨rfl, addRoundKey_length (shiftRows_length _) hk.1,
    addRoundKey_octets (shiftRows_octets (subBytes_octets s)) hk.2⟩

theorem getD_block {keys : List (List Nat)} (hk : ∀ k ∈ keys, Block k) {r : Nat} (hr : r < keys.length) :
    Block (keys.getD r []) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
  exact hk _ (List.getElem_mem hr)

/-- `encrypt_block_fixed` with a schedule of `Nr + 1` round keys of sixteen
octets is FIPS 197 `Cipher` with `Nr` rounds and the words of those round
keys, for every block of sixteen octets (AES-128: `Nr = 10`; AES-256:
`Nr = 14`). -/
theorem encryptBlockFixed_eq (nr : Nat) (keys : List (List Nat)) (hn : keys.length = nr + 1) (h1 : 1 ≤ nr)
    (hk : ∀ k ∈ keys, Block k) (block : List Nat) (hb : Block block) :
    encryptBlockFixed keys block = cipher nr block (keys.flatMap (keyWords 4)) ∧
      Block (cipher nr block (keys.flatMap (keyWords 4))) := by
  have rk : ∀ r, roundKey (keys.flatMap (keyWords 4)) r = keys.getD r [] :=
    roundKey_flatMap keys (fun k h => (hk k h).1)
  have kb : ∀ r, r < nr + 1 → Block (keys.getD r []) := fun r h => getD_block hk (by omega)
  unfold encryptBlockFixed cipher
  simp only [rk, hn, Nat.add_sub_cancel]
  have e0 : roundKeyAt keys 1 = keys.getD 0 [] := rfl
  rw [e0, addRoundKeyI_eq hb.1 (kb 0 (by omega)).1]
  have s0 : Block (addRoundKey block (keys.getD 0 [])) :=
    ⟨addRoundKey_length hb.1 (kb 0 (by omega)).1, addRoundKey_octets hb.2 (kb 0 (by omega)).2⟩
  generalize addRoundKey block (keys.getD 0 []) = s at s0
  have er : List.range' 2 nr = (List.range' 1 (nr - 1)).map (1 + ·) ++ [nr + 1] := by
    rw [List.map_add_range']
    obtain ⟨m, rfl⟩ : ∃ m, nr = m + 1 := ⟨nr - 1, by omega⟩
    show List.range' 2 (m + 1) = List.range' 2 m ++ [m + 2]
    rw [List.range'_1_concat, Nat.add_comm]
  rw [er, List.foldl_append, List.foldl_map]
  obtain ⟨e, hs⟩ := foldl_inv Block (fun s x => encryptStep keys s (1 + x)) (round (keys.flatMap (keyWords 4)))
    (List.range' 1 (nr - 1)) s s0 (fun a x hx ha => by
      have hx' := List.mem_range'_1.mp hx
      have rx : roundKeyAt keys (1 + x) = keys.getD x [] := by
        rw [roundKeyAt, Nat.add_sub_cancel_left]
      simp only [encryptStep, hn, if_pos (show 1 + x < nr + 1 by omega), rx, round, rk]
      exact round_eq ha (kb x (by omega)))
  rw [e]
  generalize List.foldl (round (keys.flatMap (keyWords 4))) s (List.range' 1 (nr - 1)) = t at hs
  have rn : roundKeyAt keys (nr + 1) = keys.getD nr [] := by rw [roundKeyAt, Nat.add_sub_cancel]
  simp only [List.foldl_cons, List.foldl_nil, encryptStep, hn, Nat.lt_irrefl, if_false, rn]
  exact final_eq hs (kb nr (by omega))

/-- `encrypt_block` returns `NONE` exactly for a block that is not sixteen octets. -/
theorem encryptBlock_none (keys : List (List Nat)) (block : List Nat) (h : block.length ≠ 16) :
    encryptBlock keys block = none := by
  rw [encryptBlock, if_pos h]

/-- **AES-128 end to end**: for every 16-octet key and every 16-octet block,
`aes128_key` succeeds and `encrypt_block` returns the FIPS 197 AES-128
ciphertext. -/
theorem encryptBlock_aes128 (key block : List Nat) (hk : Block key) (hb : Block block) :
    ∃ keys, aes128Key key = some keys ∧ encryptBlock keys block = some (aes128 key block) ∧
      (∀ k ∈ keys, Block k) ∧ keys.length = 11 := by
  obtain ⟨ks, h1, h2, -, h4, h5⟩ := keySchedule_inv key hk.1 hk.2 10 (by omega)
  have run : aes128Key key = some (keyRun key 10).1 := by
    rw [aes128Key, if_neg (by simp [hk.1]), keyRun]
  refine ⟨(keyRun key 10).1, run, ?_, h4, by rw [h1]; simp [h2]⟩
  rw [encryptBlock, if_neg (by simp [hb.1]), aes128, keyExpansion,
    show 4 * (10 + 1) - 4 = 4 * 10 from rfl, h5]
  exact congrArg some (encryptBlockFixed_eq 10 _ (by rw [h1]; simp [h2]) (by omega) h4 block hb).1

/-! ### Axioms -/

/-- info: 'NetCrypto.AesImpl.multiplyByX_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms multiplyByX_eq

/-- info: 'NetCrypto.AesImpl.substitute_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms substitute_eq

/-- info: 'NetCrypto.AesImpl.mixColumnsI_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mixColumnsI_eq

/-- info: 'NetCrypto.AesImpl.aes128Key_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms aes128Key_eq

/-- info: 'NetCrypto.AesImpl.aes128Key_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms aes128Key_none

/-- info: 'NetCrypto.AesImpl.encryptBlockFixed_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms encryptBlockFixed_eq

/-- info: 'NetCrypto.AesImpl.encryptBlock_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms encryptBlock_none

/-- info: 'NetCrypto.AesImpl.encryptBlock_aes128' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms encryptBlock_aes128


end NetCrypto.AesImpl
