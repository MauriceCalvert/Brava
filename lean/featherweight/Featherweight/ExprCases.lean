/-
Featherweight Brava — what `Check` says of each expression form (towards T7).

Inversion of `check` and `infer` for the expression soundness proof:
- a checked expression is a literal, a record against a record type, an
  injection against a union, or an inferred one whose type fits;
- a literal is valid for the type it is checked against (`ValTy`);
- every operand of a typed primitive is itself typed.
-/
import Featherweight.PrimSound

namespace Core

open Core.Proof

theorem check_cases {fc : FnCx} {Γ : Env} {ap : Bool} {e : Expr} {T : Ty} (h : check fc Γ ap e T = .ok ()) :
    (∃ v, e = .val v ∧ literalFits fc.prog T v = true) ∨
    (∃ name fs m fts, e = .record name fs ∧
      (T = .record m fts ∨ ∃ n g, T = .named n g ∧ T.unfold = some (.record m fts)) ∧ name = m ∧
      checkFields fc Γ ap fs fts = .ok ()) ∨
    (∃ tag p nm mems mt, e = .inject tag p ∧
      (T = .union nm mems ∨ ∃ n g, T = .named n g ∧ T.unfold = some (.union nm mems)) ∧
      mems.lookup tag = some mt ∧ check fc Γ ap p mt = .ok ()) ∨
    (∃ te, infer fc Γ ap e = .ok te ∧ fits te T = true) := by
  unfold check at h
  split at h
  · split at h
    · exact .inl ⟨_, rfl, ‹_›⟩
    · simp at h
  · split at h
    · rename_i hnm; exact .inr (.inl ⟨_, _, _, _, rfl, .inl rfl, by simpa using hnm, h⟩)
    · simp at h
  · split at h
    · exact .inr (.inr (.inl ⟨_, _, _, _, _, rfl, .inl rfl, ‹_›, h⟩))
    · simp at h
  · -- a record built as a recursive group's member (#897)
    rename_i n g
    split at h
    · rename_i m fts hu
      split at h
      · rename_i hnm; exact .inr (.inl ⟨_, _, _, _, rfl, .inr ⟨n, g, rfl, hu⟩, by simpa using hnm, h⟩)
      · simp at h
    · simp at h
  · -- an injection into a recursive group's union member
    rename_i n g
    split at h
    · rename_i nm mems hu
      split at h
      · exact .inr (.inr (.inl ⟨_, _, _, _, _, rfl, .inr ⟨n, g, rfl, hu⟩, ‹_›, h⟩))
      · simp at h
    · simp at h
  · simp only [except_bind_eq_ok] at h
    obtain ⟨te, hte, h⟩ := h
    refine .inr (.inr (.inr ⟨te, hte, ?_⟩))
    cases hf : fits te T
    · simp [hf] at h
    · rfl

/-- A checked injection checks its payload in the same position as the enclosing expression. -/
theorem typed_inject {fc : FnCx} {Γ : Env} {ap : Bool} {tag : String} {p : Expr} {T : Ty}
    (h : TypedAt fc Γ ap (.inject tag p) T) : ∃ nm mems mt,
      (T = .union nm mems ∨ ∃ n g, T = .named n g ∧ T.unfold = some (.union nm mems)) ∧
      mems.lookup tag = some mt ∧ check fc Γ ap p mt = .ok () := by
  rcases h with hi | hc
  · simp [infer] at hi
  · rcases check_cases hc with ⟨_, e, _⟩ | ⟨_, _, _, _, e, _⟩ |
      ⟨_, _, nm, mems, mt, e, hT, hm, hp⟩ | ⟨_, hi, _⟩
    · cases e
    · cases e
    · cases e; exact ⟨nm, mems, mt, hT, hm, hp⟩
    · simp [infer] at hi

mutual
/-- A literal that has a type is valid for it: a literal holds no position
(a position literal is not a literal of any type). -/
theorem valFitsS_valTy {env : List (String × Binding)} {rec : Ty → Val → Bool}
    (hrec : ∀ {t : Ty} {v : Val}, rec t v = true → ValTy env t v) :
    ∀ {t : Ty} {v : Val}, valFitsS rec t v = true → ValTy env t v
  | t, v, h => by
    by_cases hn : ∃ n g, t = .named n g
    · obtain ⟨n, g, rfl⟩ := hn
      rcases valFitsS_named h with ⟨m, fts, hu, hr⟩ | ⟨m, ms, hu, hr⟩
      · exact .named hu (hrec hr)
      · exact .named hu (hrec hr)
    unfold valFitsS at h
    split at h
    all_goals first
      | (cases h; done)
      | exact .none _
      | exact .some (valFitsS_valTy hrec h)
      | exact .list fun w hw => valFitsS_valTy hrec (List.all_eq_true.mp h w hw)
      | (simp only [Bool.and_eq_true] at h
         exact .set fun w hw => valFitsS_valTy hrec (List.all_eq_true.mp h.1.2 w hw))
      | (simp only [Bool.and_eq_true] at h
         exact .map (fun kv hkv => valFitsS_valTy hrec (by
             have := List.all_eq_true.mp h.1.2 kv hkv
             simp only [Bool.and_eq_true] at this; exact this.1))
           (fun kv hkv => valFitsS_valTy hrec (by
             have := List.all_eq_true.mp h.1.2 kv hkv
             simp only [Bool.and_eq_true] at this; exact this.2)))
      | (simp only [Bool.and_eq_true] at h
         exact .record fun f t w ht hw => fieldValsFitS_valTy hrec h.2 f t w ht hw)
      | exact .union fun t ht => memberFitsS_valTy hrec h ht
      | (apply ValTy.free; simp [Ty.hasPosition]; done)
      | (exfalso; exact hn ⟨_, _, rfl⟩)
      | skip

theorem fieldValsFitS_valTy {env : List (String × Binding)} {rec : Ty → Val → Bool}
    (hrec : ∀ {t : Ty} {v : Val}, rec t v = true → ValTy env t v) : ∀ {fts : List (String × Ty)}
    {fvs : List (String × Val)}, fieldValsFitS rec fts fvs = true →
    ∀ f t w, fts.lookup f = some t → fvs.lookup f = some w → ValTy env t w
  | [], [], _, _, _, _, ht, _ => by simp at ht
  | (f, t) :: fts, (g, v) :: fvs, h, f', t', w, ht, hw => by
      simp only [fieldValsFitS, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hv⟩, hrest⟩ := h
      simp only [List.lookup_cons] at ht hw
      split at ht
      · cases ht; rename_i hfg; simp only [hfg] at hw; cases hw; exact valFitsS_valTy hrec hv
      · rename_i hfg; simp only [hfg] at hw; exact fieldValsFitS_valTy hrec hrest f' t' w ht hw
  | [], _ :: _, h, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _ => by simp [fieldValsFitS] at h

theorem memberFitsS_valTy {env : List (String × Binding)} {rec : Ty → Val → Bool}
    (hrec : ∀ {t : Ty} {v : Val}, rec t v = true → ValTy env t v) {tag : String} {p : Val} :
    ∀ {ms : List (String × Ty)} {t : Ty}, memberFitsS rec tag p ms = true → ms.lookup tag = some t → ValTy env t p
  | [], _, h, _ => by simp [memberFitsS] at h
  | (m, t') :: ms, t, h, ht => by
      simp only [memberFitsS] at h
      simp only [List.lookup_cons] at ht
      by_cases hm : m = tag
      · subst hm
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h ht
        subst ht; exact valFitsS_valTy hrec h
      · have h1 : (m == tag) = false := by simpa using hm
        have h2 : (tag == m) = false := by
          cases hh : tag == m
          · rfl
          · exact absurd (by simp at hh; exact hh.symm) hm
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h ht
        exact memberFitsS_valTy hrec h ht
end

theorem valFitsN_valTy {env : List (String × Binding)} :
    ∀ (n : Nat) {t : Ty} {v : Val}, valFitsN n t v = true → ValTy env t v
  | 0, _, _, h => by simp [valFitsN] at h
  | n + 1, _, _, h => valFitsS_valTy (fun h' => valFitsN_valTy n h') h

theorem valFits_valTy {env : List (String × Binding)} {t : Ty} {v : Val} (h : valFits t v = true) :
    ValTy env t v := valFitsN_valTy _ h

theorem tysHavePosition_map : ∀ (ps : List Param), ps.any (·.ty.hasPosition) = false →
    tysHavePosition (ps.map (·.ty)) = false
  | [], _ => rfl
  | p :: ps, h => by
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      simp only [List.map_cons, tysHavePosition, Bool.or_eq_false_iff]
      exact ⟨h.1, tysHavePosition_map ps h.2⟩

/-- A literal checked against a type is valid for it. -/
theorem literalFits_valTy {env : List (String × Binding)} {p : Program} {t : Ty} {v : Val}
    (h : literalFits p t v = true) : ValTy env t v := by
  unfold literalFits at h
  split at h
  · rename_i ps r _ _ f e
    apply ValTy.free
    unfold closureFits at h
    split at h
    · rename_i fn _
      split at h
      · rename_i envP rest hps
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨hmap, hres⟩, _⟩, _⟩, hpos⟩, hrpos⟩, _⟩, _⟩ := h
        simp only [Ty.hasPosition, Bool.or_eq_false_iff]
        refine ⟨?_, ?_⟩
        · rw [← hmap]
          apply tysHavePosition_map
          rw [hps] at hpos
          simp only [List.any_cons, Bool.or_eq_false_iff] at hpos
          exact hpos.2
        · rw [hres] at hrpos; simpa using hrpos
      · cases h
    · cases h
  · exact valFits_valTy h

/-- A list variable named by a position operation is typed (as an argument). -/
theorem listVarC_typed {fc : FnCx} {Γ : Env} {xs : String} {u : PUnit} (h : listVarC Γ xs = .ok u) :
    ∃ T, infer fc Γ true (.var xs) = .ok T := by
  unfold listVarC at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨vi, hv, _⟩ := h
  exact ⟨vi.ty, by simp [infer, hv]; rfl⟩

set_option hygiene false in
macro "argtac" : tactic => `(tactic| (
  intro a ha
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
  repeat' (first
    | (obtain ⟨_, _, h⟩ := h)
    | (obtain ⟨_, h⟩ := h)
    | (split at h <;> (try simp only [except_bind_eq_ok, except_pure_eq_ok, fail_eq_ok, false_and,
        and_false, exists_false] at h)))
  all_goals rcases ha with rfl | rfl | rfl <;>
    first
      | exact ⟨_, _, .inl ‹infer _ _ _ _ = .ok _›⟩
      | exact ⟨_, _, .inr ‹check _ _ _ _ _ = .ok _›⟩
      | (obtain ⟨T', hT'⟩ := listVarC_typed (fc := fc) ‹listVarC _ _ = .ok _›; exact ⟨true, T', .inl hT'⟩)))

/-- Every operand of a typed primitive is typed. -/
theorem prim_args_typed {fc : FnCx} {Γ : Env} {ap : Bool} {op : Prim} {args : List Expr} {T : Ty}
    (h : infer fc Γ ap (.prim op args) = .ok T) : ∀ a ∈ args, ∃ ap' Ta, TypedAt fc Γ ap' a Ta := by
  unfold infer at h
  split at h
  all_goals (try dsimp only at h)
  all_goals (try simp only [except_bind_eq_ok, except_pure_eq_ok, fail_eq_ok, false_and, and_false,
    exists_false] at h)
  all_goals (try argtac)

/-! ## Results of primitives are valid for their types -/

theorem ValTy.list_inv' {env : List (String × Binding)} {t : Ty} {v : Val} (h : ValTy env (.list t) v) :
    t.hasPosition = false ∨ ∃ ws, v = .list ws ∧ ∀ w ∈ ws, ValTy env t w := by
  cases h with
  | free h => exact .inl (by simpa [Ty.hasPosition] using h)
  | list h => exact .inr ⟨_, rfl, h⟩

theorem ValTy.set_inv' {env : List (String × Binding)} {t : Ty} {v : Val} (h : ValTy env (.set t) v) :
    t.hasPosition = false ∨ ∃ ws, v = .set ws ∧ ∀ w ∈ ws, ValTy env t w := by
  cases h with
  | free h => exact .inl (by simpa [Ty.hasPosition] using h)
  | set h => exact .inr ⟨_, rfl, h⟩

theorem ValTy.map_inv' {env : List (String × Binding)} {k vt : Ty} {v : Val} (h : ValTy env (.map k vt) v) :
    (k.hasPosition = false ∧ vt.hasPosition = false) ∨
    ∃ es, v = .map es ∧ (∀ kv ∈ es, ValTy env k kv.1) ∧ ∀ kv ∈ es, ValTy env vt kv.2 := by
  cases h with
  | free h => exact .inl (by simpa [Ty.hasPosition] using h)
  | map h1 h2 => exact .inr ⟨_, rfl, h1, h2⟩

theorem numKind_free (k : NumKind) : k.ty.hasPosition = false := by cases k <;> rfl

/-- A list value is valid when every element is (whatever the element type). -/
theorem valTy_list_of {env : List (String × Binding)} {t : Ty} {ws : List Val}
    (h : ∀ w ∈ ws, ValTy env t w) : ValTy env (.list t) (.list ws) := .list h

section opvalty
variable {env : List (String × Binding)} {s s' : St} {v : Val}

theorem index_valTy {t : Ty} {va vi : Val} (ha : ValTy env (.list t) va)
    (h : (ExceptT.run (evalPrim .index [va, vi])).run s = (.ok v, s')) : ValTy env t v := by
  rcases ha.list_inv' with hf | ⟨ws, rfl, hw⟩
  · exact .free hf
  · cases vi <;> simp only [evalPrim, run_pure, run_throw, stuck, raise] at h <;> (try cases h)
    split at h
    · cases h; rename_i k hk
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hk
      obtain ⟨j, _, hj⟩ := hk
      exact hw _ (List.mem_of_getElem? hj)
    · cases h

theorem first_valTy {op : Prim} {t : Ty} {va : Val} (hop : op = .first ∨ op = .last)
    (ha : ValTy env (.list t) va)
    (h : (ExceptT.run (evalPrim op [va])).run s = (.ok v, s')) : ValTy env t v := by
  rcases ha.list_inv' with hf | ⟨ws, rfl, hw⟩
  · exact .free hf
  · rcases hop with rfl | rfl <;>
      simp only [evalPrim, run_pure, run_throw, stuck, raise] at h <;> split at h <;> (try cases h) <;>
      rename_i hv <;>
      first
        | exact hw _ (List.mem_of_mem_head? (Option.mem_def.mpr hv))
        | exact hw _ (List.mem_of_getLast? hv)

theorem update_valTy {et : Ty} {va vi vw : Val} (ha : ValTy env (.list et) va) (hw : ValTy env et vw)
    (h : (ExceptT.run (evalPrim .update [va, vi, vw])).run s = (.ok v, s')) : ValTy env (.list et) v := by
  rcases ha.list_inv' with hf | ⟨ws, rfl, hws⟩
  · exact .free (by simpa [Ty.hasPosition] using hf)
  · cases vi <;> simp only [evalPrim, run_pure, run_throw, stuck, raise] at h <;> (try cases h)
    split at h
    · cases h
      exact .list fun u hu => (List.mem_or_eq_of_mem_set hu).elim (hws u) (fun e => e ▸ hw)
    · cases h

theorem append_valTy {et : Ty} {va vw : Val} (ha : ValTy env (.list et) va) (hw : ValTy env et vw)
    (h : (ExceptT.run (evalPrim .append [va, vw])).run s = (.ok v, s')) : ValTy env (.list et) v := by
  rcases ha.list_inv' with hf | ⟨ws, rfl, hws⟩
  · exact .free (by simpa [Ty.hasPosition] using hf)
  · simp only [evalPrim] at h
    obtain ⟨_, rfl⟩ := fits_maxLength_of_grown h
    exact .list fun u hu => by
      rcases List.mem_append.mp hu with hu | hu
      · exact hws u hu
      · simp at hu; exact hu ▸ hw

theorem remove_valTy {et : Ty} {va vi : Val} (ha : ValTy env (.list et) va)
    (h : (ExceptT.run (evalPrim .remove [va, vi])).run s = (.ok v, s')) : ValTy env (.list et) v := by
  rcases ha.list_inv' with hf | ⟨ws, rfl, hws⟩
  · exact .free (by simpa [Ty.hasPosition] using hf)
  · cases vi <;> simp only [evalPrim, run_pure, run_throw, stuck, raise] at h <;> (try cases h)
    split at h
    · cases h; exact .list fun u hu => hws u (List.mem_of_mem_eraseIdx hu)
    · cases h

theorem concat_valTy {et : Ty} {va vb : Val} (ha : ValTy env (.list et) va) (hb : ValTy env (.list et) vb)
    (h : (ExceptT.run (evalPrim .concat [va, vb])).run s = (.ok v, s')) : ValTy env (.list et) v := by
  rcases ha.list_inv' with hf | ⟨ws, rfl, hws⟩
  · exact .free (by simpa [Ty.hasPosition] using hf)
  rcases hb.list_inv' with hf | ⟨us, rfl, hus⟩
  · exact .free (by simpa [Ty.hasPosition] using hf)
  simp only [evalPrim] at h
  obtain ⟨_, rfl⟩ := fits_maxLength_of_grown h
  exact .list fun u hu => by
    rcases List.mem_append.mp hu with hu | hu
    · exact hws u hu
    · exact hus u hu

theorem insertSet_valTy {et : Ty} {va vw : Val} (ha : ValTy env (.set et) va) (hw : ValTy env et vw)
    (h : (ExceptT.run (evalPrim .insert [va, vw])).run s = (.ok v, s')) : ValTy env (.set et) v := by
  rcases ha.set_inv' with hf | ⟨ws, rfl, hws⟩
  · exact .free (by simpa [Ty.hasPosition] using hf)
  · simp only [evalPrim] at h
    split at h
    · rename_i ys hys
      obtain ⟨_, rfl⟩ := fits_maxLength_of_grown h
      exact .set fun u hu => (insertSorted_mem hys u hu).elim (fun e => e ▸ hw) (hws u)
    · cases h

theorem insertMap_valTy {kt vt : Ty} {va vk vw : Val} (ha : ValTy env (.map kt vt) va)
    (hk : ValTy env kt vk) (hw : ValTy env vt vw)
    (h : (ExceptT.run (evalPrim .insert [va, vk, vw])).run s = (.ok v, s')) : ValTy env (.map kt vt) v := by
  rcases ha.map_inv' with hf | ⟨es, rfl, hks, hvs⟩
  · exact .free (by simpa [Ty.hasPosition] using hf)
  · simp only [evalPrim] at h
    split at h
    · rename_i fs hfs
      obtain ⟨_, rfl⟩ := fits_maxLength_of_grown h
      exact .map (fun u hu => (insertEntry_mem hfs u hu).elim (fun e => e ▸ hk) (hks u))
        (fun u hu => (insertEntry_mem hfs u hu).elim (fun e => e ▸ hw) (hvs u))
    · cases h

theorem get_valTy {kt vt : Ty} {va vk : Val} (ha : ValTy env (.map kt vt) va)
    (h : (ExceptT.run (evalPrim .get [va, vk])).run s = (.ok v, s')) : ValTy env (.opt vt) v := by
  rcases ha.map_inv' with hf | ⟨es, rfl, _, hvs⟩
  · exact .free (by simpa [Ty.hasPosition] using hf.2)
  · simp only [evalPrim, run_pure] at h
    cases h
    split
    · rename_i w hw
      obtain ⟨kv, hm, rfl⟩ := lookup_mem_snd hw
      exact .some (hvs kv hm)
    · exact .none _

theorem mapAt_valTy {kt vt : Ty} {va vk : Val} (ha : ValTy env (.map kt vt) va)
    (h : (ExceptT.run (evalPrim .mapAt [va, vk])).run s = (.ok v, s')) : ValTy env vt v := by
  rcases ha.map_inv' with hf | ⟨es, rfl, _, hvs⟩
  · exact .free (by simpa [Ty.hasPosition] using hf.2)
  · simp only [evalPrim] at h
    split at h
    · rename_i w hw
      simp only [run_pure] at h
      cases h
      obtain ⟨kv, hm, rfl⟩ := lookup_mem_snd hw
      exact hvs kv hm
    · have hf := congrArg Prod.fst h; simp [raise, run_throw] at hf

end opvalty

section posvalty
variable {env : List (String × Binding)} {s s' : St} {v : Val}

theorem nonempty_len {ls : List Val} (h : ¬ls.isEmpty = true) : 1 ≤ (ls.length : Int) := by
  have : ls ≠ [] := by simpa [List.isEmpty_iff] using h
  have := List.length_pos_iff.mpr this
  omega

theorem firstPos_valTy {xs : String} {b : Binding} {va : Val}
    (hb : env.lookup xs = some b) (hv : b.val = some va)
    (h : (ExceptT.run (evalPrim .firstPos [va])).run s = (.ok v, s')) :
    ValTy env (.opt (.position xs)) v := by
  cases va <;> simp only [evalPrim, run_pure, stuck] at h <;> (try cases h)
  split
  · exact .none _
  · rename_i hne; exact .some (.pos hb hv (Int.le_refl 1) (nonempty_len hne))

theorem lastPos_valTy {xs : String} {b : Binding} {va : Val}
    (hb : env.lookup xs = some b) (hv : b.val = some va)
    (h : (ExceptT.run (evalPrim .lastPos [va])).run s = (.ok v, s')) :
    ValTy env (.opt (.position xs)) v := by
  cases va <;> simp only [evalPrim, run_pure, stuck] at h <;> (try cases h)
  split
  · exact .none _
  · rename_i hne; exact .some (.pos hb hv (nonempty_len hne) (Int.le_refl _))

theorem tryPos_valTy {xs : String} {b : Binding} {va vk : Val}
    (hb : env.lookup xs = some b) (hv : b.val = some va)
    (h : (ExceptT.run (evalPrim .tryPos [va, vk])).run s = (.ok v, s')) :
    ValTy env (.opt (.position xs)) v := by
  cases va <;> cases vk <;> simp only [evalPrim, run_pure, stuck] at h <;> (try cases h)
  split
  · rename_i hn; exact .some (.pos hb hv hn.1 hn.2)
  · exact .none _

theorem nextPos_valTy {xs : String} {b : Binding} {va vq : Val}
    (hb : env.lookup xs = some b) (hv : b.val = some va) (hq : ValTy env (.position xs) vq)
    (h : (ExceptT.run (evalPrim .nextPos [va, vq])).run s = (.ok v, s')) :
    ValTy env (.opt (.position xs)) v := by
  obtain ⟨n, rfl, b', ls, hb', hv', h1, h2⟩ := hq.position_inv
  rw [hb] at hb'; cases hb'; rw [hv] at hv'; cases hv'
  simp only [evalPrim, run_pure] at h
  cases h
  split
  · rename_i hn; exact .some (.pos hb hv (by omega) hn)
  · exact .none _

theorem prevPos_valTy {xs : String} {vq : Val} (hq : ValTy env (.position xs) vq)
    (h : (ExceptT.run (evalPrim .prevPos [vq])).run s = (.ok v, s')) :
    ValTy env (.opt (.position xs)) v := by
  obtain ⟨n, rfl, b, ls, hb, hv, h1, h2⟩ := hq.position_inv
  simp only [evalPrim, run_pure] at h
  cases h
  split
  · rename_i hn; exact .some (.pos hb hv (by omega) (by omega))
  · exact .none _

theorem midpoint_valTy {xs : String} {va vb : Val} (ha : ValTy env (.position xs) va)
    (hb : ValTy env (.position xs) vb)
    (h : (ExceptT.run (evalPrim .midpoint [va, vb])).run s = (.ok v, s')) :
    ValTy env (.position xs) v := by
  obtain ⟨n, rfl, b, ls, hb1, hv1, h1, h2⟩ := ha.position_inv
  obtain ⟨m, rfl, b', ls', hb2, hv2, h3, h4⟩ := hb.position_inv
  rw [hb1] at hb2; cases hb2; rw [hv1] at hv2; cases hv2
  simp only [evalPrim, run_pure] at h
  cases h
  have hm := Itv.midpoint_mem (Itv.mem_range h1 h2) (Itv.mem_range h3 h4)
  simp only [Itv.join, Itv.range, Itv.mem] at hm
  exact .pos hb1 hv1 (by have := hm.1 1 (by simp); omega) (by have := hm.2 ls.length (by simp); omega)

end posvalty

/-- An iterator type carries no position (a position is only a whole type, R-02-POS-7). -/
theorem iterTy_free {env : List (String × Binding)} {t : Ty} {va : Val} (ha : ValTy env (.iter t) va) :
    t.hasPosition = false := by
  cases ha; simpa [Ty.hasPosition] using ‹_›

/-- A code point type holds no position (a `Ty.range`). -/
@[simp] theorem codePointTy_hasPosition : codePointTy.hasPosition = false := rfl

set_option hygiene false in
macro "decomp" : tactic => `(tactic| (
  repeat' (first
    | (obtain ⟨_, _, hinf⟩ := hinf)
    | (obtain ⟨_, hinf⟩ := hinf)
    | (split at hinf <;> (try simp only [except_bind_eq_ok, except_pure_eq_ok, fail_eq_ok, false_and,
        and_false, exists_false] at hinf)))))

/-- **A primitive's result is valid for its static type** (positions, R51). -/
theorem prim_valTy {fc : FnCx} {Γ : Env} {ap : Bool} {op : Prim} {args : List Expr} {T : Ty}
    {env : List (String × Binding)} {vs : List Val} {v : Val} {s s' : St}
    (hinf : infer fc Γ ap (.prim op args) = .ok T)
    (hargs : All2 (fun a w => ∀ ap' Ta, TypedAt fc Γ ap' a Ta → ValTy env Ta w) args vs)
    (hvar : All2 (fun a w => ∀ x, a = .var x → ∃ b, env.lookup x = some b ∧ b.val = some w) args vs)
    (h : (ExceptT.run (evalPrim op vs)).run s = (.ok v, s')) : ValTy env T v := by
  unfold infer at hinf
  split at hinf
  all_goals (try dsimp only at hinf)
  all_goals (try simp only [except_bind_eq_ok, except_pure_eq_ok, fail_eq_ok, false_and, and_false,
    exists_false] at hinf)
  all_goals decomp
  all_goals (try subst hinf)
  all_goals (try (apply ValTy.free; simp [Ty.hasPosition, numKind_free]; done))
  all_goals (rcases hargs with _ | ⟨hA, _ | ⟨hB, _ | ⟨hC, _ | _⟩⟩⟩ <;>
    rcases hvar with _ | ⟨hvA, _ | ⟨hvB, _ | ⟨hvC, _ | _⟩⟩⟩)
  all_goals first
    | exact index_valTy (hA false _ (.inl ‹_›)) h
    | exact index_valTy (hA true _ (.inl ‹_›)) h
    | exact append_valTy (hA ap _ (.inl ‹_›)) (hB ap _ (.inr ‹_›)) h
    | exact first_valTy (.inl rfl) (hA false _ (.inl ‹_›)) h
    | exact first_valTy (.inr rfl) (hA false _ (.inl ‹_›)) h
    | exact update_valTy (hA false _ (.inl ‹_›)) (hC false _ (.inr ‹_›)) h
    | exact append_valTy (hA false _ (.inl ‹_›)) (hB false _ (.inr ‹_›)) h
    | exact remove_valTy (hA false _ (.inl ‹_›)) h
    | exact concat_valTy (hA false _ (.inl ‹_›)) (hB false _ (.inr ‹_›)) h
    | exact insertSet_valTy (hA false _ (.inl ‹_›)) (hB false _ (.inr ‹_›)) h
    | exact insertMap_valTy (hA false _ (.inl ‹_›)) (hB false _ (.inr ‹_›)) (hC false _ (.inr ‹_›)) h
    | exact get_valTy (hA false _ (.inl ‹_›)) h
    | exact mapAt_valTy (hA false _ (.inl ‹_›)) h
    | (obtain ⟨b, hb, hv⟩ := hvA _ rfl; exact firstPos_valTy hb hv h)
    | (obtain ⟨b, hb, hv⟩ := hvA _ rfl; exact lastPos_valTy hb hv h)
    | (obtain ⟨b, hb, hv⟩ := hvA _ rfl; exact tryPos_valTy hb hv h)
    | (obtain ⟨b, hb, hv⟩ := hvA _ rfl; exact nextPos_valTy hb hv (hB false _ (.inr ‹_›)) h)
    | exact prevPos_valTy (hA false _ (.inl ‹_›)) h
    | exact midpoint_valTy (hA false _ (.inl ‹_›)) (hB false _ (.inr ‹_›)) h
    | exact .free (by simpa [Ty.hasPosition] using iterTy_free (hA _ _ (.inl ‹_›)))
    | (apply ValTy.free; simp only [Ty.hasPosition]; simp_all; done)
    | skip

/-! ## A position's type: from `Check` to the run -/

theorem fits_to_position {te : Ty} {xs : String} (h : fits te (.position xs) = true) : te = .position xs := by
  cases te <;> simp [fits] at h
  subst h; rfl

theorem valFits_position {xs : String} {v : Val} : valFits (.position xs) v = false := by
  cases v <;> rfl

/-- An operand `Check` checked against `Position(xs)` has that type. -/
theorem check_position {fc : FnCx} {Γ : Env} {ap : Bool} {e : Expr} {xs : String}
    (h : check fc Γ ap e (.position xs) = .ok ()) : infer fc Γ ap e = .ok (.position xs) := by
  rcases check_cases h with ⟨v, rfl, hl⟩ | ⟨_, _, _, _, _, ht, _⟩ | ⟨_, _, _, _, _, _, ht, _⟩ | ⟨te, hte, hf⟩
  · unfold literalFits at hl
    split at hl
    · cases ‹Ty.position xs = Ty.fn _ _ _ _›
    · simp [valFits_position] at hl
  · rcases ht with ht | ⟨_, _, ht, _⟩ <;> cases ht
  · rcases ht with ht | ⟨_, _, ht, _⟩ <;> cases ht
  · rw [hte, fits_to_position hf]

/-- The proof layer's type of an expression, when `Check` typed it too, is
`Check`'s. -/
theorem exprTy_agree {prog : Program} {fn : Fn} {st : AState} {fc : FnCx} {Γ : Env}
    {env : List (String × Binding)} (hinv : EInv pg st Γ env) (hp : fc.prog = prog) {e : Expr} {T T' : Ty}
    (h1 : exprTy prog fn st e = some T') (h2 : infer fc Γ false e = .ok T) : T = T' := by
  unfold exprTy at h1
  dsimp only at h1
  split at h1
  · rename_i T'' hT''
    cases h1
    exact infer_agree fc { prog := prog, fn := fn } hp Γ (envOf st) hinv.tyAgree false e T T' h2 hT''
  · cases h1

theorem exprTy_val_ne {prog : Program} {fn : Fn} {st : AState} {v : Val} {xs : String} :
    exprTy prog fn st (.val v) ≠ some (.position xs) := by
  intro h
  unfold exprTy at h
  dsimp only at h
  cases v <;> unfold infer at h <;> simp [fail, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
  -- a float literal: on its format's grid, or rejected
  split at h
  · rename_i heq; cases h; split at heq <;> cases heq
  · simp at h
  -- a list literal: a string of code points, or rejected
  case list vs => split at h <;> rename_i heq <;> split at heq <;> simp_all

/-- **A positioned subscript's index is a valid position of its list** (R51):
`Check` typed the index as `Position(xs)` (the proof layer's type agrees),
and every live position is valid. -/
theorem positioned_valid {prog : Program} {fn : Fn} {st : AState} {fc : FnCx} {Γ : Env}
    {env : List (String × Binding)} {ap : Bool} {op : Prim} {args : List Expr} {T : Ty} {vs : List Val}
    (hinv : EInv pg st Γ env) (hp : fc.prog = prog)
    (hpos : positionedSubscript prog fn st op args = true)
    (hinf : infer fc Γ ap (.prim op args) = .ok T)
    (hargs : All2 (fun a w => ∀ ap' Ta, TypedAt fc Γ ap' a Ta → ValTy env Ta w) args vs)
    (hvar : All2 (fun a w => ∀ x, a = .var x → ∃ b, env.lookup x = some b ∧ b.val = some w) args vs) :
    IndexValid vs := by
  unfold positionedSubscript at hpos
  split at hpos
  all_goals (try (simp at hpos; done))
  all_goals (
    have hT := beq_iff_eq.mp hpos
    unfold infer at hinf
    dsimp only at hinf
    simp only [except_bind_eq_ok, except_pure_eq_ok, fail_eq_ok] at hinf
    decomp
    rcases check_cases ‹check fc Γ false _ .integral = .ok _› with
      ⟨v, rfl, _⟩ | ⟨_, _, _, _, _, ht, _⟩ | ⟨_, _, _, _, _, _, ht, _⟩ | ⟨te, hte, _⟩
    · exact absurd hT exprTy_val_ne
    · rcases ht with ht | ⟨_, _, ht, _⟩ <;> cases ht
    · rcases ht with ht | ⟨_, _, ht, _⟩ <;> cases ht
    · have := exprTy_agree hinv hp hT hte
      subst this
      rcases hargs with _ | ⟨hA, _ | ⟨hB, rest⟩⟩
      rcases hvar with _ | ⟨hvA, _⟩
      obtain ⟨n, rfl, b, ls, hb, hv, h1, h2⟩ := (hB false _ (.inl hte)).position_inv
      obtain ⟨b', hb', hv'⟩ := hvA _ rfl
      rw [hb] at hb'; cases hb'; rw [hv] at hv'; cases hv'
      intro xs' i' rest' he
      simp only [List.cons.injEq, Val.list.injEq, Val.int.injEq] at he
      obtain ⟨rfl, rfl, -⟩ := he
      exact ⟨h1, h2⟩)

/-- The position operand of `next` / `previous` is a valid position, so in
`1..MAX_LENGTH`. -/
theorem posArg_ok {fc : FnCx} {Γ : Env} {env : List (String × Binding)} {ap : Bool} {op : Prim}
    {args : List Expr} {T : Ty} {vs : List Val} (hfe : EnvFits env)
    (hinf : infer fc Γ ap (.prim op args) = .ok T)
    (hargs : All2 (fun a w => ∀ ap' Ta, TypedAt fc Γ ap' a Ta → ValTy env Ta w) args vs) :
    PosArgOk op vs := by
  have bound : ∀ xs w, ValTy env (.position xs) w → ∃ n, w = .int n ∧ 1 ≤ n ∧ n ≤ (MAX_LENGTH : Int) := by
    intro xs w hw
    obtain ⟨n, rfl, b, ls, hb, hv, h1, h2⟩ := hw.position_inv
    have := (hfe.lookup hb hv).list_inv.1
    exact ⟨n, rfl, h1, by omega⟩
  by_cases hop : op = .nextPos ∨ op = .prevPos
  · rcases hop with rfl | rfl <;> unfold infer at hinf <;> dsimp only at hinf <;> split at hinf <;>
      (try simp only [except_bind_eq_ok, except_pure_eq_ok, fail_eq_ok] at hinf) <;> (try decomp)
    all_goals (try (simp at hinf; done))
    all_goals (try contradiction)
    all_goals (rcases hargs with _ | ⟨hA, _ | ⟨hB, _ | _⟩⟩)
    all_goals first
      | (obtain ⟨n, rfl, h1, h2⟩ := bound _ _ (hB false _ (.inl (check_position ‹check _ _ _ _ (.position _) = .ok _›)))
         exact ⟨h1, h2⟩)
      | (obtain ⟨n, rfl, h1, h2⟩ := bound _ _ (hA false _ (.inl ‹infer _ _ _ _ = .ok (.position _)›))
         exact ⟨h1, h2⟩)
      | skip
  · unfold PosArgOk
    split
    · exact absurd (.inl rfl) hop
    · exact absurd (.inr rfl) hop
    · trivial

end Core
