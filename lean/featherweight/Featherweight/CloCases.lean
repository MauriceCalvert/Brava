/-
Featherweight Brava — every primitive keeps the closures of its operands (T7, finding #450).

A primitive builds its result from its operands' elements and from scalars, so the
closures of a result valid for its static type (`CloTy`) are those of its operands.
-/
import Featherweight.ExprCases

namespace Core

open Core.Proof

section opclo
variable {pg : Program} {s s' : St} {v : Val}

theorem index_cloTy {t : Ty} {va vi : Val} (ha : CloTy pg (.list t) va)
    (h : (ExceptT.run (evalPrim .index [va, vi])).run s = (.ok v, s')) : CloTy pg t v := by
  rcases ha.list_inv with hf | ⟨ws, rfl, hw⟩
  · exact .free hf
  · cases vi <;> simp only [evalPrim, run_pure, run_throw, stuck, raise] at h <;> (try cases h)
    split at h
    · cases h; rename_i k hk
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hk
      obtain ⟨j, _, hj⟩ := hk
      exact hw _ (List.mem_of_getElem? hj)
    · cases h

theorem first_cloTy {op : Prim} {t : Ty} {va : Val} (hop : op = .first ∨ op = .last)
    (ha : CloTy pg (.list t) va)
    (h : (ExceptT.run (evalPrim op [va])).run s = (.ok v, s')) : CloTy pg t v := by
  rcases ha.list_inv with hf | ⟨ws, rfl, hw⟩
  · exact .free hf
  · rcases hop with rfl | rfl <;>
      simp only [evalPrim, run_pure, run_throw, stuck, raise] at h <;> split at h <;> (try cases h) <;>
      rename_i hv <;>
      first
        | exact hw _ (List.mem_of_mem_head? (Option.mem_def.mpr hv))
        | exact hw _ (List.mem_of_getLast? hv)

theorem update_cloTy {et : Ty} {va vi vw : Val} (ha : CloTy pg (.list et) va) (hw : CloTy pg et vw)
    (h : (ExceptT.run (evalPrim .update [va, vi, vw])).run s = (.ok v, s')) : CloTy pg (.list et) v := by
  rcases ha.list_inv with hf | ⟨ws, rfl, hws⟩
  · exact .free (by simpa [Ty.hasFn] using hf)
  · cases vi <;> simp only [evalPrim, run_pure, run_throw, stuck, raise] at h <;> (try cases h)
    split at h
    · cases h
      exact .list fun u hu => (List.mem_or_eq_of_mem_set hu).elim (hws u) (fun e => e ▸ hw)
    · cases h

theorem append_cloTy {et : Ty} {va vw : Val} (ha : CloTy pg (.list et) va) (hw : CloTy pg et vw)
    (h : (ExceptT.run (evalPrim .append [va, vw])).run s = (.ok v, s')) : CloTy pg (.list et) v := by
  rcases ha.list_inv with hf | ⟨ws, rfl, hws⟩
  · exact .free (by simpa [Ty.hasFn] using hf)
  · simp only [evalPrim] at h
    obtain ⟨_, rfl⟩ := fits_maxLength_of_grown h
    exact .list fun u hu => by
      rcases List.mem_append.mp hu with hu | hu
      · exact hws u hu
      · simp at hu; exact hu ▸ hw

theorem remove_cloTy {et : Ty} {va vi : Val} (ha : CloTy pg (.list et) va)
    (h : (ExceptT.run (evalPrim .remove [va, vi])).run s = (.ok v, s')) : CloTy pg (.list et) v := by
  rcases ha.list_inv with hf | ⟨ws, rfl, hws⟩
  · exact .free (by simpa [Ty.hasFn] using hf)
  · cases vi <;> simp only [evalPrim, run_pure, run_throw, stuck, raise] at h <;> (try cases h)
    split at h
    · cases h; exact .list fun u hu => hws u (List.mem_of_mem_eraseIdx hu)
    · cases h

theorem concat_cloTy {et : Ty} {va vb : Val} (ha : CloTy pg (.list et) va) (hb : CloTy pg (.list et) vb)
    (h : (ExceptT.run (evalPrim .concat [va, vb])).run s = (.ok v, s')) : CloTy pg (.list et) v := by
  rcases ha.list_inv with hf | ⟨ws, rfl, hws⟩
  · exact .free (by simpa [Ty.hasFn] using hf)
  rcases hb.list_inv with hf | ⟨us, rfl, hus⟩
  · exact .free (by simpa [Ty.hasFn] using hf)
  simp only [evalPrim] at h
  obtain ⟨_, rfl⟩ := fits_maxLength_of_grown h
  exact .list fun u hu => by
    rcases List.mem_append.mp hu with hu | hu
    · exact hws u hu
    · exact hus u hu

theorem insertSet_cloTy {et : Ty} {va vw : Val} (ha : CloTy pg (.set et) va) (hw : CloTy pg et vw)
    (h : (ExceptT.run (evalPrim .insert [va, vw])).run s = (.ok v, s')) : CloTy pg (.set et) v := by
  rcases ha.set_inv with hf | ⟨ws, rfl, hws⟩
  · exact .free (by simpa [Ty.hasFn] using hf)
  · simp only [evalPrim] at h
    split at h
    · rename_i ys hys
      obtain ⟨_, rfl⟩ := fits_maxLength_of_grown h
      exact .set fun u hu => (insertSorted_mem hys u hu).elim (fun e => e ▸ hw) (hws u)
    · cases h

theorem insertMap_cloTy {kt vt : Ty} {va vk vw : Val} (ha : CloTy pg (.map kt vt) va)
    (hk : CloTy pg kt vk) (hw : CloTy pg vt vw)
    (h : (ExceptT.run (evalPrim .insert [va, vk, vw])).run s = (.ok v, s')) : CloTy pg (.map kt vt) v := by
  rcases ha.map_inv with hf | ⟨es, rfl, hks, hvs⟩
  · exact .free (by simp [Ty.hasFn, hf.1, hf.2])
  · simp only [evalPrim] at h
    split at h
    · rename_i fs hfs
      obtain ⟨_, rfl⟩ := fits_maxLength_of_grown h
      exact .map (fun u hu => (insertEntry_mem hfs u hu).elim (fun e => e ▸ hk) (hks u))
        (fun u hu => (insertEntry_mem hfs u hu).elim (fun e => e ▸ hw) (hvs u))
    · cases h

theorem get_cloTy {kt vt : Ty} {va vk : Val} (ha : CloTy pg (.map kt vt) va)
    (h : (ExceptT.run (evalPrim .get [va, vk])).run s = (.ok v, s')) : CloTy pg (.opt vt) v := by
  rcases ha.map_inv with hf | ⟨es, rfl, _, hvs⟩
  · exact .free (by simpa [Ty.hasFn] using hf.2)
  · simp only [evalPrim, run_pure] at h
    cases h
    split
    · rename_i w hw
      obtain ⟨kv, hm, rfl⟩ := lookup_mem_snd hw
      exact .some (hvs kv hm)
    · exact .none _

theorem mapAt_cloTy {kt vt : Ty} {va vk : Val} (ha : CloTy pg (.map kt vt) va)
    (h : (ExceptT.run (evalPrim .mapAt [va, vk])).run s = (.ok v, s')) : CloTy pg vt v := by
  rcases ha.map_inv with hf | ⟨es, rfl, _, hvs⟩
  · exact .free (by simpa [Ty.hasFn] using hf.2)
  · simp only [evalPrim] at h
    split at h
    · rename_i w hw
      simp only [run_pure] at h
      cases h
      obtain ⟨kv, hm, rfl⟩ := lookup_mem_snd hw
      exact hvs kv hm
    · have hf := congrArg Prod.fst h; simp [raise, run_throw] at hf

theorem iterOf_cloTy {t : Ty} {va : Val}
    (ha : CloTy pg (.list t) va ∨ CloTy pg (.set t) va)
    (h : (ExceptT.run (evalPrim .iterOf [va])).run s = (.ok v, s')) : CloTy pg (.iter t) v := by
  rcases ha with ha | ha
  · rcases ha.list_inv with hf | ⟨ws, rfl, hw⟩
    · exact .free (by simpa [Ty.hasFn] using hf)
    · simp only [evalPrim, run_pure] at h; cases h; exact .iter hw
  · rcases ha.set_inv with hf | ⟨ws, rfl, hw⟩
    · exact .free (by simpa [Ty.hasFn] using hf)
    · simp only [evalPrim, run_pure] at h; cases h; exact .iter hw

theorem entry_cloTy {kt vt : Ty} {a b : Val} (ha : CloTy pg kt a) (hb : CloTy pg vt b) :
    CloTy pg (entryTy kt vt) (entryVal a b) :=
  .record fun f t w ht hw => by
    simp only [entryTy, entryVal, List.lookup_cons, List.lookup_nil] at ht hw
    by_cases h1 : f = "key"
    · subst h1; simp at ht hw; subst ht; subst hw; exact ha
    · by_cases h2 : f = "value"
      · subst h2; simp at ht hw; subst ht; subst hw; exact hb
      · have e1 : (f == "key") = false := by simpa using h1
        have e2 : (f == "value") = false := by simpa using h2
        rw [e1, e2] at ht; cases ht

theorem iterOfMap_cloTy {kt vt : Ty} {va : Val} (ha : CloTy pg (.map kt vt) va)
    (h : (ExceptT.run (evalPrim .iterOf [va])).run s = (.ok v, s')) : CloTy pg (.iter (entryTy kt vt)) v := by
  rcases ha.map_inv with hf | ⟨es, rfl, hks, hvs⟩
  · exact .free (by simp [Ty.hasFn, entryTy, fieldsHaveFn, hf.1, hf.2])
  · simp only [evalPrim, run_pure] at h; cases h
    exact .iter fun w hw => by
      simp only [iterElems, List.mem_map] at hw
      obtain ⟨kv, hm, rfl⟩ := hw
      exact entry_cloTy (hks kv hm) (hvs kv hm)

theorem iterNext_cloTy {t : Ty} {va : Val} (ha : CloTy pg (.iter t) va)
    (h : (ExceptT.run (evalPrim .iterNext [va])).run s = (.ok v, s')) : CloTy pg (.opt t) v := by
  rcases ha.iter_inv with hf | ⟨src, k, rfl, hw⟩
  · exact .free (by simpa [Ty.hasFn] using hf)
  · cases src <;> simp only [evalPrim, run_pure, run_throw, stuck] at h <;> (try cases h)
    all_goals split
    all_goals first
      | exact .none _
      | (rename_i w hk; exact .some (hw _ (List.mem_of_getElem? hk)))
      | (rename_i kv hk
         exact .some (hw _ (by simp only [iterElems, List.mem_map]; exact ⟨kv, List.mem_of_getElem? hk, rfl⟩)))

theorem iterAdvance_cloTy {t : Ty} {va : Val} (ha : CloTy pg (.iter t) va)
    (h : (ExceptT.run (evalPrim .iterAdvance [va])).run s = (.ok v, s')) : CloTy pg (.iter t) v := by
  rcases ha.iter_inv with hf | ⟨src, k, rfl, hw⟩
  · exact .free (by simpa [Ty.hasFn] using hf)
  · simp only [evalPrim, run_pure] at h; cases h; exact .iter hw

theorem some_cloTy {t : Ty} {va : Val} (ha : CloTy pg t va)
    (h : (ExceptT.run (evalPrim .some [va])).run s = (.ok v, s')) : CloTy pg (.opt t) v := by
  simp only [evalPrim, run_pure] at h; cases h; exact .some ha

end opclo

theorem numKind_noFn (k : NumKind) : k.ty.hasFn = false := by cases k <;> rfl

/-- **A primitive's result keeps its operands' closures** (finding #450). -/
theorem prim_cloTy {pg : Program} {fc : FnCx} {Γ : Env} {ap : Bool} {op : Prim} {args : List Expr} {T : Ty}
    {vs : List Val} {v : Val} {s s' : St}
    (hinf : infer fc Γ ap (.prim op args) = .ok T)
    (hargs : All2 (fun a w => ∀ ap' Ta, TypedAt fc Γ ap' a Ta → CloTy pg Ta w) args vs)
    (h : (ExceptT.run (evalPrim op vs)).run s = (.ok v, s')) : CloTy pg T v := by
  unfold infer at hinf
  split at hinf
  all_goals (try dsimp only at hinf)
  all_goals (try simp only [except_bind_eq_ok, except_pure_eq_ok, fail_eq_ok, false_and, and_false,
    exists_false] at hinf)
  all_goals decomp
  all_goals (try subst hinf)
  all_goals (try (apply CloTy.free; simp [Ty.hasFn, numKind_noFn]; done))
  all_goals (rcases hargs with _ | ⟨hA, _ | ⟨hB, _ | ⟨hC, _ | _⟩⟩⟩)
  all_goals first
    | exact index_cloTy (hA false _ (.inl ‹_›)) h
    | exact index_cloTy (hA true _ (.inl ‹_›)) h
    | exact append_cloTy (hA ap _ (.inl ‹_›)) (hB ap _ (.inr ‹_›)) h
    | exact first_cloTy (.inl rfl) (hA false _ (.inl ‹_›)) h
    | exact first_cloTy (.inr rfl) (hA false _ (.inl ‹_›)) h
    | exact update_cloTy (hA false _ (.inl ‹_›)) (hC false _ (.inr ‹_›)) h
    | exact append_cloTy (hA false _ (.inl ‹_›)) (hB false _ (.inr ‹_›)) h
    | exact remove_cloTy (hA false _ (.inl ‹_›)) h
    | exact concat_cloTy (hA false _ (.inl ‹_›)) (hB false _ (.inr ‹_›)) h
    | exact insertSet_cloTy (hA false _ (.inl ‹_›)) (hB false _ (.inr ‹_›)) h
    | exact insertMap_cloTy (hA false _ (.inl ‹_›)) (hB false _ (.inr ‹_›)) (hC false _ (.inr ‹_›)) h
    | exact get_cloTy (hA false _ (.inl ‹_›)) h
    | exact mapAt_cloTy (hA false _ (.inl ‹_›)) h
    | (subst_vars; exact iterOf_cloTy (.inl (hA _ _ (.inl ‹_›))) h)
    | (subst_vars; exact iterOf_cloTy (.inr (hA _ _ (.inl ‹_›))) h)
    | (subst_vars; exact iterOfMap_cloTy (hA _ _ (.inl ‹_›)) h)
    | (subst_vars; apply CloTy.free; simp [Ty.hasFn, codePointTy]; done)
    | exact iterNext_cloTy (hA _ _ (.inl ‹_›)) h
    | exact iterAdvance_cloTy (hA _ _ (.inl ‹_›)) h
    | exact some_cloTy (hA _ _ (.inl ‹_›)) h
    | skip

theorem instTy_fn {sub : List (String × String)} : ∀ {t t' : Ty}, instTy sub t = some t' → t'.hasFn = true → t' = t
  | .position q, t', h, hf => by
      simp only [instTy, Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h; simp [Ty.hasFn] at hf
  | .opt t0, t', h, hf => by
      simp only [instTy, Option.map_eq_map, Option.map_eq_some_iff] at h
      obtain ⟨t0', h0, rfl⟩ := h
      rw [instTy_fn h0 (by simpa [Ty.hasFn] using hf)]
  | .range .., _, h, _ | .integral, _, h, _ | .decimal .., _, h, _ | .float .., _, h, _
  | .boolean, _, h, _ | .enum .., _, h, _ | .record .., _, h, _ | .union .., _, h, _
  | .list _, _, h, _ | .set _, _, h, _ | .map .., _, h, _ | .fn .., _, h, _ | .iter _, _, h, _
  | .handle _, _, h, _ | .opaque .., _, h, _ | .enumSub .., _, h, _ | .named .., _, h, _ => by simp only [instTy, Option.some.injEq] at h; exact h.symm

/-- A call's result type, with positions of list arguments substituted, keeps its closures. -/
theorem resultTy_cloTy {pg : Program} {sub : List (String × String)} {t : Ty} {v : Val} (h : CloTy pg t v) :
    CloTy pg (resultTy sub t) v := by
  unfold resultTy
  split
  · rename_i t' ht
    cases hf : t'.hasFn
    · exact .free hf
    · rw [instTy_fn ht hf]; exact h
  · split <;> exact .free rfl

theorem instTy_hasFn {sub : List (String × String)} : ∀ {t t' : Ty}, instTy sub t = some t' → t'.hasFn = t.hasFn
  | .position q, t', h => by
      simp only [instTy, Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h; rfl
  | .opt t0, t', h => by
      simp only [instTy, Option.map_eq_map, Option.map_eq_some_iff] at h
      obtain ⟨t0', h0, rfl⟩ := h
      simp only [Ty.hasFn]; exact instTy_hasFn h0
  | .range .., _, h | .integral, _, h | .decimal .., _, h | .float .., _, h
  | .boolean, _, h | .enum .., _, h | .record .., _, h | .union .., _, h
  | .list _, _, h | .set _, _, h | .map .., _, h | .fn .., _, h | .iter _, _, h
  | .handle _, _, h | .opaque .., _, h | .enumSub .., _, h | .named .., _, h => by simp only [instTy, Option.some.injEq] at h; rw [h]

/-- A value with the closures of a parameter's substituted type has those of its declared one. -/
theorem instTy_cloTy_back {pg : Program} {sub : List (String × String)} {t t' : Ty} {v : Val}
    (ht : instTy sub t = some t') (h : CloTy pg t' v) : CloTy pg t v := by
  cases hf : t.hasFn
  · exact .free hf
  · rw [← instTy_fn ht (by rw [instTy_hasFn ht]; exact hf)]; exact h

/-- Arguments `Check` checked against types have those types' closures. -/
theorem checkArgs_cloTy {pg : Program} {fc : FnCx} {Γ : Env} : ∀ {args : List Expr} {ts : List Ty} {vs : List Val},
    checkArgs fc Γ args ts = .ok () →
    All2 (fun a w => ∀ ap Ta, TypedAt fc Γ ap a Ta → CloTy pg Ta w) args vs →
    All2 (fun t w => CloTy pg t w) ts vs
  | [], [], _, _, .nil => .nil
  | a :: as, t :: ts, _ :: _, h, .cons ha hs => by
      simp only [checkArgs, except_bind_eq_ok] at h
      obtain ⟨_, hc, hr⟩ := h
      exact .cons (ha true t (.inr hc)) (checkArgs_cloTy hr hs)
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [checkArgs, fail, throw, throwThe, MonadExceptOf.throw] at h

theorem mapM_instTy_cloTy {pg : Program} {sub : List (String × String)} {g : Param → C Ty}
    (hg : ∀ q t, g q = .ok t → instTy sub q.ty = some t) :
    ∀ {ps : List Param} {ts : List Ty} {vs : List Val}, ps.mapM g = .ok ts →
      All2 (fun t w => CloTy pg t w) ts vs → All2 (fun (q : Param) w => CloTy pg q.ty w) ps vs
  | [], ts, vs, h, ha => by
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h; cases ha; exact .nil
  | q :: qs, ts, vs, h, ha => by
      simp only [List.mapM_cons, except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨t, ht, ts', hts, rfl⟩ := h
      cases ha with
      | cons h1 h2 => exact .cons (instTy_cloTy_back (hg q t ht) h1) (mapM_instTy_cloTy hg hts h2)

/-- A call's arguments, `Check`ed against the substituted parameter types, have the
parameters' closures. -/
theorem params_cloTy {pg : Program} {fc : FnCx} {Γ : Env} {fn : Fn} {sub : List (String × String)}
    {args : List Expr} {pts : List Ty} {vs : List Val} (hpt : paramTys fn sub = .ok pts)
    (hca : checkArgs fc Γ args pts = .ok ())
    (hcl : All2 (fun a w => ∀ ap Ta, TypedAt fc Γ ap a Ta → CloTy pg Ta w) args vs) :
    All2 (fun (q : Param) w => CloTy pg q.ty w) fn.params vs := by
  unfold paramTys at hpt
  refine mapM_instTy_cloTy (sub := sub) (fun q t h => ?_) hpt (checkArgs_cloTy hca hcl)
  split at h
  · rename_i t' ht; simp only [except_pure_eq_ok] at h; rw [ht, h]
  · simp at h

theorem forIn_ok' {α : Type} {f : α → PUnit → C (ForInStep PUnit)}
    (hy : ∀ a r, f a ⟨⟩ = .ok r → r = .yield ⟨⟩) :
    ∀ {l : List α} {u : PUnit}, forIn l ⟨⟩ f = .ok u → ∀ a ∈ l, ∃ r, f a ⟨⟩ = .ok r
  | [], _, _, a, ha => by cases ha
  | b :: l, u, h, a, ha => by
      rw [List.forIn_cons] at h
      cases hr : f b ⟨⟩ with
      | error e => rw [hr] at h; cases h
      | ok r =>
          rw [hr] at h
          rcases List.mem_cons.mp ha with rfl | ha
          · exact ⟨r, hr⟩
          · rw [hy b r hr] at h
            exact forIn_ok' hy h a ha

/-- Building a frame through a function value: each parameter bound under `fnValueParam`. -/
def fnValueStep (pa : Param × AVal) (fr : AState) : Except String (ForInStep AState) := do
  let v ← bindTo fnValueParam pa.1.ty pa.2
  pure (ForInStep.yield ((pa.1.name ++ "'old", pa.1.ty, v) :: (pa.1.name, pa.1.ty, v) :: fr))

theorem fnValueStep_step : FrameStep fnValueStep := by
  intro pa fr r h
  simp only [fnValueStep, except_bind_eq_ok, except_pure_eq_ok] at h
  obtain ⟨v', hb, rfl⟩ := h
  exact ⟨_, v', hb, rfl⟩

theorem fnValueStep_ok : ∀ (l : List (Param × AVal)) (st0 : AState),
    (∀ pa ∈ l, ∃ v', bindTo fnValueParam pa.1.ty pa.2 = .ok v') → ∃ fr, forIn l st0 fnValueStep = .ok fr
  | [], st0, _ => ⟨st0, rfl⟩
  | pa :: l, st0, h => by
      obtain ⟨v', hb⟩ := h pa (List.mem_cons_self ..)
      rw [List.forIn_cons]
      have : fnValueStep pa st0 = .ok (.yield ((pa.1.name ++ "'old", pa.1.ty, v') :: (pa.1.name, pa.1.ty, v') :: st0)) := by
        simp [fnValueStep, hb, bind, Except.bind, pure, Except.pure]
      rw [this]
      exact fnValueStep_ok l _ fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem instTy_none_noFn {sub : List (String × String)} : ∀ {t : Ty}, instTy sub t = none → t.hasFn = false
  | .position _, _ => rfl
  | .opt t0, h => by
      simp only [instTy, Option.map_eq_map, Option.map_eq_none_iff] at h
      simp only [Ty.hasFn]; exact instTy_none_noFn h
  | .range .., h | .integral, h | .decimal .., h | .float .., h
  | .boolean, h | .enum .., h | .record .., h | .union .., h
  | .list _, h | .set _, h | .map .., h | .fn .., h | .iter _, h
  | .handle _, h | .opaque .., h | .enumSub .., h | .named .., h => by simp [instTy] at h

/-- The converse of `resultTy_cloTy`. -/
theorem resultTy_cloTy_back {pg : Program} {sub : List (String × String)} {t : Ty} {v : Val}
    (h : CloTy pg (resultTy sub t) v) : CloTy pg t v := by
  unfold resultTy at h
  split at h
  · rename_i t' ht; exact instTy_cloTy_back ht h
  · rename_i ht; exact .free (instTy_none_noFn ht)

end Core
