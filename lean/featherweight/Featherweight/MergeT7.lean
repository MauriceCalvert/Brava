/-
Featherweight Brava — the map merge step raises no logic panic (towards T7): `mapMerge a b f`
(`a = merge(a, b, resolve = f)`, R-17-MAP-4, R-15-WITH-3, #713).

The analysis havocs both map owners and drops the facts (`astmt`), and proves the resolver's
`require` for every argument of its parameter types (`stInit`), since it does not track the entries
the resolver is called on. The run merges `b`'s entries into `a` one at a time (`mergeAll`): each
step rebinds `b` to its remaining entries and `a` to entries drawn from its own, `b`'s or the
resolver's result (`SInv.mapRest`, `SInv.mapNew`), all of the map's types; the replaced value and
`b`'s value are released (`releaseAll_postG`); the resolver is a call of a checked function
(`CallOK`) whose result is of the value type. After the loop `b` is moved out (`SInv.kill`).
-/
import Featherweight.MapT7

namespace Core

open Core.Proof

variable {pg : Program}

theorem setVal_eq7 {x : String} {o : Option Val} {s0 : St} {E : Signal → St → Prop} :
    Hoare (· = s0) (setVal x o) (fun _ s => s = { s0 with env := updateEnv x (fun b => { b with val := o }) s0.env })
      E := by
  unfold setVal
  exact Hoare.post Hoare.modify' fun _ _ ⟨s1, h1, he⟩ => by subst h1; subst he; rfl

/-- Havocking a name that is already havocked changes nothing. -/
theorem AState.havoc_sub (st : AState) {A : List String} {m : String} (hm : m ∈ A) :
    (st.havoc A).havoc [m] = st.havoc A := by
  unfold AState.havoc
  rw [List.map_map]
  congr 1
  funext ⟨y, t, v⟩
  by_cases hy : y = m
  · subst hy; simp [hm]
  · by_cases hA : y ∈ A <;> simp [hy, hA]

theorem All2.vrel_refl (A : List String) : ∀ l : List (String × Binding), All2 (VRel A) l l
  | [] => .nil
  | _ :: l => .cons ⟨rfl, rfl, .inl rfl⟩ (All2.vrel_refl A l)

/-- **Havocking plain bindings keeps the invariant.** -/
theorem SInv.havocSelf {st : AState} {Γ : Env} {env : List (String × Binding)} {A : List String}
    (hs : SInv pg st Γ env) (hplain : ∀ x ∈ A, ∀ vi, Γ.lookup x = some vi → vi.typedB = true) :
    SInv pg (st.havoc A) Γ env :=
  hs.havocAt (All2.vrel_refl A env) (weaker_refl Γ) hs.r.fits hs.r.nd hs.r.hasTy hs.r.valty hplain hs.r.clo

/-- The entries of a map owner are of the map's types, and fit. -/
theorem SInv.entries {st : AState} {Γ : Env} {env : List (String × Binding)} {x : String} {vi : VarInfo}
    {bx : Binding} {kt vt : Ty} {es : List (Val × Val)} (hs : SInv pg st Γ env) (hl : Γ.lookup x = some vi)
    (hr : vi.role = .withOwner) (hty : vi.ty = .map kt vt) (hb : env.lookup x = some bx)
    (hv : bx.val = some (.map es)) :
    Fits (.map es) ∧ ∀ kv ∈ es, HasTy kt kv.1 ∧ HasTy vt kv.2 ∧ CloTy pg kt kv.1 ∧ CloTy pg vt kv.2 ∧
      Fits kv.1 ∧ Fits kv.2 := by
  have hbt : bx.ty = some vi.ty := hs.r.plain x vi bx hl (VarInfo.typedB_of_role (by rw [hr]; rfl)) hb
  have hfit : Fits (.map es) := hs.r.fits _ (List.lookup_mem' hb) _ hv
  have h0 := hs.r.hasTy x bx vi.ty _ hb hbt hv (hs.r.posok x vi hl)
  have hc := hs.r.clo x vi bx _ hl hb hv
  rw [hty] at h0 hc
  obtain ⟨_, hk, hvf⟩ := hfit.map_inv
  refine ⟨hfit, fun kv hkv => ?_⟩
  cases h0 with
  | map h1 h2 =>
      rcases CloTy.map_inv hc with ⟨c1, c2⟩ | ⟨es', he, c1, c2⟩
      · exact ⟨h1 kv hkv, h2 kv hkv, .free c1, .free c2, hk kv hkv, hvf kv hkv⟩
      · injection he with he; subst he
        exact ⟨h1 kv hkv, h2 kv hkv, c1 kv hkv, c2 kv hkv, hk kv hkv, hvf kv hkv⟩

/-- The resolver of a merge, for T7: on arguments of the map's types it keeps the frame, returns a
value of the value type, or ends with no logic panic. -/
def ResolveOK7 (pg : Program) (kt vt : Ty) (resolve : Val → Val → Val → M Val) : Prop :=
  ∀ k va vb s0, HasTy kt k → HasTy vt va → HasTy vt vb → CloTy pg kt k → CloTy pg vt va →
    CloTy pg vt vb → Fits k → Fits va → Fits vb →
    Hoare (· = s0) (resolve k va vb) (fun r s => s.env = s0.env ∧ HasTy vt r ∧ CloTy pg vt r ∧ Fits r)
      (fun e s => s.env = s0.env ∧ NoLogic e)

/-- The merge loop's invariant: the invariant with both map owners havocked, the frame's names
kept, and `b` holding the entries still to merge. -/
def MI (pg : Program) (H : AState) (Γ : Env) (N : List String) (b : String) (es : List (Val × Val))
    (s : St) : Prop :=
  SInv pg H Γ s.env ∧ s.env.map Prod.fst = N ∧ ∃ bb, s.env.lookup b = some bb ∧ bb.val = some (.map es)

/-- How the merge ends abruptly: no logic panic, the frame invariant, the frame's names kept. -/
def ME (pg : Program) (Γ : Env) (N : List String) (e : Signal) (s : St) : Prop :=
  NoLogic e ∧ RInv pg Γ s.env ∧ s.env.map Prod.fst = N

section merge

variable {Γ : Env} {N : List String} {st : AState} {a b : String} {kt vt : Ty}
  {resolve : Val → Val → Val → M Val} {step : RelUnit → M (Option Panic)} {via vib : VarInfo}

/-- **One merge step keeps the invariant.** -/
theorem mergeOne_t7 (hla : Γ.lookup a = some via) (hra : via.role = .withOwner) (hta : via.ty = .map kt vt)
    (hlb : Γ.lookup b = some vib) (hrb : vib.role = .withOwner) (htb : vib.ty = .map kt vt)
    (hab : a ≠ b) (hrel : relTyOk pg (.map kt vt) = true)
    (hR : ResolveOK7 pg kt vt resolve) (hS : StepT7 (UnitOK7 pg) step) (hQ : StepQ step)
    (k vb : Val) (es : List (Val × Val)) :
    Hoare (MI pg (st.havoc [a, b]) Γ N b ((k, vb) :: es)) (mergeOne a b resolve step (Val.relUnits pg) k vb es)
      (fun _ => MI pg (st.havoc [a, b]) Γ N b es) (ME pg Γ N) := by
  refine Hoare.intro fun s0 ⟨hs, hN, bb, hbb, hvb⟩ => ?_
  obtain ⟨hfb, hEb⟩ := hs.entries hlb hrb htb hbb hvb
  obtain ⟨hkT, hvT, hkC, hvC, hkF, hvF⟩ := hEb (k, vb) (.head _)
  have hfrest : Fits (.map es) := by
    obtain ⟨hl0, hk0, hv0⟩ := hfb.map_inv
    exact .map _ (by simp at hl0; omega) (fun e he => hk0 e (.tail _ he)) (fun e he => hv0 e (.tail _ he))
  have hba : b ≠ a := fun e => hab e.symm
  have hHa : (st.havoc [a, b]).havoc [a] = st.havoc [a, b] := AState.havoc_sub _ (by simp)
  have hHb : (st.havoc [a, b]).havoc [b] = st.havoc [a, b] := AState.havoc_sub _ (by simp)
  have hE0 : ∀ e, NoLogic e → ME pg Γ N e s0 := fun e he => ⟨he, hs.r, hN⟩
  have hok : (Ty.map kt vt).positionOk = true := hta ▸ hs.r.posok a via hla
  have hbbt : bb.ty = some (.map kt vt) := by
    rw [hs.r.plain b vib bb hlb (VarInfo.typedB_of_role (by rw [hrb]; rfl)) hbb, htb]
  -- `b` rebound to its remaining entries
  have hS1 : SInv pg (st.havoc [a, b]) Γ (updateEnv b (fun c => { c with val := some (.map es) }) s0.env) := by
    have := hs.mapRest hlb hrb htb hbb hvb (fun kv h => .tail _ h) hfrest
    rwa [hHb] at this
  have hlb1 : (updateEnv b (fun c => { c with val := some (.map es) }) s0.env).lookup b =
      some { bb with val := some (.map es) } := by
    rw [lookup_updateEnv]; simp [hbb]
  unfold mergeOne
  refine Hoare.bind' (Hoare.conseq (lookup_post s0) (fun _ h => h) (fun _ _ h => h)
    (fun e s ⟨h1, m, h2⟩ => by subst h1; subst h2; exact hE0 _ trivial)) fun ba => ?_
  refine Hoare.intro fun s1 ⟨e1, hba0⟩ => ?_
  subst s1
  split
  rotate_left
  · exact Hoare.stuck' fun s h => by subst h; exact hE0 _ trivial
  rename_i esa hva
  obtain ⟨hfa, hEa⟩ := hs.entries hla hra hta hba0 hva
  have hbat : ba.ty = some (.map kt vt) := by
    rw [hs.r.plain a via ba hla (VarInfo.typedB_of_role (by rw [hra]; rfl)) hba0, hta]
  have hba1 : (updateEnv b (fun c => { c with val := some (.map es) }) s0.env).lookup a = some ba := by
    rw [lookup_updateEnv, if_neg hab]; exact hba0
  have hN1 : ∀ g : Binding → Binding,
      (updateEnv a g (updateEnv b (fun c => { c with val := some (.map es) }) s0.env)).map Prod.fst = N := by
    intro g; rw [updateEnv_fst, updateEnv_fst, hN]
  have hlb2 : ∀ g : Binding → Binding,
      (updateEnv a g (updateEnv b (fun c => { c with val := some (.map es) }) s0.env)).lookup b =
        some { bb with val := some (.map es) } := by
    intro g; rw [lookup_updateEnv, if_neg hba, hlb1]
  cases hre : removeEntry k esa with
  | none =>
      dsimp only
      cases hins : insertEntry k vb esa with
      | none =>
          simp only [evalPrim, hins]
          exact Hoare.bind' (R := fun _ _ => False) (Hoare.stuck' fun s h => by subst h; exact hE0 _ trivial)
            fun _ _ h => h.elim
      | some es' =>
          simp only [evalPrim, hins, grown]
          split
          rotate_left
          · exact Hoare.bind' (R := fun _ _ => False)
              (Hoare.raise' fun s h => by subst h; exact hE0 _ (by simp [NoLogic, Panic.cls, Catalogue.cls]))
              fun _ _ h => h.elim
          rename_i hlen
          simp only [pure_bind]
          refine Hoare.bind' setVal_eq7 fun _ => ?_
          refine Hoare.post setVal_eq7 fun _ s h => ?_
          subst h
          have hfs : ∀ e ∈ es', e ∈ esa ∨ (HasTy kt e.1 ∧ HasTy vt e.2 ∧ CloTy pg kt e.1 ∧ CloTy pg vt e.2) :=
            fun e he => by
              rcases insertEntry_mem hins e he with rfl | h
              · exact .inr ⟨hkT, hvT, hkC, hvC⟩
              · exact .inl h
          have hfit' : Fits (.map es') := by
            obtain ⟨hl0, hk0, hv0⟩ := hfa.map_inv
            refine .map _ (by omega) (fun e he => ?_) (fun e he => ?_)
            · rcases insertEntry_mem hins e he with rfl | h
              · exact hkF
              · exact hk0 e h
            · rcases insertEntry_mem hins e he with rfl | h
              · exact hvF
              · exact hv0 e h
          have hS2 := hS1.mapNew hla hra hta hba1 hva hfs hfit'
          rw [hHa] at hS2
          exact ⟨hS2, hN1 _, _, hlb2 _, rfl⟩
  | some pr =>
      obtain ⟨va, rest⟩ := pr
      dsimp only
      obtain ⟨⟨kv0, hkv0, hw0⟩, _, _⟩ := removeEntry_spec hre
      obtain ⟨_, haT, _, haC, _, haF⟩ := hEa kv0 hkv0
      rw [hw0] at haT haC haF
      have hUa0 := relUnits_binding (pre := []) hs.r hba0 hbat hva hok hrel
      have hUb0 := relUnits_binding (pre := []) hs.r hbb hbbt hvb hok hrel
      have hU : ∀ u ∈ Val.relUnits pg va ++ Val.relUnits pg vb, UnitOK7 pg u := fun u hu => by
        rcases List.mem_append.mp hu with hu | hu
        · exact hUa0 u (by rw [Val.relUnits]; exact relUnitsPairs_mem hkv0 u (hw0 ▸ hu))
        · exact hUb0 u (by rw [Val.relUnits]; exact relUnitsPairs_mem (List.mem_cons_self ..) u hu)
      refine Hoare.bind' (Hoare.conseq (hR k va vb s0 hkT haT hvT hkC haC hvC hkF haF hvF) (fun _ h => h)
        (fun _ _ h => h) (fun e s ⟨he, hn⟩ => ⟨hn, by rw [he]; exact hs.r, by rw [he]; exact hN⟩)) fun r => ?_
      refine Hoare.intro fun s1 ⟨e1, hrT, hrC, hrF⟩ => ?_
      have hfs : ∀ e ∈ replaceEntry k r esa,
          e ∈ esa ∨ (HasTy kt e.1 ∧ HasTy vt e.2 ∧ CloTy pg kt e.1 ∧ CloTy pg vt e.2) := fun e he => by
        rcases (replaceEntry_spec (k := k) (v := r) (es := esa)).2 e he with h | rfl
        · exact .inl h
        · exact .inr ⟨hkT, hrT, hkC, hrC⟩
      have hS3 := hS1.mapNew hla hra hta hba1 hva hfs (replaceEntry_fits hfa hkF hrF)
      rw [hHa, ← e1] at hS3
      have hN3 := hN1 (fun c => { c with val := some (.map (replaceEntry k r esa)) })
      rw [← e1] at hN3
      have hlb3 := hlb2 (fun c => { c with val := some (.map (replaceEntry k r esa)) })
      rw [← e1] at hlb3
      refine Hoare.bind' setVal_eq7 fun _ => Hoare.bind' setVal_eq7 fun _ => ?_
      refine Hoare.bind' (Hoare.conseq (releaseAll_postG hS hQ (updateEnv a (fun c => { c with val := some (.map (replaceEntry k r esa)) })
          (updateEnv b (fun c => { c with val := some (.map es) }) s1.env)) _ hU) (fun s h => by subst h; rfl)
        (fun _ _ h => h) (fun e s ⟨he, hq⟩ => ⟨by rcases hq with rfl | ⟨_, rfl⟩ | rfl <;> trivial,
          by rw [he]; exact hS3.r, by rw [he]; exact hN3⟩)) fun q => ?_
      cases q with
      | none => exact Hoare.pure' fun s ⟨he, _⟩ => ⟨he ▸ hS3, by rw [he]; exact hN3, _, by rw [he]; exact hlb3, rfl⟩
      | some p => exact Hoare.throw' fun s ⟨he, hc⟩ => ⟨hc p rfl, by rw [he]; exact hS3.r, by rw [he]; exact hN3⟩

/-- **The merge loop keeps the invariant.** -/
theorem mergeAll_t7 (hla : Γ.lookup a = some via) (hra : via.role = .withOwner) (hta : via.ty = .map kt vt)
    (hlb : Γ.lookup b = some vib) (hrb : vib.role = .withOwner) (htb : vib.ty = .map kt vt)
    (hab : a ≠ b) (hrel : relTyOk pg (.map kt vt) = true)
    (hR : ResolveOK7 pg kt vt resolve) (hS : StepT7 (UnitOK7 pg) step) (hQ : StepQ step) :
    ∀ es, Hoare (MI pg (st.havoc [a, b]) Γ N b es) (mergeAll a b resolve step (Val.relUnits pg) es)
      (fun _ s => ∃ es', MI pg (st.havoc [a, b]) Γ N b es' s) (ME pg Γ N)
  | [] => by rw [mergeAll]; exact Hoare.pure' fun _ h => ⟨_, h⟩
  | (k, vb) :: es => by
      rw [mergeAll]
      exact Hoare.bind' (mergeOne_t7 hla hra hta hlb hrb htb hab hrel hR hS hQ k vb es)
        fun _ => mergeAll_t7 hla hra hta hlb hrb htb hab hrel hR hS hQ es

end merge

/-- **The resolver call, for T7**: `f(key, value_in_a, value_in_b)` is a call of a checked function
(`CallOK`) whose `require` holds for every argument of its parameter types (the analysis proved it
from `stInit`), and whose result is of the value type. -/
theorem resolveOK7_call {cx : Ctx} {n : Nat} (ihC : CallOK cx n) {fn : Fn} {f : String} {kt vt : Ty}
    {frame : AState} (hf : cx.prog.fns.find? (·.name == f) = some fn) (hro : resolverOk fn kt vt = true)
    (hfr : calleeFrame fn (fn.params.map fun q => topOf q.ty) = .ok frame)
    (hreq : ∀ c ∈ fn.require, proven (stInit fn) c = true) :
    ResolveOK7 cx.prog kt vt (fun k va vb => do
      let (r, _) ← callFn cx n fn [k, va, vb]
      match r with
      | some v => pure v
      | none => stuck s!"{f} returns no value") := by
  obtain ⟨hfrel, hpty, _, hres⟩ := resolverOk_spec hro
  have hname : fn.name = f := by simpa using List.find?_some hf
  have hfind' : cx.prog.fns.find? (·.name == fn.name) = some fn := by rw [hname]; exact hf
  intro k va vb s0 hkT haT hbT hkC haC hbC hkF haF hbF
  rcases hps : fn.params with _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, _⟩⟩⟩⟩ <;> rw [hps] at hpty <;>
    simp only [List.map_nil, List.map_cons, List.cons.injEq, reduceCtorEq, and_false, false_and,
      List.nil_eq, List.cons_ne_nil] at hpty
  obtain ⟨h1, h2, h3⟩ := hpty
  rw [hps] at hfr
  have hK := ihC fn [k, va, vb] [topOf q1.ty, topOf q2.ty, topOf q3.ty] frame s0 hfind' hfrel
    (.cons ⟨topOf_conc_any (by rw [h1]; exact hkT) hkF, hkF⟩
      (.cons ⟨topOf_conc_any (by rw [h2]; exact haT) haF, haF⟩
        (.cons ⟨topOf_conc_any (by rw [h3.1]; exact hbT) hbF, hbF⟩ .nil)))
    (by rw [hps]; exact .cons (by rw [h1]; exact hkC) (.cons (by rw [h2]; exact haC) (.cons (by rw [h3.1]; exact hbC) .nil)))
    (frameOf_calleeFrame hfr) (.inl hreq)
  refine Hoare.bind' (R := fun pr s => s.env = s0.env ∧ ∀ v, pr.1 = some v → HasTy vt v ∧ CloTy cx.prog vt v ∧ Fits v)
    (fun s hs => ?_) fun pr => ?_
  · subst hs
    revert hK
    generalize (ExceptT.run (callFn cx n fn [k, va, vb])).run s = q
    obtain ⟨r, s'⟩ := q
    cases r with
    | ok pr =>
        obtain ⟨res, finals⟩ := pr
        intro hK
        obtain ⟨he, hr, _⟩ := hK
        exact ⟨he, fun v hv => by
          obtain ⟨_, hfv, hht⟩ := hr v hv
          obtain ⟨hT, hC⟩ := hht vt hres
          exact ⟨hT, hC, hfv⟩⟩
    | error e =>
        intro hK
        exact ⟨hK.1, hK.2⟩
  · obtain ⟨res, finals⟩ := pr
    cases res with
    | none => exact Hoare.stuck' fun s ⟨he, _⟩ => ⟨he, trivial⟩
    | some v =>
        exact Hoare.pure' fun s ⟨he, hv⟩ => by
          obtain ⟨a1, a2, a3⟩ := hv v rfl
          exact ⟨he, a1, a2, a3⟩

/-- **T7 for `mapMerge a b f`** (`a = merge(a, b, resolve = f)`, R-17-MAP-4, R-15-WITH-3): the
resolver's `require` is proven by the analysis for every argument of its parameter types; the merge
(`mergeAll_t7`) keeps the invariant with both map owners havocked, and raises no logic panic; after
it `b` is moved out, dead in `Check`'s environment. -/
theorem stmt_mapMerge {cx : Ctx} {n : Nat} {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St}
    {a b f : String} {fl : Flow} {r : Option Env} (ihC : CallOK cx n) (ihR : RelOK cx n)
    (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hs : SInv cx.prog st.b Γ s.env) (hnd : NDE Γ)
    (ha : astmt fcP st (.mapMerge a b f) = .ok fl) (hc : checkStmt fcC Γ (.mapMerge a b f) = .ok r) :
    SPost cx.prog fcP st Γ s.env [.mapMerge a b f] fl r
      ((ExceptT.run (execStmt cx (n + 1) (.mapMerge a b f))).run s) := by
  obtain ⟨vi, kt, vt, vb, fn, hla, _, hty, _, hra, hrel, _, _, hlb, _, hba, _, hrb, hvbt, hf, hro, rfl⟩ :=
    checkMapMerge_ok (checkStmt_mapMerge_ok hc)
  rw [hC] at hrel hf
  rw [hty] at hrel
  obtain ⟨hext, hnd'⟩ := check_ext (KSub.self _) hnd hc
  simp only [astmt, except_bind_eq_ok] at ha
  obtain ⟨callee, hfp, frame, hfr, ha⟩ := ha
  split at ha
  rotate_left
  · simp [unproven, throw, throwThe, MonadExceptOf.throw] at ha
  rename_i hall
  simp only [except_pure_eq_ok] at ha
  subst ha
  have hcal : callee = fn := by
    unfold findFnP at hfp; rw [hP, hf] at hfp; simp only [pure, Except.pure, Except.ok.injEq] at hfp
    exact hfp.symm
  subst hcal
  have hreq' : ∀ c ∈ callee.require, proven (stInit callee) c = true := List.all_eq_true.mp hall
  have hff : findFn cx f = pure callee := by unfold findFn; rw [hf]
  have hany : callee.params.any (·.isMutable) = false :=
    List.any_eq_false.mpr fun q hq => by simp [(resolverOk_spec hro).2.2.1 q hq |>.1]
  have hab : a ≠ b := fun e => hba e.symm
  suffices H : Hoare (· = s) (execStmt cx (n + 1) (.mapMerge a b f))
      (fun _ s' => SInv cx.prog (st.b.havoc [a, b]) (Γ.modify b fun vi => { vi with dead := true }) s'.env ∧
        s'.env.map Prod.fst = s.env.map Prod.fst)
      (ME cx.prog Γ (s.env.map Prod.fst)) by
    have h := H s rfl
    revert h
    generalize (ExceptT.run (execStmt cx (n + 1) (.mapMerge a b f))).run s = p
    obtain ⟨r0, s'⟩ := p
    cases r0 with
    | ok u =>
        intro h
        obtain ⟨hS, hN⟩ := h
        exact ⟨_, _, rfl, rfl, RelDom.fholds_nil, hS, hnd', hext, aligned_havoc [a, b] hN⟩
    | error e =>
        intro h
        obtain ⟨hn, hr, hN⟩ := h
        have hal := aligned_havoc (st := st.b) (env := s.env) [a, b] hN
        exact spost_quiet' hn hr hnd (Ext.refl _ Γ) hal.2.2.2.1 hal.2.2.2.2
  have hS0 : SInv cx.prog (st.b.havoc [a, b]) Γ s.env := hs.havocSelf fun x hx vi' hl' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [hla] at hl'; cases hl'; exact VarInfo.typedB_of_role (by rw [hra]; rfl)
    · rw [hlb] at hl'; cases hl'; exact VarInfo.typedB_of_role (by rw [hrb]; rfl)
  have hE0 : ∀ e, NoLogic e → ME cx.prog Γ (s.env.map Prod.fst) e s := fun e he => ⟨he, hs.r, rfl⟩
  rw [execStmt]
  refine Hoare.bind' (Hoare.conseq (lookup_post s) (fun _ h => h) (fun _ _ h => h)
    (fun e s' ⟨h1, m, h2⟩ => by subst h1; subst h2; exact hE0 _ trivial)) fun ba => ?_
  refine Hoare.intro fun s1 ⟨e1, _⟩ => ?_
  subst s1
  split
  rotate_left
  · exact Hoare.stuck' fun s' h => by subst h; exact hE0 _ trivial
  refine Hoare.bind' (Hoare.conseq (lookup_post s) (fun _ h => h) (fun _ _ h => h)
    (fun e s' ⟨h1, m, h2⟩ => by subst h1; subst h2; exact hE0 _ trivial)) fun bb => ?_
  refine Hoare.intro fun s2 ⟨e2, hbb0⟩ => ?_
  subst s2
  split
  rotate_left
  · exact Hoare.stuck' fun s' h => by subst h; exact hE0 _ trivial
  rename_i esb hvb
  simp only [hff, pure_bind, hany, Bool.false_eq_true, ↓reduceIte]
  refine Hoare.bind' (Hoare.pre (mergeAll_t7 hla hra hty hlb hrb (hvbt.trans hty) hab hrel
    (resolveOK7_call ihC hf hro hfr hreq') ihR (relStep_quiet cx n) esb) fun s' h => by
      subst h; exact ⟨hS0, rfl, bb, hbb0, hvb⟩) fun _ => ?_
  refine Hoare.intro fun s3 ⟨_, hS3, hN3, bb3, hbb3, _⟩ => ?_
  refine Hoare.post setVal_eq7 fun _ s' h => ?_
  subst h
  exact ⟨hS3.kill hlb hrb hbb3, by rw [updateEnv_fst]; exact hN3⟩

end Core
