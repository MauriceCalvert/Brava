/-
Featherweight Brava — theorem T7: a proven program raises no logic panic.

For `provenProgram p` (Check accepts it and the proof layer proves it), a
trusted oracle (R-16-TRUST-1), and a `main` with no parameters and no
`require`, no run of `p` ends in a logic panic.
-/
import Featherweight.T7Rel

namespace Core

open Core.Proof

/-! ## The fuel bundle -/

structure T7At (cx : Ctx) (n : Nat) : Prop where
  ex : ExprsOK cx n
  ca : CallArgsOK cx n
  call : CallOK cx n
  stmt : StmtOK cx n
  block : BlockOK cx n
  blockL : BlockLOK cx n
  loop : LoopOK cx n
  none : LoopNoneOK cx n
  wth : WithOK cx n
  /-- Release steps: a handle's, or a call of a `release` function (`callRelease`). -/
  rel : RelOK cx n

theorem t7At_zero {cx : Ctx} (hO : OracleTrusted cx) : T7At cx 0 :=
  ⟨exprsOK_zero cx, callArgsOK_zero cx, callOK_zero cx, stmtOK_zero cx, blockOK_zero cx, blockLOK_zero cx, loopOK_zero cx,
    loopNoneOK_zero cx, withOK_zero cx, relOK_zero hO⟩

theorem t7At_succ {cx : Ctx} {n : Nat} (G : GlobalOK cx) (hfns : FnsOK cx) (hrf : RelFnsOK cx) (ih : T7At cx n) :
    T7At cx (n + 1) :=
  ⟨exprsOK_succ G ih.ex ih.call, callArgsOK_succ ih.ex.1 ih.ca, callOK_succ G.oracle.fits hfns ih.ex.1 ih.block,
    stmtOK_succ G ih.ex.1 ih.block ih.loop ih.none ih.wth ih.ca ih.call ih.rel,
    blockOK_succ G.oracle.fits ih.stmt ih.block ih.blockL, blockLOK_succ G.oracle.fits ih.stmt ih.block ih.blockL,
    loopOK_succ G.oracle.fits ih.ex.1 ih.block ih.loop, loopNoneOK_succ G.oracle.fits ih.ex.1,
    withOK_succ G ih.ex.2.1 ih.call (exprsOK_succ G ih.ex ih.call).1, relOK_succ G.oracle hrf ih.block⟩

theorem t7At {cx : Ctx} (G : GlobalOK cx) (hfns : FnsOK cx) (hrf : RelFnsOK cx) : ∀ n, T7At cx n
  | 0 => t7At_zero G.oracle
  | n + 1 => t7At_succ G hfns hrf (t7At G hfns hrf n)


/-! ## What `checkProgram` and `proveProgram` give -/

theorem checkProgram_specAll {p : Program} (h : checkProgram p = .ok ()) :
    (∀ gw ∈ p.gateways, checkGateway gw = .ok ()) ∧ (∀ fn ∈ p.fns, checkFnAny p fn = .ok ()) := by
  unfold checkProgram at h
  dsimp only at h
  have F : ∀ {α β : Type} (m : String) (k : α → C β) (b : β), (fail m >>= k : C β) ≠ .ok b := by
    intro α β m k b h; simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  split at h
  · exact (F _ _ _ h).elim
  split at h
  · exact (F _ _ _ h).elim
  rw [except_bind_eq_ok] at h
  obtain ⟨u, hgw, h⟩ := h
  rw [except_bind_eq_ok] at h
  obtain ⟨main, _, h⟩ := h
  have hfns : ∃ u, (forIn p.fns PUnit.unit fun fn (_ : PUnit) =>
      match checkFnAny p fn with
      | Except.ok PUnit.unit => pure (ForInStep.yield PUnit.unit)
      | Except.error m => do
        fail (toString fn.name ++ toString ": " ++ toString m)
        pure (ForInStep.yield PUnit.unit) : C PUnit) = .ok u := by
    split at h
    · rw [except_bind_eq_ok] at h
      obtain ⟨_, _, h⟩ := h
      rw [except_bind_eq_ok] at h
      obtain ⟨u, h, _⟩ := h
      exact ⟨u, h⟩
    · rw [except_bind_eq_ok] at h
      obtain ⟨u, h, _⟩ := h
      exact ⟨u, h⟩
  obtain ⟨u2, hfns⟩ := hfns
  refine ⟨fun gw hg => ?_, fun fn hf => ?_⟩
  · obtain ⟨r, hr⟩ := forIn_ok (fun a r h => by
        simp only [except_bind_eq_ok, except_pure_eq_ok] at h; obtain ⟨_, _, h⟩ := h; exact h.symm) hgw gw hg
    simp only [except_bind_eq_ok] at hr
    obtain ⟨v, hv, _⟩ := hr
    exact hv
  · obtain ⟨r, hr⟩ := forIn_ok (fun a r h => by
        split at h
        · simp only [except_pure_eq_ok] at h; exact h.symm
        · exact (F _ _ _ h).elim) hfns fn hf
    split at hr
    · assumption
    · exact (F _ _ _ hr).elim

/-- `Check` accepts no external function (proof mode, finding #910). -/
theorem checkFnAny_external {p : Program} {fn : Fn} (h : checkFnAny p fn = .ok ()) : fn.external = false := by
  unfold checkFnAny at h
  cases hc : fn.external
  · rfl
  · simp only [hc, Bool.not_true] at h
    split at h <;> simp_all [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

theorem checkFnAny_spec {p : Program} {fn : Fn} (h : checkFnAny p fn = .ok ()) :
    (∀ t, fn.result = some t → relTyOk p t = true) ∧ (fn.releases = none → checkFn p fn = .ok ()) ∧
      (fn.releases.isSome = true → checkReleaseFn p fn = .ok ()) := by
  unfold checkFnAny at h
  have hext : (!fn.external) = true := by
    cases hc : (!fn.external)
    · split at h <;> simp [hc, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · rfl
  simp only [hext, ↓reduceIte] at h
  have hres : fn.result.all (relTyOk p) = true := by
    cases hc : fn.result.all (relTyOk p)
    · split at h <;> simp_all [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · rfl
  simp only [hres, ↓reduceIte] at h
  have hlt : fn.params.all (fun q => !(q.isMutable && q.ty.hasHandle) || relTyOk p q.ty) = true := by
    cases hc : fn.params.all (fun q => !(q.isMutable && q.ty.hasHandle) || relTyOk p q.ty)
    · simp only [hc] at h
      split at h <;> simp_all [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · rfl
  simp only [hlt, ↓reduceIte] at h
  refine ⟨fun t ht => by simpa [ht] using hres, fun hr => by simpa [hr] using h, fun hr => by simpa [hr] using h⟩

/-- A lent parameter's records release themselves (#811). -/
theorem checkFnAny_lent {p : Program} {fn : Fn} (h : checkFnAny p fn = .ok ()) :
    ∀ q ∈ fn.params, q.isMutable = true → q.ty.hasHandle = true → relTyOk p q.ty = true := by
  intro q hq hm hh
  unfold checkFnAny at h
  have hext : (!fn.external) = true := by
    cases hc : (!fn.external)
    · split at h <;> simp [hc, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · rfl
  simp only [hext, ↓reduceIte] at h
  have hres : fn.result.all (relTyOk p) = true := by
    cases hc : fn.result.all (relTyOk p)
    · split at h <;> simp_all [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · rfl
  simp only [hres, ↓reduceIte] at h
  cases hc : fn.params.all (fun q => !(q.isMutable && q.ty.hasHandle) || relTyOk p q.ty)
  · simp only [hc] at h
    split at h <;> simp_all [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · have := List.all_eq_true.mp hc q hq
    simpa [hm, hh] using this

/-- For a program that declares no `release` function, every function passed `checkFn`. -/
theorem checkProgram_spec {p : Program} (h : checkProgram p = .ok ()) (hn : NoRelease p) :
    (∀ gw ∈ p.gateways, checkGateway gw = .ok ()) ∧ (∀ fn ∈ p.fns, checkFn p fn = .ok ()) :=
  ⟨(checkProgram_specAll h).1, fun fn hf => (checkFnAny_spec ((checkProgram_specAll h).2 fn hf)).2.1 (hn fn hf)⟩

theorem proveProgram_spec {p : Program} (h : proveProgram p = .ok ()) :
    ∀ fn ∈ p.fns, fn.external = false → proveFn p fn = .ok () := by
  unfold proveProgram at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨u, h, _⟩ := h
  intro fn hf0 hx
  have hf : fn ∈ p.fns.filter (!·.external) := List.mem_filter.mpr ⟨hf0, by simp [hx]⟩
  obtain ⟨r, hr⟩ := forIn_ok (fun a r h => by
      split at h
      · simp only [except_pure_eq_ok] at h; exact h.symm
      · simp [throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h) h fn hf
  split at hr
  · assumption
  · simp [throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hr


theorem names_sublist : ∀ (ps : List Param), (ps.map (·.name)).Sublist (pnames ps)
  | [] => List.Sublist.slnil
  | q :: qs => by
      simp only [List.map_cons, pnames, List.flatMap_cons, List.cons_append, List.nil_append]
      exact (List.Sublist.cons _ (names_sublist qs)).cons₂ _

theorem globalOK_of {p : Program} {oracle : Oracle} (ho : OracleTrusted { prog := p, oracle := oracle })
    (hc : checkProgram p = .ok ()) (hpr : proveProgram p = .ok ()) : GlobalOK { prog := p, oracle := oracle } where
  oracle := ho
  gwFree g gw hg := by
    have h := (checkProgram_specAll hc).1 gw (List.mem_of_find?_eq_some hg)
    cases hr : gw.result.hasPosition
    · rfl
    · simp [checkGateway, hr, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  fnNodup f fn hf := by
    have hany := checkFnAny_spec ((checkProgram_specAll hc).2 fn (List.mem_of_find?_eq_some hf))
    cases hr : fn.releases with
    | none =>
        obtain ⟨Γ, hchk⟩ := checkFn_specL (hany.2.1 hr)
        exact hchk.names.sublist (names_sublist fn.params)
    | some _ => exact (checkReleaseFn_spec (hany.2.2 (by simp [hr]))).names
  fnResult f fn t hf ht := by
    have hany := checkFnAny_spec ((checkProgram_specAll hc).2 fn (List.mem_of_find?_eq_some hf))
    cases hr : fn.releases with
    | none =>
        obtain ⟨Γ, hchk⟩ := checkFn_specL (hany.2.1 hr)
        exact (hchk.result t ht).1
    | some _ =>
        rw [(checkReleaseFn_spec (hany.2.2 (by simp [hr]))).result] at ht
        cases ht
  relNoRes fn hf hr := (checkReleaseFn_spec ((checkFnAny_spec ((checkProgram_specAll hc).2 fn hf)).2.2 hr)).result
  gwNoFn g gw hg := by
    have h := (checkProgram_specAll hc).1 gw (List.mem_of_find?_eq_some hg)
    cases hr : gw.result.hasFn
    · rfl
    · unfold checkGateway at h
      cases hp : (gw.result.hasPosition || gw.params.any (·.hasPosition))
      · simp [hp, hr, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · simp [hp, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem fnsOK_of {p : Program} {oracle : Oracle} (hc : checkProgram p = .ok ())
    (hpr : proveProgram p = .ok ()) :
    FnsOK { prog := p, oracle := oracle } := fun fn hf hr =>
  ⟨checkFn_specL ((checkFnAny_spec ((checkProgram_specAll hc).2 fn hf)).2.1 hr),
    proveFn_spec (proveProgram_spec hpr fn hf (checkFnAny_external ((checkProgram_specAll hc).2 fn hf))) hr⟩

theorem relFnsOK_of {p : Program} {oracle : Oracle} (hc : checkProgram p = .ok ())
    (hpr : proveProgram p = .ok ()) :
    RelFnsOK { prog := p, oracle := oracle } := fun fn hf hr =>
  ⟨(checkFnAny_spec ((checkProgram_specAll hc).2 fn hf)).2.2 hr, proveFn_rel (proveProgram_spec hpr fn hf (checkFnAny_external ((checkProgram_specAll hc).2 fn hf))) hr⟩


/-- `main` is not a `release` function. -/
theorem checkProgram_mainRel {p : Program} (h : checkProgram p = .ok ()) :
    ∀ fn, p.fns.find? (·.name == p.main) = some fn → fn.releases = none := by
  intro fn hf
  unfold checkProgram at h
  dsimp only at h
  have F : ∀ {α β : Type} (m : String) (k : α → C β) (b : β), (fail m >>= k : C β) ≠ .ok b := by
    intro α β m k b h; simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  split at h
  · exact (F _ _ _ h).elim
  split at h
  · exact (F _ _ _ h).elim
  rw [except_bind_eq_ok] at h
  obtain ⟨_, _, h⟩ := h
  rw [except_bind_eq_ok] at h
  obtain ⟨main, hm, h⟩ := h
  have hmf : main = fn := by
    unfold findFnC at hm
    rw [hf] at hm
    simpa [pure, Except.pure] using hm.symm
  subst hmf
  have tail : ∀ {γ : Type} (x : C γ), (x >>= fun _ => (if main.releases.isSome = true then
      fail "main is a `release` function" else pure ())) = .ok () → main.releases = none := by
    intro γ x hx
    rw [except_bind_eq_ok] at hx
    obtain ⟨_, _, hx⟩ := hx
    split at hx
    · simp [fail, throw, throwThe, MonadExceptOf.throw] at hx
    · rename_i hr; simpa using hr
  split at h
  · rw [except_bind_eq_ok] at h
    obtain ⟨_, _, h⟩ := h
    exact tail _ h
  · exact tail _ h

/-! ## T7 -/

/-- **Calls of a proven program are sound**, at every fuel. -/
theorem call_sound {p : Program} {oracle : Oracle} (hp : provenProgram p = true)
    (ho : OracleTrusted { prog := p, oracle := oracle }) (n : Nat) : CallOK { prog := p, oracle := oracle } n := by
  unfold provenProgram accepts at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨hc, hpr⟩ := hp
  have hc' : checkProgram p = .ok () := by
    revert hc; cases checkProgram p with
    | ok u => intro _; cases u; rfl
    | error _ => intro h; cases h
  have hpr' : proveProgram p = .ok () := by
    revert hpr; cases proveProgram p with
    | ok u => intro _; cases u; rfl
    | error _ => intro h; cases h
  exact (t7At (globalOK_of ho hc' hpr') (fnsOK_of hc' hpr') (relFnsOK_of hc' hpr') n).call

/-- **Theorem T7.** A proven program, run with a trusted oracle from a `main`
with no parameters and no `require`, never ends in a logic panic, for every fuel and
every stack headroom (`StackExhausted` is a resource panic, R-15-CAT-8). -/
theorem t7 (p : Program) (oracle : Oracle) (fuel stack : Nat) (hp : provenProgram p = true)
    (ho : OracleTrusted { prog := p, oracle := oracle })
    (hmain : ∀ fn, p.fns.find? (·.name == p.main) = some fn → fn.params = [] ∧ fn.require = []) :
    (run p [] oracle fuel stack).noLogicPanic = true := by
  have hC := call_sound hp ho fuel
  have hcp : checkProgram p = .ok () := by
    unfold provenProgram accepts at hp
    simp only [Bool.and_eq_true] at hp
    revert hp; cases checkProgram p with
    | ok u => intro _; cases u; rfl
    | error _ => intro h; exact absurd h.1 (by simp)
  -- the run, from the start
  have key : ∀ (e : Signal) (s : St), (ExceptT.run (do
        callFn { prog := p, oracle := oracle } fuel (← findFn { prog := p, oracle := oracle } p.main) [] :
        M (Option Val × List Val))).run { stack := stack } = (.error e, s) → NoLogic e ∨ (∃ m, e = .stuck m) := by
    intro e s h
    unfold findFn at h
    split at h
    · rename_i fn hfind
      rw [pure_bind] at h
      obtain ⟨hpar, hreq⟩ := hmain fn hfind
      have hfind' : p.fns.find? (·.name == fn.name) = some fn := by
        have : fn.name = p.main := by simpa using List.find?_some hfind
        rw [this]; exact hfind
      have hfr : calleeFrame fn [] = .ok [] := by
        unfold calleeFrame; rw [hpar]; rfl
      have := hC fn [] [] [] { stack := stack } hfind' (checkProgram_mainRel hcp fn hfind) .nil (by rw [hpar]; exact .nil) (frameOf_calleeFrame hfr)
        (.inl (by rw [hreq]; intro c hc; cases hc))
      rw [h] at this
      exact .inl this.2
    · simp [stuck, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run, ExceptT.mk, bind, ExceptT.bind,
        ExceptT.bindCont, pure, StateT.pure, StateT.bind] at h
      have h1 := congrArg Prod.fst h
      simp only [Except.error.injEq] at h1
      exact .inr ⟨_, h1.symm⟩
  unfold run Run.noLogicPanic
  simp only []
  generalize hr : (ExceptT.run (do
        callFn { prog := p, oracle := oracle } fuel (← findFn { prog := p, oracle := oracle } p.main) [] :
        M (Option Val × List Val))).run { stack := stack } = res at key
  obtain ⟨r, s⟩ := res
  cases r with
  | ok v => rfl
  | error e =>
      rcases key e s rfl with hn | ⟨m, rfl⟩
      · cases e <;> simp_all [NoLogic]
      · rfl

end Core
