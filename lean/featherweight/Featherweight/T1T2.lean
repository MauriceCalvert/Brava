/-
Featherweight Brava — theorems T1 (type safety) and T2 (exactly-once release).

The fuel induction ties the pieces together: at every fuel, expressions, calls, statements, blocks,
loops, `with` initialisers and statement-call arguments are never stuck and keep the statement
invariant `TInvN` (which carries the owner accounting `live ~ owned ++ outer`). From an accepted
program and an oracle that answers with values of the gateways' types, a run of `main` (with no
parameters) is never stuck, returns a value of `main`'s declared result type, and on a normal or
panicking end leaves no live handle, every handle it created released exactly once.
-/
import Featherweight.T1Rel
import Featherweight.T1Map
import Featherweight.T1MapTake
import Featherweight.T1MapPut
import Featherweight.T1MapMerge
import Featherweight.T1MapClear

namespace Core

open Core.Proof

/-! ## Calls, statements and blocks at every fuel -/

section fuel
variable {cx : Ctx}

theorem callOK1_zero (cx : Ctx) : CallOK1 cx 0 := by
  intro fn vs s _ _ _ _ _ _ _ _ _ _
  rw [callFn]
  exact ⟨trivial, fun q h => by cases h⟩

theorem callOK1_succ {n : Nat} (G : GlobalOK1 cx) (ihE : ExprOK1 cx n) (ihB : BlockOK1 cx n)
    (ihR : RelOK1 cx n) : CallOK1 cx (n + 1) := by
  intro fn vs s L hfind hrel hlen hwt hpa hL hlvL hcA ho
  have hI := callInner_okLent G ihE ihB hfind hrel hlen hwt hpa hL hlvL ho hcA
  refine callFn_wrap1 s hlen hL (fun _ _ => ⟨lentUnitsOf_ok [] _
      (fun qv hqv => G.relLent fn (List.mem_of_find?_eq_some hfind) qv.1 (List.of_mem_zip hqv).1)
      (fun qv hqv hl => ⟨all2_of_mem_zip hwt _ _ hqv, hcA _ _ hqv hl⟩)
      (fun _ _ _ b _ hb => by simp at hb), ho⟩) (fun _ => ihR) fun _ => ⟨hI.1, fun _ q hq => hI.2 q hq⟩

theorem stmtOK1_zero (cx : Ctx) : StmtOK1 cx 0 := by
  intro fc Γ s L stm r _ _ _ _
  rw [execStmt]; trivial

theorem blockOK1_zero (cx : Ctx) : BlockOK1 cx 0 := by
  intro fc Γ s L b r _ _ _ _
  rw [execBlock]; trivial

theorem stmtOK1_succ {n : Nat} (G : GlobalOK1 cx) (ihE : ExprOK1 cx n) (ihB : BlockOK1 cx n)
    (ihW : WithOK1 cx n) (ihL : LoopOK1 cx n) (ihCA : CallArgsOK1 cx n) (ihC : CallOK1 cx n)
    (ihR : RelOK1 cx n) : StmtOK1 cx (n + 1) := by
  intro fc Γ s L stm r hP hs hres hc
  cases stm with
  | decl x t e => exact stmt1_decl ihE hP hs hc
  | assign x e => exact stmt1_assign ihE hP hs hc
  | loanCall f args => exact stmt1_loanCall G ihCA ihC hP hs hc
  | cond c t f => exact stmt1_cond ihE ihB hP hs hres hc
  | case scr arms => exact stmt1_case ihE ihB hP hs hres hc
  | «while» c invs body => exact stmt1_while ihL hP hs hres hc
  | exit => exact stmt1_jump (.inl rfl) hs hc
  | next => exact stmt1_jump (.inr rfl) hs hc
  | ret e => exact stmt1_ret ihE hP hs hc
  | panic e => exact stmt1_panic ihE hP hs hc
  | raise g => exact stmt1_raise hs hc
  | «try» body hs' => exact stmt1_try ihB hP hs hres hc
  | «with» h t e body =>
      exact stmt1_with ihR (hP ▸ checkWith_relTy hc) ihW ihB hP hs hres hc
  | move dst src => simp [checkStmt, fail, throw, throwThe, MonadExceptOf.throw] at hc
  | release h => exact stmt1_release ihR (fun vi hl => hP ▸ checkRelease_relTy hc vi hl) hs hc
  | mapRelease m k => exact stmt1_mapRelease ihE ihR hP hs (by rw [checkStmt] at hc; exact hc)
  | mapClear m => exact stmt1_mapClear ihR hP hs (by rw [checkStmt] at hc; exact hc)
  | mapPut m k x => exact stmt1_mapPut ihE ihR hP hs (checkStmt_mapPut_ok hc)
  | mapMerge a b f => exact stmt1_mapMerge ihC ihR hP hs (checkStmt_mapMerge_ok hc)
  | withMatch src x t error f => exact stmt1_withMatch ihR ihB hP hs hres hc
  | mapTake x m k b =>
      obtain ⟨vt, rb, hh, hrb, rfl⟩ := checkMapTake_ok hc
      exact stmt1_mapTake ihE ihR ihB hP hs hres hh hrb
  | «opaque» es as w => simp [checkStmt, fail, throw, throwThe, MonadExceptOf.throw] at hc
  | opaqueBlock b => simp [checkStmt, fail, throw, throwThe, MonadExceptOf.throw] at hc

theorem blockOK1_succ {n : Nat} (ihS : StmtOK1 cx n) (ihB : BlockOK1 cx n) : BlockOK1 cx (n + 1) := by
  intro fc Γ s L b r hP hs hres hc
  cases b with
  | nil => exact block1_nil hs hc
  | cons stm ss =>
      by_cases hm : ∃ dst src rv rest, stm = .move dst src ∧ ss = .ret (.var rv) :: rest
      · obtain ⟨dst, src, rv, rest, rfl, rfl⟩ := hm
        exact block1_moveRet hs hres hc
      · exact block1_cons ihS ihB hP hs hres (fun dst src r rest h1 h2 => hm ⟨dst, src, r, rest, h1, h2⟩) hc

/-- Everything, at fuel `n`. -/
structure AllOK1 (cx : Ctx) (n : Nat) : Prop where
  exprs : ExprsOK1 cx n
  call : CallOK1 cx n
  stmt : StmtOK1 cx n
  block : BlockOK1 cx n
  loop : LoopOK1 cx n
  withI : WithOK1 cx n
  callArgs : CallArgsOK1 cx n
  transits : TransitsOK1 cx n
  rel : RelOK1 cx n

theorem allOK1 (G : GlobalOK1 cx) : ∀ n, AllOK1 cx n
  | 0 => ⟨exprsOK1_zero cx, callOK1_zero cx, stmtOK1_zero cx, blockOK1_zero cx, loopOK1_zero cx,
      withOK1_zero cx, callArgsOK1_zero cx, transitsOK1_zero cx, relOK1_zero cx⟩
  | n + 1 =>
      let ih := allOK1 G n
      let ex1 := exprsOK1_succ G ih.exprs ih.call
      let tr1 := transitsOK1_succ ih.exprs.1 ex1.1 ih.transits
      ⟨ex1, callOK1_succ G ih.exprs.1 ih.block ih.rel,
        stmtOK1_succ G ih.exprs.1 ih.block ih.withI ih.loop ih.callArgs ih.call ih.rel,
        blockOK1_succ ih.stmt ih.block, loopOK1_succ ih.exprs.1 ih.block ih.loop,
        withOK1_succ G ih.exprs.2.1 ih.call ex1.1 tr1.1, callArgsOK1_succ ih.exprs.1 ih.callArgs, tr1,
        callRelease_ok1 G.relChecked ih.block ih.rel⟩

end fuel

/-! ## What `checkProgram` establishes -/

theorem checkProgram_main {p : Program} (h : checkProgram p = .ok ()) :
    ∃ fn, p.fns.find? (·.name == p.main) = some fn ∧ fn.result.any (·.hasHandle) = false := by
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
  have hfind : p.fns.find? (·.name == p.main) = some main := by
    unfold findFnC at hm
    split at hm
    · rename_i fn' h'; cases hm; exact h'
    · simp [fail, throw, throwThe, MonadExceptOf.throw] at hm
  refine ⟨main, hfind, ?_⟩
  cases hr : main.result with
  | none => rfl
  | some t =>
      rw [hr] at h
      simp only [except_bind_eq_ok] at h
      obtain ⟨u, hnh, _⟩ := h
      simpa using noHandle_ok hnh

theorem checkGateway_free {gw : Gateway} {u : Unit} (h : checkGateway gw = .ok u) :
    gw.result.hasPosition = false := by
  unfold checkGateway at h
  cases hp : gw.result.hasPosition
  · rfl
  · simp [hp, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- The global facts the T1 induction uses, from an accepted program and a typed oracle. -/
theorem globalOK1_of {cx : Ctx} (hacc : accepts cx.prog = true) (ho : OracleTyped cx) : GlobalOK1 cx := by
  have hcp : checkProgram cx.prog = .ok () := by
    unfold accepts at hacc
    split at hacc
    · rename_i h; exact h
    · cases hacc
  obtain ⟨hgws, hany⟩ := checkProgram_specAll hcp
  have hfns : ∀ fn ∈ cx.prog.fns, fn.releases = none → checkFn cx.prog fn = .ok () := fun fn hf hr =>
    (checkFnAny_spec (hany fn hf)).2.1 hr
  have hrels : ∀ fn ∈ cx.prog.fns, fn.releases.isSome → checkReleaseFn cx.prog fn = .ok () := fun fn hf hr =>
    (checkFnAny_spec (hany fn hf)).2.2 hr
  refine ⟨ho, fun g gw hg => checkGateway_free (hgws gw (List.mem_of_find?_eq_some hg)), fun f fn hf => ?_,
    fun f fn t hf ht => ?_, hfns, hrels, fun fn hf t ht => (checkFnAny_spec (hany fn hf)).1 t ht,
    fun fn hf hr => (checkReleaseFn_spec (hrels fn hf hr)).result, fun fn hf => checkFnAny_lent (hany fn hf)⟩
  · cases hr : fn.releases with
    | none =>
        obtain ⟨u, hh⟩ := checkFn_head (hfns fn (List.mem_of_find?_eq_some hf) hr)
        exact pnames_names (checkFnHead_ok hh).1
    | some _ => exact (checkReleaseFn_spec (hrels fn (List.mem_of_find?_eq_some hf) (by simp [hr]))).names
  · cases hr : fn.releases with
    | none =>
        obtain ⟨Γ, hchk⟩ := checkFn_specL (hfns fn (List.mem_of_find?_eq_some hf) hr)
        exact (hchk.result t ht).1
    | some _ =>
        rw [(checkReleaseFn_spec (hrels fn (List.mem_of_find?_eq_some hf) (by simp [hr]))).result] at ht
        cases ht

/-! ## Theorems T1 and T2 -/

/-- The value `main` returned has `main`'s declared result type (none when it declares none). -/
def ResultTyped (p : Program) (v : Option Val) : Prop :=
  ∃ fn, p.fns.find? (·.name == p.main) = some fn ∧
    match fn.result, v with
    | some t, some w => WT p t w
    | none, none => True
    | _, _ => False

/-- The run, before `run` reads its outcome. -/
theorem run_eq (p : Program) (oracle : Oracle) (fuel stack : Nat) :
    run p [] oracle fuel stack =
      let r := (ExceptT.run (do callFn ⟨p, oracle⟩ fuel (← findFn ⟨p, oracle⟩ p.main) [] :
        M (Option Val × List Val))).run { stack := stack }
      ⟨match r.1 with
        | .ok (v, _) => .returned v
        | .error (.panic p) => .panicked p
        | .error .fatal => .foreignFault
        | .error (.stuck m) => .stuck m
        | .error .fuel => .outOfFuel
        | .error _ => .stuck "control signal escaped main", r.2⟩ := rfl

/-- **The run of `main`, as a call.** -/
theorem main_call {p : Program} {oracle : Oracle} (fuel stack : Nat) (hacc : accepts p = true)
    (ho : OracleTyped ⟨p, oracle⟩) (hmain : ∀ fn, p.fns.find? (·.name == p.main) = some fn → fn.params = []) :
    ∃ fn, p.fns.find? (·.name == p.main) = some fn ∧ fn.result.any (·.hasHandle) = false ∧
      (ExceptT.run (do callFn ⟨p, oracle⟩ fuel (← findFn ⟨p, oracle⟩ p.main) [] :
        M (Option Val × List Val))).run { stack := stack } = (ExceptT.run (callFn ⟨p, oracle⟩ fuel fn [])).run { stack := stack } ∧
      CPost1N p fn [] { stack := stack } ((ExceptT.run (callFn ⟨p, oracle⟩ fuel fn [])).run { stack := stack }) := by
  have hcp : checkProgram p = .ok () := by
    unfold accepts at hacc
    split at hacc
    · rename_i h; exact h
    · cases hacc
  obtain ⟨fn, hfind, hnh⟩ := checkProgram_main hcp
  have G := globalOK1_of (cx := ⟨p, oracle⟩) hacc ho
  have hpar := hmain fn hfind
  have hfind' : p.fns.find? (·.name == fn.name) = some fn := by
    have : fn.name = p.main := by simpa using List.find?_some hfind
    rw [this]; exact hfind
  have hff : findFn ⟨p, oracle⟩ p.main = pure fn := by unfold findFn; simp only [hfind]
  refine ⟨fn, hfind, hnh, by rw [hff, pure_bind], ?_⟩
  refine CallOK1.n (allOK1 G fuel).call fn [] { stack := stack } hfind' (checkProgram_mainRel hcp fn hfind) (by rw [hpar]; rfl) (by rw [hpar]; exact .nil)
    (fun i q _ _ hq => by rw [hpar] at hq; simp at hq) (fun v hv => by cases hv)
    (by simp [OwnInv]) (by rw [hpar]; rfl)

/-- **T1 (type safety).** A run of an accepted program, under an oracle that answers every gateway
call with a value of the gateway's result type, a fresh handle for a handle result, or a foreign
fault (`OracleTyped`), with a `main` that takes no parameters, never ends stuck; when it returns, the
value has `main`'s declared result type. (It may also end by a panic, a foreign fault or running
out of fuel.) It holds for every fuel and every stack headroom: a call past the headroom raises
`StackExhausted`, a resource panic (R-15-CAT-8). -/
theorem t1 (p : Program) (oracle : Oracle) (fuel stack : Nat) (hacc : accepts p = true)
    (ho : OracleTyped ⟨p, oracle⟩) (hmain : ∀ fn, p.fns.find? (·.name == p.main) = some fn → fn.params = []) :
    (run p [] oracle fuel stack).notStuck = true ∧
      ∀ v, (run p [] oracle fuel stack).outcome = .returned v → ResultTyped p v := by
  obtain ⟨fn, hfind, _, heq, hpost⟩ := main_call fuel stack hacc ho hmain
  rw [run_eq]
  simp only []
  rw [heq]
  revert hpost
  generalize (ExceptT.run (callFn ⟨p, oracle⟩ fuel fn [])).run { stack := stack } = q
  obtain ⟨r, s⟩ := q
  intro hpost
  cases r with
  | ok rf =>
      obtain ⟨res, finals⟩ := rf
      refine ⟨rfl, fun v hv => ?_⟩
      simp only [Outcome.returned.injEq] at hv
      subst hv
      exact ⟨fn, hfind, hpost.1⟩
  | error e =>
      cases e with
      | panic q => exact ⟨rfl, fun v hv => by cases hv⟩
      | fatal => exact ⟨rfl, fun v hv => by cases hv⟩
      | fuel => exact ⟨rfl, fun v hv => by cases hv⟩
      | _ => exact hpost.1.elim

/-- **T2 (exactly-once release).** Under the premises of T1, a run that ends normally or by an
escaping panic leaves no live handle, and every handle it created (`0 .. nextHandle - 1`) was
released exactly once: the release log is a permutation of the created handles. A release of a
handle that is not live, or a gateway use of one (a use after release, or a second release), is a
stuck state of `Eval` (`releaseId`, `checkLive`), which T1 excludes. -/
theorem t2 (p : Program) (oracle : Oracle) (fuel stack : Nat) (hacc : accepts p = true)
    (ho : OracleTyped ⟨p, oracle⟩) (hmain : ∀ fn, p.fns.find? (·.name == p.main) = some fn → fn.params = []) :
    (match (run p [] oracle fuel stack).outcome with
      | .returned _ | .panicked _ => True
      | _ => False) →
    (run p [] oracle fuel stack).final.live = [] ∧
      (run p [] oracle fuel stack).final.released.Perm (List.range (run p [] oracle fuel stack).final.nextHandle) := by
  obtain ⟨fn, _, hnh, heq, hpost⟩ := main_call fuel stack hacc ho hmain
  have ho' := (ownAt ⟨p, oracle⟩ fuel).call fn [] { stack := stack } (by simp [OwnInv])
  rw [run_eq]
  simp only []
  rw [heq]
  revert hpost ho'
  generalize (ExceptT.run (callFn ⟨p, oracle⟩ fuel fn [])).run { stack := stack } = q
  obtain ⟨r, s⟩ := q
  intro hpost ho' hend
  have ho2 : OwnInv s := by cases r <;> exact ho'
  have fin : s.live = [] → s.live = [] ∧ s.released.Perm (List.range s.nextHandle) := fun h => by
    refine ⟨h, ?_⟩
    have := ho2
    unfold OwnInv at this
    rw [h, List.nil_append] at this
    exact this
  cases r with
  | ok rf =>
      obtain ⟨res, finals⟩ := rf
      refine fin ?_
      have hl := hpost.2.2.2.2
      have hres : handleOf res = [] := by
        cases hr : fn.result with
        | none =>
            have := hpost.1; rw [hr] at this
            cases res with
            | none => rfl
            | some _ => exact this.elim
        | some t =>
            have := hpost.1; rw [hr] at this
            cases res with
            | none => exact this.elim
            | some v =>
                have ht : t.hasHandle = false := by rw [hr] at hnh; simpa using hnh
                exact handleOf_nil (WT.handles_nil this ht)
      rw [hres] at hl
      exact List.Perm.eq_nil (by simpa using hl)
  | error e =>
      cases e with
      | panic q => exact fin (List.Perm.eq_nil (by simpa using hpost.2 q rfl))
      | _ => simp at hend

/-- A run from a fixed state that can only get stuck, and gets stuck there. -/
theorem stuck_of_hoare {α : Type} {x : M α} {s : St}
    (h : Hoare (· = s) x (fun _ _ => False) (fun e s' => s' = s ∧ ∃ m, e = .stuck m)) :
    ∃ m, (ExceptT.run x).run s = (.error (.stuck m), s) := by
  have := h s rfl
  revert this
  generalize (ExceptT.run x).run s = q
  obtain ⟨r, s'⟩ := q
  cases r with
  | ok a => exact fun h => h.elim
  | error e => intro ⟨h1, m, h2⟩; subst h1; subst h2; exact ⟨m, rfl⟩

/-- A release of a handle that is not live (a second release) is stuck. -/
theorem release_not_live {cx : Ctx} {i : HandleId} {s : St} (h : i ∉ s.live) :
    ∃ m, (ExceptT.run (releaseId cx i)).run s = (.error (.stuck m), s) := by
  rw [releaseId_run]
  have hc : s.live.contains i = false := by simpa using h
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- A gateway use of a handle that is not live (a use after release) is stuck. -/
theorem use_not_live {i : HandleId} {s : St} (h : i ∉ s.live) :
    ∃ m, (ExceptT.run (checkLive (.handle i))).run s = (.error (.stuck m), s) := by
  refine stuck_of_hoare ?_
  unfold checkLive
  refine Hoare.bind' Hoare.get' fun st => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
  subst h1; subst e1
  split
  · rename_i hc; exact absurd (List.contains_iff_mem.mp hc) h
  · exact Hoare.stuck' fun _ h => ⟨h, _, rfl⟩

/-! ## One trust premise, and T7 as rationale 27 §8 states it (finding #444) -/

/-- **The gateway trust premise** (R-16-TRUST-1), once for every theorem: a gateway answers
a value that fits (`Fits`: lengths within `MAX_LENGTH`) and, for a declared gateway, has a
handle-free result type, the shape of that type (`WT`) and lies within its bounds (`HasTy`);
a fresh handle only for a handle result; or a foreign fault. A release step (`releaseId`, under the
name `releaseGw`, which no gateway has) may also panic with a group a release can raise
(`ReleaseRaise`: `StackExhausted`, `AllocationFailure`). It gives both `OracleTyped`
(T1, T2) and `OracleTrusted` (T7). -/
def OracleSound (cx : Ctx) : Prop :=
  ∀ g vs k, match cx.oracle g vs k with
    | .value v => Fits v ∧ ∀ gw, cx.prog.gateways.find? (·.name == g) = some gw →
        gw.result.hasHandle = false ∧ WT cx.prog gw.result v ∧ HasTy gw.result v
    | .newHandle => ∀ gw, cx.prog.gateways.find? (·.name == g) = some gw → ∃ nm, gw.result = .handle nm
    | .foreignFault => True
    | .raise grp => ReleaseRaise grp ∧ cx.prog.gateways.find? (·.name == g) = none

theorem OracleSound.typed {cx : Ctx} (h : OracleSound cx) : OracleTyped cx := by
  intro g vs k gw hg
  have h1 := h g vs k
  revert h1
  cases cx.oracle g vs k with
  | value v => intro h1; exact ⟨(h1.2 gw hg).1, (h1.2 gw hg).2.1⟩
  | newHandle => intro h1; exact h1 gw hg
  | foreignFault => intro _; trivial
  | raise grp => intro h1; rw [h1.2] at hg; cases hg

theorem OracleSound.trusted {cx : Ctx} (h : OracleSound cx) : OracleTrusted cx := by
  intro g vs k
  have h1 := h g vs k
  revert h1
  cases cx.oracle g vs k with
  | value v => intro h1; exact ⟨h1.1, fun gw hg => (h1.2 gw hg).2.2⟩
  | newHandle => intro h1; exact h1
  | foreignFault => intro _; trivial
  | raise grp => intro h1; exact h1

/-- **T7 as rationale 27 §8 states it** (T1 with T7, under the one trust premise
`OracleSound`). A proven program, run from a `main` with no parameters and no `require`,
is never stuck and never ends in a logic panic: it ends normally, by a resource panic or
user payload, by `ForeignFault`, or not at all (out of fuel). -/
theorem t1_t7 (p : Program) (oracle : Oracle) (fuel stack : Nat) (hp : provenProgram p = true)
    (ho : OracleSound ⟨p, oracle⟩)
    (hmain : ∀ fn, p.fns.find? (·.name == p.main) = some fn → fn.params = [] ∧ fn.require = []) :
    (run p [] oracle fuel stack).notStuck = true ∧ (run p [] oracle fuel stack).noLogicPanic = true := by
  have hacc : accepts p = true := by
    unfold provenProgram at hp
    simp only [Bool.and_eq_true] at hp
    exact hp.1
  exact ⟨(t1 p oracle fuel stack hacc ho.typed fun fn h => (hmain fn h).1).1, t7 p oracle fuel stack hp ho.trusted hmain⟩

end Core
