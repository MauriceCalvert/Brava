/-
Counterchecks step 5: the premises of the top theorems are satisfiable, and rejection works.

`Core.t1_t7` is conditional: `provenProgram p`, `OracleSound`, a `main` with no parameters and no
`require`. The program `sanity` below meets the program premises at once, so the theorem is not
vacuous there, and it uses a loop with an invariant, a handle owned by a `with` and released, a
closure, a map owner and a `try`. The rejections show `accepts` and `provenProgram` have teeth.
-/
import Featherweight.Examples

namespace Core.Sanity

open Core Core.Examples Core.Proof

def addkFn : Fn :=
  { name := "addk", params := [{ name := "env", ty := .record "KEnv" [("k", small)] }, { name := "x", ty := small }]
    result := some .integral
    body := [.ret (.prim .add [.field (.var "env") "k", .var "x"])] }

/-- A loop with an invariant, a `with` handle moved into a map owner, a `try`, a closure call. -/
def sanity : Program where
  fns := [addkFn,
    { name := "main", params := [], result := some .integral
      body := [
        .decl "k" (.fn [small] .integral false {}) (.val (.closure "addk" (.record "KEnv" [("k", .int 1)]))),
        .with "m" (.map small file) (.val (.map [])) [
          .with "f" file (.gateway "open" []) [.mapPut "m" (.val (.int 1)) "f"],
          .with "g" file (.gateway "open" []) [
            .decl "ok" .boolean (.gateway "write" [.var "g"]),
            .try [.decl "n" small (.val (.int 3))] [(.others, "e", [])]],
          .decl "i" small (.val (.int 0)),
          .while (.prim .lt [.var "i", .val (.int 5)]) [.prim .le [.var "i", .val (.int 5)]] [
            .assign "i" (.prim .add [.var "i", .val (.int 1)])]],
        .ret (.callValue (.var "k") [.val (.int 3)] false {})] }]
  gateways := files
  main := "main"

#guard accepts sanity
#guard provenProgram sanity
#guard Deloan.cleanB sanity
#guard (run sanity (oracle := fileOracle)).notStuck
#guard (run sanity (oracle := fileOracle)).noLogicPanic
#guard (run sanity (oracle := fileOracle)).allReleased
#guard match (run sanity (oracle := fileOracle)).outcome with
  | .returned (some (.int 4)) => true | _ => false
-- `main` has no parameters and no `require`, the other premises of `t1_t7`
#guard sanity.fns.all fun fn => fn.name != sanity.main || (fn.params.isEmpty && fn.require.isEmpty)

/-- The trust premise holds of a concrete oracle for a toy gateway signature (`files`): `open`
answers a fresh handle of a handle-typed gateway, `write` a boolean. -/
example : OracleSound ⟨withFile, fileOracle⟩ := by
  intro g vs k
  by_cases h1 : g = "open"
  · subst h1
    simp only [fileOracle]
    intro gw hg
    simp only [withFile, files, List.find?_cons, List.find?_nil] at hg
    cases hg
    exact ⟨"File", rfl⟩
  · simp only [fileOracle, h1]
    refine ⟨?_, ?_⟩
    · exact .bool true
    · intro gw hg
      by_cases h2 : g = "write"
      · subst h2
        simp [withFile, files, List.find?_cons] at hg
        subst hg
        exact ⟨rfl, .boolean true, .boolean true⟩
      · have e1 : ("open" == g) = false := by
          simp only [beq_eq_false_iff_ne]; exact fun h => h1 h.symm
        have e2 : ("write" == g) = false := by
          simp only [beq_eq_false_iff_ne]; exact fun h => h2 h.symm
        simp [withFile, files, List.find?_cons, e1, e2] at hg

-- Rejections. Use after a lend that panicked:
#guard !accepts deadAfterPanic
-- a handle that is declared but never owned by a `with` (leaks)
#guard !accepts (mainOnly [.decl "f" file (.gateway "open" [])])
-- an owner given up twice
#guard !accepts (mainOnly [.with "m" (.map small file) (.val (.map [])) [
  .with "f" file (.gateway "open" []) [.mapPut "m" (.val (.int 1)) "f", .mapPut "m" (.val (.int 2)) "f"]]])
-- a subscript the analysis cannot prove: typed, but not proven
#guard accepts (indexing false) && !provenProgram (indexing false)
-- a closure created at a function type its effects do not fit (it panics with `Oops`)
def boomFn : Fn :=
  { name := "boom", params := [{ name := "env", ty := .record "KEnv" [("k", small)] }, { name := "x", ty := small }]
    result := some .integral, body := [.panic (.record "Oops" [])] }
def boomProg : Program :=
  { fns := [boomFn, { name := "main", params := [], result := none, body := [
      .decl "k" (.fn [small] .integral false {}) (.val (.closure "boom" (.record "KEnv" [("k", .int 1)])))] }],
    main := "main" }
#guard !accepts boomProg
-- a `release` that can raise a logic panic is accepted by the checker but not proven
#guard accepts (withPairRel [.release "b", .release "a", .decl "z" small (.val (.int 500))]) &&
  !provenProgram (withPairRel [.release "b", .release "a", .decl "z" small (.val (.int 500))])

end Core.Sanity
