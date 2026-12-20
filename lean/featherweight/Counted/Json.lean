import Lean.Data.Json
import Counted.Validate

/-!
# JSON interchange of OIR programs

The wire format the Go validator's differential test (docs/implement/rc_migration_plan.md §2.6, W4) writes and
`counted check` reads is exactly Lean's derived `ToJson`/`FromJson` encoding of the `Counted`
types, so it cannot drift from the model: a constructor change here is a format change. The
shape is documented in `lean/featherweight/COUNTED.md`.
-/

namespace Counted
open Lean

deriving instance ToJson, FromJson for Kind
deriving instance ToJson, FromJson for Word
deriving instance ToJson, FromJson for Prim
deriving instance ToJson, FromJson for Arg
deriving instance ToJson, FromJson for Instr
deriving instance ToJson, FromJson for Term
deriving instance ToJson, FromJson for Block
deriving instance ToJson, FromJson for Param
deriving instance ToJson, FromJson for Fn
deriving instance ToJson, FromJson for Lit
deriving instance ToJson, FromJson for Prog

/-- Parse an OIR program from JSON text. -/
def Prog.ofJsonText (s : String) : Except String Prog := do
  let j ← Json.parse s
  fromJson? j

end Counted
