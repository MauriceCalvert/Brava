/-
Featherweight Brava — JSON interchange of core programs.

`bravac --emit-core` (rationale 27 §8 plan stage 4) writes a core
`Program` as JSON; this file reads it back. The wire format follows
Lean's derived `ToJson`/`FromJson` encoding of the `Core` types, so the
format cannot drift from the core: a constructor change here is a format
change, and `docs/schema/featherweight_core.schema.json` plus bravac's
writer (`llvm_compiler/core/`) must follow it.

The instances live in this file, not in `Core.lean`, so adding them does
not rebuild the proofs.
-/
import Lean.Data.Json
import Featherweight.Core

namespace Core
open Lean

deriving instance ToJson, FromJson for Fmt
deriving instance ToJson, FromJson for Catalogue
deriving instance ToJson, FromJson for FnPanics
deriving instance ToJson, FromJson for PanicSet
deriving instance ToJson, FromJson for Ty
deriving instance ToJson, FromJson for Val
deriving instance ToJson, FromJson for PanicClass
deriving instance ToJson, FromJson for PanicSite
deriving instance ToJson, FromJson for Panic
deriving instance ToJson, FromJson for RoundMode
deriving instance ToJson, FromJson for Prim
deriving instance ToJson, FromJson for Expr
deriving instance ToJson, FromJson for Arg
deriving instance ToJson, FromJson for Pat
deriving instance ToJson, FromJson for Catch
deriving instance ToJson, FromJson for Stmt
deriving instance ToJson, FromJson for Param
deriving instance ToJson, FromJson for Fn
deriving instance ToJson, FromJson for Gateway
deriving instance ToJson, FromJson for Program

/-- Earlier programs omit the optional panic site. Keep their encoding valid. -/
private partial def withSiteDefaults : Json → Json
  | .arr xs => .arr (xs.map withSiteDefaults)
  | .obj fields =>
      Json.mkObj (fields.toList.map fun (key, value) =>
        let value := withSiteDefaults value
        if key == "panic" then
          match value with
          | .obj args =>
              match value.getObjVal? "site" with
              | .ok (.obj site) =>
                  let filled := if (Json.obj site).getObjVal? "boxed" |>.isOk then Json.obj site
                    else Json.mkObj (("boxed", .bool false) :: site.toList)
                  (key, Json.mkObj (args.toList.map fun (k, v) => (k, if k == "site" then filled else v)))
              | .ok _ => (key, value)
              | .error _ => (key, Json.mkObj (("site", .null) :: args.toList))
          | _ => (key, value)
        else (key, value))
  | value => value

/-- A subset of an enumeration (finding #2780, R-02-SUBSET-2) is written by `bravac
--emit-proof-core` as the enumeration with a `window` of the first and last position its values
may have; it is read as the proof-mode type `Ty.enumSub`, which no value has. An enumeration with
no window is the core's `Ty.enum`. -/
private partial def withEnumSubs : Json → Json
  | .arr xs => .arr (xs.map withEnumSubs)
  | .obj fields =>
      Json.mkObj (fields.toList.map fun (key, value) =>
        let value := withEnumSubs value
        match key, value with
        | "enum", .obj _ =>
            match value.getObjVal? "window" with
            | .ok (.arr _) => ("enumSub", value)
            | _ => (key, value)
        | _, _ => (key, value))
  | value => value

/-- Parse a core program from JSON text. -/
def Program.ofJsonString (s : String) : Except String Program := do
  let j ← Json.parse s
  fromJson? (withEnumSubs (withSiteDefaults j))

end Core
