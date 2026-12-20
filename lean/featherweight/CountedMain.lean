import Counted

open Counted

/-- How a run ended, with the number of non-immortal cells live at the end. -/
def runSummary (p : Prog) (fuel : Nat) : String := Counted.Examples.summary p fuel

/-- `counted check <file.json>`: decode an OIR program and print `accepted` or
`rejected: <where>` (exit code 0 or 1; 2 if the file does not decode).
`counted run <file.json> [fuel]`: also run it and print how the run ended. -/
def main (args : List String) : IO UInt32 := do
  let load (file : String) : IO (Option Prog) := do
    let txt ← IO.FS.readFile file
    match Prog.ofJsonText txt with
    | .ok p => return some p
    | .error e => IO.eprintln s!"decode: {e}"; return none
  match args with
  | ["check", file] =>
    match ← load file with
    | none => return 2
    | some p =>
      if validate p then IO.println "accepted"; return 0
      else
        IO.println s!"rejected: {(whyNot p (infer p)).getD "?"}"
        return 1
  | "run" :: file :: rest =>
    match ← load file with
    | none => return 2
    | some p =>
      let fuel := (rest.head?.bind String.toNat?).getD 100000
      IO.println s!"validator: {if validate p then "accepted" else s!"rejected: {(whyNot p (infer p)).getD "?"}"}"
      IO.println s!"run: {runSummary p fuel}"
      return 0
  | ["example"] =>
    IO.println (Lean.toJson Counted.Examples.loopProg).pretty
    return 0
  | _ =>
    IO.eprintln "usage: counted check <file.json> | counted run <file.json> [fuel] | counted example"
    return 2
