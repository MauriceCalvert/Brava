import Lean
open Lean Elab

/-- Result of stripping one source file. -/
structure Stripped where
  imports : Array Import
  body : String
  proofs : Nat

/-- Source range of a theorem's or example's proof, if `cmd` is one. -/
def proofRange?
    (cmd : Syntax) :
    Option (String.Pos.Raw × String.Pos.Raw) := do
  guard (cmd.getKind == ``Parser.Command.declaration)
  let decl : Syntax := cmd[1]
  let val : Syntax ←
    if decl.getKind == ``Parser.Command.theorem then some decl[3]
    else if decl.getKind == ``Parser.Command.example then some decl[2]
    else none
  pure (← val.getPos?, ← val.getTailPos?)

/-- Text of `text` from `start`, with each (sorted, disjoint) range replaced by `:= sorry`. -/
def replaceRanges
    (text : String)
    (start : String.Pos.Raw)
    (ranges : Array (String.Pos.Raw × String.Pos.Raw)) :
    String := Id.run do
  let mut out : String := ""
  let mut pos : String.Pos.Raw := start
  for (a, b) in ranges do
    out := out ++ String.Pos.Raw.extract text pos a ++ ":= sorry"
    pos := b
  out ++ String.Pos.Raw.extract text pos text.rawEndPos

/-- Elaborate `path` and return its imports and its body with every proof replaced by `sorry`. -/
def stripFile
    (path : System.FilePath) :
    IO Stripped := do
  -- The parser normalises CRLF to LF; slice the same text it parsed.
  let input : String := (← IO.FS.readFile path).crlfToLf
  let inputCtx : Parser.InputContext := Parser.mkInputContext input path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  unsafe enableInitializersExecution
  let (env, messages) ← processHeader header {} messages inputCtx
  if messages.hasErrors then
    for m in messages.toList do IO.eprintln (← m.toString)
    throw (IO.userError s!"{path}: import errors")
  let state : Frontend.State ←
    IO.processCommands inputCtx parserState (Command.mkState env messages {})
  if state.commandState.messages.hasErrors then
    for m in state.commandState.messages.toList do
      if m.severity == .error then IO.eprintln (← m.toString)
    throw (IO.userError s!"{path}: does not compile; strip only a clean build")
  let ranges : Array (String.Pos.Raw × String.Pos.Raw) := state.commands.filterMap proofRange?
  let start : String.Pos.Raw := header.raw.getTailPos?.getD 0
  pure {
    imports := headerToImports header
    body := replaceRanges input start ranges
    proofs := ranges.size }

/-- Usage: stripproofs OUT.lean ROOT FILE... (files in dependency order). -/
unsafe def main
    (args : List String) :
    IO UInt32 := do
  let out :: root :: files := args | do
    IO.eprintln "usage: stripproofs OUT.lean ROOT FILE... (dependency order)"
    return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mut imports : Array Name := #[]
  let mut bodies : String := ""
  let mut total : Nat := 0
  for f in files do
    let s : Stripped ← stripFile ⟨f⟩
    for i in s.imports do
      if i.module.getRoot != root.toName && !imports.contains i.module then
        imports := imports.push i.module
    bodies := bodies ++ s!"\n-- ===== {f} =====\nsection\n{s.body}\nend\n"
    total := total + s.proofs
  let head : String := String.join (imports.toList.map (s!"import {·}\n"))
  IO.FS.writeFile out (head ++ bodies)
  IO.println s!"{files.length} files, {total} proofs replaced by sorry -> {out}"
  return 0
