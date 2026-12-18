import Lean

/-!
# Which axioms does a library use?

`lake env lean -M 0 --run LibraryAxioms.lean MODULE MODULE ...`

Walks once through every declaration of these modules, private ones too, and through everything behind them.
Exit code: 0 if there is no axiom but `propext`, `Classical.choice` and `Quot.sound`, 1 if there is, 2 for wrong arguments.
-/

open Lean

def standard : List Name := [`propext, `Classical.choice, `Quot.sound]

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.println "usage: lake env lean -M 0 --run LibraryAxioms.lean MODULE MODULE ..."
    return 2
  let modules : Array Name := (args.map String.toName).toArray
  initSearchPath (← findSysroot)
  let env ← importModules (modules.map fun m => { module := m }) {}
  let src := env.toKernelEnv
  let mine : NameHashSet := modules.foldl (fun s m => s.insert m) {}
  let mut todo : Array Name := #[]
  let mut theorems : Nat := 0
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if mine.contains m then
      for c in data.constants do
        todo := todo.push c.name
        if let ConstantInfo.thmInfo _ := c then theorems := theorems + 1
  let own := todo.size
  let mut seen : NameHashSet := {}
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    unless seen.contains n do
      seen := seen.insert n
      let some c := src.find? n | throw <| IO.userError s!"there is no constant {n}"
      if let ConstantInfo.axiomInfo _ := c then axioms := axioms.push n
      if let ConstantInfo.inductInfo v := c then todo := todo ++ v.ctors.toArray
      todo := todo ++ c.type.getUsedConstants
      if let some v := c.value? (allowOpaque := true) then todo := todo ++ v.getUsedConstants
  IO.println s!"{modules.size} files, {own} declarations, {theorems} of them theorems, {seen.size} with all they need"
  IO.println s!"axioms: {axioms.toList}"
  let extra := axioms.filter fun a => !standard.contains a
  unless extra.isEmpty do
    IO.println s!"not among the three standard axioms: {extra.toList}"
    return 1
  if own == 0 then
    IO.println "no declaration found"
    return 2
  return 0
