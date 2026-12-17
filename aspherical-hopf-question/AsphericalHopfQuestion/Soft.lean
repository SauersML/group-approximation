/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.Declaration
public meta import Lean.Elab.Command

/-!
# For one diagnostic build only

This file turns the errors of a declaration into warnings, so that one build shows the errors of all
files.  A build with this file proves nothing.  It is taken out again before every other build.
-/

public meta section

open Lean Elab Command

/-- `m` as a warning if it is an error. -/
def softMessage (m : Message) : Message :=
  if m.severity == .error then { m with severity := .warning, data := m!"SOFT ERROR {m.data}" } else m

/-- Elaborates a declaration at once and turns its errors into warnings. -/
@[command_elab Lean.Parser.Command.declaration]
def softDeclaration : CommandElab := fun stx ↦ do
  let saved ← modifyGet fun s ↦ (s.messages, { s with messages := {} })
  try
    withScope (fun s ↦ { s with opts := s.opts.setBool `Elab.async false }) (elabDeclaration stx)
  catch e =>
    logException e
  finally
    modify fun s ↦ { s with
      messages := saved ++ { s.messages with
        unreported := s.messages.unreported.map softMessage } }

end
