/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.GuardMsgs
public import Mathlib.Init

/-!
# The errors of a whole library in one build

A build stops at the first file with an error, so the files that import it are not looked at. `#report in` before a theorem
shows its errors as warnings that begin with `ERROR`, and the files after it can still use the theorem. This is only a tool for
work that is not finished: a library in which such a warning appears is not proved. A second warning says this each time.
-/

public meta section

open Lean Elab Command

/-- `#report in cmd` runs the command `cmd` and shows its errors as warnings that begin with `ERROR`. -/
elab "#report " "in " cmd:command : command => do
  let log ← Tactic.GuardMsgs.runAndCollectMessages cmd
  let mut shown : MessageLog := {}
  for m in log.toArray do
    if m.severity matches .error then
      shown := shown.add { m with severity := .warning, data := m!"ERROR {m.data}" }
    else
      shown := shown.add m
  modify fun s ↦ { s with messages := shown }
  if log.hasErrors then
    logWarningAt cmd "not proved: this declaration uses a step with an error, see above"
