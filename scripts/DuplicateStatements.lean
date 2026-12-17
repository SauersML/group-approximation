import GroupApproximation
import Audit.Scan

/-!
# Statements that stand in the library more than once

A list for people, not a gate.  The DUPLICATE scan of `scripts/Audit.lean` compares
statements as text, inside each of its parts of the library.  This list compares the
whole library at once, and up to the names of variables and the kind of brackets.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut groups : Std.HashMap Expr (Array Name) := {}
  for n in Audit.corpusNames env `GroupApproximation do
    let some (.thmInfo v) := env.find? n | continue
    groups := groups.insert v.type ((groups.getD v.type #[]).push n)
  let twins := groups.fold (init := (#[] : Array (Array Name))) fun acc _ ns =>
    if ns.size > 1 then acc.push ns else acc
  let extra := twins.foldl (init := 0) fun k ns => k + (ns.size - 1)
  logInfo m!"{groups.size} statements; {twins.size} of them are proved more than once, \
by {extra} theorems too many"
  for ns in twins do
    logInfo m!"same statement: {ns.toList}"
