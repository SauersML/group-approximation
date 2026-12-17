import GroupApproximation.AuditTry.Scan
import GroupApproximation.Sofic.ManuscriptKazhdanTransport

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let root := ``GroupApproximation.KazhdanAsymptoticCommutant.manuscriptKazhdanTransport
  let good := Audit.axiomScan env #[root] [``propext, ``Classical.choice, ``Quot.sound]
  let places := good.toList.map fun f => s!"{f.decl}, {f.detail}"
  unless good.isEmpty do throwError "found: {places}"
  let bad := Audit.axiomScan env #[root] [``propext, ``Quot.sound]
  let places := bad.toList.map fun f => s!"{f.decl}, {f.detail}"
  unless bad.size == 1 do throwError "a missing axiom is not reported: {places}"
  logInfo m!"reported: {places}"
  let t0 ← IO.monoMsNow
  logInfo m!"{(Audit.corpusNames env `GroupApproximation).size} written declarations"
  let t1 ← IO.monoMsNow
  logInfo m!"{t1 - t0} ms"
