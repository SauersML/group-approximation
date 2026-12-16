---
rg: 2
id: nilradical-kourovka-17-15-citation
kind: route
title: Import Nilradical's answer to Kourovka 17.15 (Lean proof recorded by them)
target: nilradical-kourovka-17-15
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1715.bardakov`, `K1715.run_spec`, `K1715.letter_spec`, `K1715.factor_spec`, `K1715.generator_spec`, `K1715.tail_spec` in `Kourovka/Problem1715/K1715/Answer.lean`, github.com/alunik/kourovka-lean at commit `052b8f6d86626f152580e437ca15ba5ca5cd2004`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/37acb877dae6f84db20359aae7f7ae62615d860a/Kourovka/Problem1715/verification.json) (13 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `K1715.bardakov` is the claim with points 1 to 4 for the full group `RingAut (MvPolynomial (Fin n) ℤ)`: `active`, `gen` and `level` are functions on the natural numbers, and the normal form is a list of indices that is strictly increasing in level. `K1715.run_spec` is the same for the concrete functions.
