---
rg: 2
id: nilradical-kourovka-11-50-citation
kind: route
title: Import Nilradical's answer to Kourovka 11.50 (Lean proof recorded by them)
target: nilradical-kourovka-11-50
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1150.kourovka_11_50` in `Kourovka/Problem1150/K1150/Endpoint.lean`, github.com/alunik/kourovka-lean at commit `cddd1590dcb0baae8061bdd512e913a94aab054f`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/164b795ca63cd80551f366f3241d5007f036fe4d/Kourovka/Problem1150/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement assumes `n > 0` and `A[n] = 0`. Its first part, the definition `Realizes`, is point 1, together with the exactness of each `0 → A → X_f → C → 0`. Its second part is the bijection of point 2. The sums and quotients in the conditions on a triple are written out there element by element. The question leaves open what "classify" means, and the claim says so.
