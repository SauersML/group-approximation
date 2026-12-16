---
rg: 2
id: nilradical-kourovka-16-47-citation
kind: route
title: Import Nilradical's answer to Kourovka 16.47 (Lean proof recorded by them)
target: nilradical-kourovka-16-47
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Conrad.kourovka_16_47` in `Kourovka/Problem1647/Conrad.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem1647/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The statement gives a torsion-free additive commutative group and excludes every lattice structure on it which is compatible with addition and has the Archimedean property above. The natural numbers in Lean contain 0, so the hypothesis includes `0 ≤ y`. This changes nothing: if `nx ≤ y` for all `n ≥ 1`, replace `y` by the maximum of `y` and 0. The size of the group is not in the statement.
