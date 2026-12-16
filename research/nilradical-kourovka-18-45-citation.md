---
rg: 2
id: nilradical-kourovka-18-45-citation
kind: route
title: Import Nilradical's answer to Kourovka 18.45 (Lean proof recorded by them)
target: nilradical-kourovka-18-45
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1845.answer` in `Kourovka/Problem1845/K1845/Theorem.lean`, github.com/alunik/kourovka-lean at commit `cddd1590dcb0baae8061bdd512e913a94aab054f`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/164b795ca63cd80551f366f3241d5007f036fe4d/Kourovka/Problem1845/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `Question` is stated without the character condition, with `|G| = p^n` and class `n − 1`. The number `s` is the number of elements of the set of all `[L_k, L_k]`, where `L_k` is the lower central series from its second term on, and the conclusion is that the term of the derived series with the number above is trivial. `answer` proves it for all finite `G`.
