---
rg: 2
id: nilradical-kourovka-18-10-citation
kind: route
title: Import Nilradical's answer to Kourovka 18.10 (Lean proof recorded by them)
target: nilradical-kourovka-18-10
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1810.answer` in `Kourovka/Problem1810/K1810/Theorem.lean`, github.com/alunik/kourovka-lean at commit `cddd1590dcb0baae8061bdd512e913a94aab054f`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/164b795ca63cd80551f366f3241d5007f036fe4d/Kourovka/Problem1810/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `answer` is the negation of `Question`, which says that the equality holds for all Fitting formations, all finite `G` and all subnormal `U`, `V` that generate `G`. The class in Lean contains the trivial group and is closed under isomorphisms, since these are surjections. The residual is the intersection of the kernels of all maps onto finite members of the class; for a finite group this is the `R(H)` above, by the closure under subdirect products. The group made from `A_5` is not in the final statement.
