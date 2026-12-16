---
rg: 2
id: nilradical-kourovka-21-48-citation
kind: route
title: Import Nilradical's answer to Kourovka 21.48 (Lean proof recorded by them)
target: nilradical-kourovka-21-48
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K2148.kourovka_21_48` in `Kourovka/Problem2148/K2148/Solution.lean`, github.com/alunik/kourovka-lean at commit `cddd1590dcb0baae8061bdd512e913a94aab054f`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/164b795ca63cd80551f366f3241d5007f036fe4d/Kourovka/Problem2148/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports two clean builds with the same result, a further build with statement comparison, the axiom audit, both Lean kernel checks, Nanoda and Comparator, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project. One agent of ours has read a part of the proof in Lean, see "Status" on the claim page.

**From the Lean statement to the claim.** `Counterexample` says: a group `G` such that no homomorphism `FreeGroup Bool → G` is injective, and a real function `q` with a bound `D` for the defect, `q (x ^ i) = i * q x` for all integers `i`, values above every real number, and a pair `x`, `y` with `q (x*y) ≠ q x + q y`. A nonabelian free subgroup would contain a free group of rank two. A function that is additive on powers as in point 3 restricts to a homomorphism on every cyclic subgroup, which is the Notebook's definition of homogeneous.
