---
rg: 2
id: nilradical-kourovka-21-53-citation
kind: route
title: Import Nilradical's answer to Kourovka 21.53 (Lean proof recorded by them)
target: nilradical-kourovka-21-53
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Kourovka.Problem2153.not_statement` in `Kourovka/Problem2153/Final.lean`, github.com/alunik/kourovka-lean at commit `fab8915562b0b7202ae4c1c7d7765c4bd8e616ea`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/4c13da19c50b417e48ff2431a6ea76edade3eb81/docs/nilradical-21.53/verification.json) (16 September 2026, workflow 0.4.0-draft) reports a comparison with the frozen statement, the checks by Lean and Nanoda, a replay of all 159 modules the theorem depends on, no fresh build of the whole repository, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the final Lean theorem and the file with the statement and its definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `Statement` says: for every finite simple non-abelian `G`, every `d` of order 2 and the two smallest prime divisors 2 and `p` of `|G|`, the permutations of the conjugacy class of `d` that preserve all orders are exactly those that preserve 2 and `p`. Permutations that preserve all orders always preserve 2 and `p`, so its negation gives a permutation as in the claim. `whole_class_counterexample` has the colours 2 and 3 and the exchange of two elements.
