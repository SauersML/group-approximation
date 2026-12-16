---
rg: 2
id: nilradical-kourovka-18-29-citation
kind: route
title: Import Nilradical's answer to Kourovka 18.29 (Lean proof recorded by them)
target: nilradical-kourovka-18-29
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1829.kourovka_18_29`, `K1829.mem_iff_clean`, `K1829.hereditary` in `Kourovka/Problem1829/K1829/Theorem.lean`, github.com/alunik/kourovka-lean at commit `052b8f6d86626f152580e437ca15ba5ca5cd2004`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/37acb877dae6f84db20359aae7f7ae62615d860a/Kourovka/Problem1829/verification.json) (13 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `Rules` lists the hypotheses: members are finite and soluble, the class contains the trivial group and is closed under isomorphism, normal subgroups, normal products and abnormal products `G = AB`. `Formation` is closure under surjective images and under passing from `G/N` and `G/M` to `G/(N ∩ M)`. `mem_iff_clean` is point 3 for finite `G`, `hereditary` is point 2. That the relation between primes is transitive, so that one can speak of blocks, is used in the proof and is not part of these three statements.
