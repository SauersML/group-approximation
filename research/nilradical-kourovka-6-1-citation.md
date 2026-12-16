---
rg: 2
id: nilradical-kourovka-6-1-citation
kind: route
title: Import Nilradical's answer to Kourovka 6.1 (Lean proof recorded by them)
target: nilradical-kourovka-6-1
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K61.kourovka_6_1` in `Kourovka/Problem61/K61/Theorem.lean`, github.com/alunik/kourovka-lean at commit `052b8f6d86626f152580e437ca15ba5ca5cd2004`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/37acb877dae6f84db20359aae7f7ae62615d860a/Kourovka/Problem61/verification.json) (13 December 2026, Lean 4.36.0-rc1) reports a clean build, the comparison of the statement, the Lean kernel checks, Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with its definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** Point 1 is the first part of the theorem together with the second part, which says that the test in the definition of an admissible family (`Diag`) is the same as `PrimeTest`, the condition with elements of prime power order. Points 2 and 3 are the fourth and the third part. Point 2 is stated with `Diag`, for all finite groups.
