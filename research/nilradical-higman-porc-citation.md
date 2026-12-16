---
rg: 2
id: nilradical-higman-porc-citation
kind: route
title: Import Theorems 1 and 25 of Nilradical's draft on Higman's PORC conjecture (Lean proof recorded by them)
target: nilradical-higman-porc
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a one day old draft with a formal proof that we have not run.

**Source.** github.com/alunik/higman-porc at commit `e44c6138fd6a72110a19563915f45a377f428398`. In `lean/Porc.lean`: `Porc.eventual_failure`, `Porc.finitely_many_PORC`, `Porc.disproof`. In `lean/Porc/Approximation.lean`: `Porc.Approx.theorem25`, `mem_errors_iff`. Their [verification record](https://github.com/alunik/higman-porc/blob/e44c6138fd6a72110a19563915f45a377f428398/lean/STATUS.md) reports Lean 4.36.0-rc1, a build of all 181 files, a replay of the exported proofs in Lean's kernel from an empty environment, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, Sections 1 to 4, 14 and 15 of the paper, and the Lean statements with the definitions they use (`lean/Porc/Statement.lean`, `lean/Porc/ApproxDefs.lean`). We did not build the project and did not check the proofs.

**From the Lean statements to the claim.** `groupCount m` is the number of classes of group structures on a set with `m` elements, where two are equivalent if there is an isomorphism; this is the number of groups of order `m`. `EventualFailure` is point 1, with a numerator `P` and a denominator `Q ≠ 0` for `f`, and "infinitely many" said as "beyond every bound `B`". `PolynomialOnResidues n` is the property in point 2, for all primes including the small ones; the set of these `n` is finite. `theorem25` is point 3: `E n` is the greatest lower bound of the set of admissible exponents, which is not empty for large `n`; the cubic formula has real coefficients that depend only on `n` modulo 3; and 3 is the least period.
