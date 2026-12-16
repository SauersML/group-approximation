---
rg: 2
id: nilradical-kourovka-21-103-citation
kind: route
title: Import Nilradical's answer to Kourovka 21.103 (Lean proof recorded by them)
target: nilradical-kourovka-21-103
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `ProdMin.kourovka_21_103` in `Kourovka/Problem21103/ProdMin.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem21103/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports agreeing builds, a comparison with the reference statement, the Lean kernel checks, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** For each factor the statement lists: Hausdorff, topological group, locally compact, every proper filter that is Cauchy from the left and from the right converges (Raikov completeness), and every coarser Hausdorff group topology is equal to the given one. The last clause is denied for the product. Lean orders topologies the other way round, so `t ≤ s` means that `s` is coarser.
