---
rg: 2
id: nilradical-kourovka-9-37-citation
kind: route
title: Import Nilradical's answer to Kourovka 9.37 (Lean proof recorded by them)
target: nilradical-kourovka-9-37
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K937.kourovka_9_37` in `Kourovka/Problem937/K937/Endpoint.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem937/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We also followed the proof sketch by hand, as far as the claim page gives it. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement gives a type `G` with a group and a topology that make it a locally compact Hausdorff topological group, and a compact set whose algebraic closure is `G` (point 1). Point 2 is said for closed subgroups that are the closure of a finitely generated subgroup. Point 3 is said for all homomorphisms to soluble groups in any one universe. The step to "not prosoluble" is ours and theirs: the projections of an inverse limit of soluble groups are homomorphisms to soluble groups, and they separate points.
