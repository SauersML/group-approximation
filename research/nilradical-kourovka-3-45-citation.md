---
rg: 2
id: nilradical-kourovka-3-45-citation
kind: route
title: Import Nilradical's answer to Kourovka 3.45 (Lean proof recorded by them)
target: nilradical-kourovka-3-45
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K345.notebook_3_45` in `Kourovka/Problem345/K345/Endpoint.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem345/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a clean build, the comparison of the statement, the Lean kernel checks, Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with its definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean theorem gives a group `L`, a structure `X` with the three closure properties, and proves for `L`: no element of finite order except 1, every finitely generated subgroup nilpotent, and an `x` with `x ∉ X.radical L` and `x^2 ∈ X.radical L`. The radical is defined as the join of all normal subgroups in the class. A second theorem (`radical_isGreatest`) says that this join is itself in the class.
