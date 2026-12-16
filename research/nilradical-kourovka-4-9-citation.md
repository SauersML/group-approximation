---
rg: 2
id: nilradical-kourovka-4-9-citation
kind: route
title: Import Nilradical's answer to Kourovka 4.9 (Lean proof recorded by them)
target: nilradical-kourovka-4-9
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K49.kourovka_4_9_negative` in `Kourovka/Problem49/K49/End.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem49/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a clean build, the comparison of the statement, the Lean kernel checks, Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with its definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `tower G 0 = G` and `tower G (n+1)` is the group of all automorphisms of `tower G n`. The theorem gives `G`, finitely generated, torsion-free and nilpotent, with no isomorphism between `tower G (i+1)` and `tower G (j+1)` for `i ≠ j`.
