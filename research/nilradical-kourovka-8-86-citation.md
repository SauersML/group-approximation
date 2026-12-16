---
rg: 2
id: nilradical-kourovka-8-86-citation
kind: route
title: Import Nilradical's answer to Kourovka 8.86 (Lean proof recorded by them)
target: nilradical-kourovka-8-86
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Charin.kourovka_8_86` in `Kourovka/Problem886/Kourovka886/Theorem.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem886/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a clean build, the comparison of the statement, the Lean kernel checks, Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with its definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** All hypotheses are written out in the theorem: Hausdorff, locally compact, finitely generated subgroups nilpotent, proper closed subgroups compact, `G` not compact. The conclusion is `x y = y x` for all `x, y`.
