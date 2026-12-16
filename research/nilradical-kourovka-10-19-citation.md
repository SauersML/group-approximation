---
rg: 2
id: nilradical-kourovka-10-19-citation
kind: route
title: Import Nilradical's answer to Kourovka 10.19 (Lean proof recorded by them)
target: nilradical-kourovka-10-19
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Levchuk.kourovka_10_19` in `Kourovka/Problem1019/Kourovka1019/Theorem.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem1019/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement is an equivalence for a radical ring (not necessarily commutative, no unit), between "normal subgroups of the adjoint group and ideals of the Lie ring are the same subsets" and the conditions of the claim. We read the definitions of the adjoint group and of the sets `C_x` and `D_x`.
