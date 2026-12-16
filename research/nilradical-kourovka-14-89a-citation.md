---
rg: 2
id: nilradical-kourovka-14-89a-citation
kind: route
title: Import Nilradical's answer to Kourovka 14.89(a) (Lean proof recorded by them)
target: nilradical-kourovka-14-89a
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Kourovka1489.kourovka_14_89a` in `Kourovka/Problem1489a/Kourovka1489/Solution.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem1489a/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The number `r` is chosen after `a` and before the prime, the order and the group. Lean takes the order `p^(2n+e)` and the class number in Hall's form as hypotheses, and the conclusion is `2n + e ≤ c + r`. That every finite `p`-group has such an `a` is Hall's theorem; the statement does not need it. The number `6a + 22` comes from an auxiliary theorem in the same file.
