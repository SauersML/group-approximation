---
rg: 2
id: nilradical-kourovka-14-90-citation
kind: route
title: Import Nilradical's answer to Kourovka 14.90 (Lean proof recorded by them)
target: nilradical-kourovka-14-90
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Kourovka1490.kourovka_14_90` in `Kourovka/Problem1490/Kourovka1490.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem1490/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** As in 14.89(a), `t` is chosen after `a` and before the prime and the group, and abundance `a` is expressed by the order and the class number. Lean numbers the lower series from 0, so `γ_i` is `lowerCentralSeries (i - 1)`. For `i = c + 1` both sides are trivial.
