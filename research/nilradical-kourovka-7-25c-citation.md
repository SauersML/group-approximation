---
rg: 2
id: nilradical-kourovka-7-25c-citation
kind: route
title: Import Nilradical's answer to Kourovka 7.25(c) (Lean proof recorded by them)
target: nilradical-kourovka-7-25c
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K725.kourovka_7_25_c` in `Kourovka/Problem725c/K725/Theorem.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem725c/verification.json) (12 December 2026, Lean 4.35.0) reports a clean build, the comparison of the statement, the Lean kernel checks, Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with its definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** Words are lists of letters with signs. `Expressible B w` says that for every group `G` the function of three variables given by `w` is in the smallest set of functions that contains the three projections and is closed under the operations in `B`; equality is equality of functions on `G`, which allows the replacements. The theorem says that this is not a computable predicate of the pair, and `fixed_list` gives point 2. Groups in the lowest universe suffice, because a free group of finite rank decides.
