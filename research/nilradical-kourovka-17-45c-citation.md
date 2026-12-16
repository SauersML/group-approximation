---
rg: 2
id: nilradical-kourovka-17-45c-citation
kind: route
title: Import Nilradical's answer to Kourovka 17.45(c) (Lean proof recorded by them)
target: nilradical-kourovka-17-45c
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1745.kourovka_17_45c` in `Kourovka/Problem1745c/K1745/Theorem.lean`, github.com/alunik/kourovka-lean at commit `a46e19a0c3c2b6f007b5635072a08af9f70796c5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problem1745c/verification.json) (14 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement is the claim, with `Nat.Coprime (Nat.card H) H.index` for the Hall property. The Sylow tower is the series `H > D > 1`; its factors have orders 5 and `11^6`.
