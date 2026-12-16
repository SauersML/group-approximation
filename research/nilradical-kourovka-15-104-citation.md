---
rg: 2
id: nilradical-kourovka-15-104-citation
kind: route
title: Import Nilradical's answer to Kourovka 15.104 (Lean proof recorded by them)
target: nilradical-kourovka-15-104
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K15104.kourovka_15_104` in `Kourovka/Problem15104/K15104/Theorem.lean`, github.com/alunik/kourovka-lean at commit `a46e19a0c3c2b6f007b5635072a08af9f70796c5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problem15104/verification.json) (14 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement gives a group `G` in `Type` with `Group.ResiduallyFinite G`, the square law for all pairs, elements with `orderOf (w a b * w c d) = 0` (mathlib's way to say infinite order), and an infinite finitely generated subgroup inside the closure of the set of values. The word is written out in the statement.
