---
rg: 2
id: nilradical-kourovka-8-14b-citation
kind: route
title: Import Nilradical's answer to Kourovka 8.14(b) (Lean proof recorded by them)
target: nilradical-kourovka-8-14b
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K814.kourovka_8_14b` in `Kourovka/Problem814b/K814.lean`, github.com/alunik/kourovka-lean at commit `a46e19a0c3c2b6f007b5635072a08af9f70796c5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problem814b/verification.json) (14 December 2026, Lean 4.36.0-rc1) reports a clean build, the comparison of the statement, the Lean kernel checks, Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with its definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `Counterexample` in Lean: a group `G` with `ExistentiallyClosed G` and a characteristic subgroup that is neither trivial nor everything. `ExistentiallyClosed` contains membership in the class (torsion-free, finitely generated subgroups nilpotent) and speaks of finite sets of equations and inequations with finitely many parameters and unknowns, solvable in any larger group of the class.
