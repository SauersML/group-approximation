---
rg: 2
id: nilradical-kourovka-6-2-citation
kind: route
title: Import Nilradical's answer to Kourovka 6.2 (Lean proof recorded by them)
target: nilradical-kourovka-6-2
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K62.kourovka_6_2` in `Kourovka/Problem62/K62/Theorem.lean`, github.com/alunik/kourovka-lean at commit `a46e19a0c3c2b6f007b5635072a08af9f70796c5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problem62/verification.json) (14 December 2026, Lean 4.36.0-rc1) reports a clean build, the comparison of the statement, the Lean kernel checks, Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with its definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The theorem has four parts: the equivalence of `Sublattice G` with the existence of data as in point 3 that pass `Test`; the construction of a group from such data; points 1 and 2 for a group given by data; the criterion for isomorphism (`Equivalent`). That every group has such data over `Q = G/Z` is used in the first part.
