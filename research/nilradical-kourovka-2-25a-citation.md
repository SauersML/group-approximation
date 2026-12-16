---
rg: 2
id: nilradical-kourovka-2-25a-citation
kind: route
title: Import Nilradical's answer to Kourovka 2.25(a) (Lean proof recorded by them)
target: nilradical-kourovka-2-25a
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K225.kourovka_2_25a` in `Kourovka/Problem225a/K225/Theorem.lean`, github.com/alunik/kourovka-lean at commit `a46e19a0c3c2b6f007b5635072a08af9f70796c5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problem225a/verification.json) (14 December 2026, Lean 4.36.0-rc1) reports a clean build, the comparison of the statement, the Lean kernel checks, Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with its definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement speaks of strict total orders on `G` with both translation laws. Its sets `pieces G` are the sets `D(H,χ)`, with a function on `G` in place of `χ`, of which only the values on `H` are used, and `test` is the word *possible* above. Points 1 and 2 are the two halves of the theorem. The bounds in "More than asked" follow from the two lemmas `differences` and `unions` in the same file.
