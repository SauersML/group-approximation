---
rg: 2
id: nilradical-kourovka-13-41-citation
kind: route
title: Import Nilradical's answer to Kourovka 13.41 (Lean proof recorded by them)
target: nilradical-kourovka-13-41
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1341.kourovka1341` in `Kourovka/Problem1341/K1341/Theorem.lean`, github.com/alunik/kourovka-lean at commit `a46e19a0c3c2b6f007b5635072a08af9f70796c5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problem1341/verification.json) (14 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement is the negation of `DecidableTheory`, which we read: there is a computable predicate on codes of sentences that is true exactly for the sentences that hold in every tree-free group. Tree-free is defined with an ordered abelian group Λ, a Λ-metric space that is a Λ-tree, and an action by isometries that is free and without inversions, all of which may depend on the group. The statement on a single countable group is from the sketch and is marked so.
