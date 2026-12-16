---
rg: 2
id: nilradical-kourovka-12-54-citation
kind: route
title: Import Nilradical's answer to Kourovka 12.54 (Lean proof recorded by them)
target: nilradical-kourovka-12-54
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1254.kourovka_12_54` in `Kourovka/Problem1254/K1254/Theorem.lean`, github.com/alunik/kourovka-lean at commit `a46e19a0c3c2b6f007b5635072a08af9f70796c5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problem1254/verification.json) (14 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement is the definition `McCleary` of the project, which we read: there is a lattice-ordered group that is normal-valued and whose lattice of convex ℓ-subgroups is order-isomorphic to that of no abelian lattice-ordered group. The definition of normal-valued is the one with values, as in the claim. That the example is uncountable is seen from its definition (the set of variables) and from the sketch, not from the statement.
