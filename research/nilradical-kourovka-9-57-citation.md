---
rg: 2
id: nilradical-kourovka-9-57-citation
kind: route
title: Import Nilradical's answer to Kourovka 9.57 (Lean proof recorded by them)
target: nilradical-kourovka-9-57
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K957.skiba` in `Kourovka/Problem957/K957/Theorem.lean`, github.com/alunik/kourovka-lean at commit `052b8f6d86626f152580e437ca15ba5ca5cd2004`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/37acb877dae6f84db20359aae7f7ae62615d860a/Kourovka/Problem957/verification.json) (13 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement is an equivalence for a formation of finite groups. One side says that the lattice of its subformations is distributive, the other is the test on three quotients, with the socle condition as in the claim. In Lean the group `H` of the claim appears as a quotient `G/T` of a group of the formation, which is the same, since formations are closed under quotients. Only non-empty formations are considered; adding the empty one below all others does not change distributivity.
