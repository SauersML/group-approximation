---
rg: 2
id: nilradical-kourovka-16-16-citation
kind: route
title: Import Nilradical's answer to Kourovka 16.16 (Lean proof recorded by them)
target: nilradical-kourovka-16-16
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1616.kourovka_16_16`, `K1616.counterexample` in `Kourovka/Problem1616/K1616/Theorem.lean`, github.com/alunik/kourovka-lean at commit `cddd1590dcb0baae8061bdd512e913a94aab054f`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/67b280e36dcde524b4de428606db043d215e1d7f/Kourovka/Problem1616/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `LeftEngel h` is the definition above with the commutator written out. `K1616.counterexample` gives the group with a linear order satisfying `a < b → ca < cb ∧ ac < bc` and the two elements. `K1616.kourovka_16_16` states the four negations: it is false that in every group of the class some subgroup consists exactly of the left Engel elements.
