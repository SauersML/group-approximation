---
rg: 2
id: nilradical-kourovka-17-51-citation
kind: route
title: Import Nilradical's answer to Kourovka 17.51 (Lean proof recorded by them)
target: nilradical-kourovka-17-51
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1751.kourovka_17_51`, `K1751.two_dense_pieces` in `Kourovka/Problem1751/Kourovka1751/Theorem.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem1751/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `G` has `IsTopologicalGroup` and `T2Space`, is not `DiscreteTopology`, and has no open countable subgroup with `x * x = 1` for all its elements. The conclusion is a map `c : G → ℕ` all of whose fibres are dense. `two_dense_pieces` has the same hypotheses and gives a dense set with dense complement.
