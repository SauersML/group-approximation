---
rg: 2
id: nilradical-kourovka-21-80-citation
kind: route
title: Import Nilradical's answer to Kourovka 21.80 (Lean proof recorded by them)
target: nilradical-kourovka-21-80
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K2180.answer` in `Kourovka/Problem2180/K2180/Theorem.lean`, github.com/alunik/kourovka-lean at commit `cddd1590dcb0baae8061bdd512e913a94aab054f`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/164b795ca63cd80551f366f3241d5007f036fe4d/Kourovka/Problem2180/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a clean build, a comparison of the statement, the axiom audit, ordinary and strict kernel checks, Nanoda and Comparator, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `Question` asks for a type with a group structure and a linear order that is nontrivial, finitely generated (`Group.FG`), satisfies `b ≤ c → a*b ≤ a*c`, and in which for all `x ≠ 1`, `y ≠ 1` there is a `t` in the group with `t x t⁻¹ = y`. This is the claim word for word.
