---
rg: 2
id: nilradical-kourovka-20-4b-citation
kind: route
title: Import Nilradical's answer to Kourovka 20.4(b) (Lean proof recorded by them)
target: nilradical-kourovka-20-4b
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Cut.kourovka_20_4b` in `Kourovka/Problem204b/Cut/Theorem.lean`, github.com/alunik/kourovka-lean at commit `cddd1590dcb0baae8061bdd512e913a94aab054f`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/164b795ca63cd80551f366f3241d5007f036fe4d/Kourovka/Problem204b/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports agreeing builds, a comparison with the reference statement, the Lean kernel checks, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `IsCut H` says that `zpowers x = zpowers y` implies `IsConj x y ∨ IsConj x y⁻¹`. The theorem gives a finite group that is cut and a member `Q` of `Sylow 3 H` that is not, where conjugacy in `Q` uses only elements of `Q`.
