---
rg: 2
id: nilradical-kourovka-5-5-citation
kind: route
title: Import Nilradical's answer to Kourovka 5.5 (Lean proof recorded by them)
target: nilradical-kourovka-5-5
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K55.wehrfritz` in `Kourovka/Problem55/K55.lean`, github.com/alunik/kourovka-lean at commit `cddd1590dcb0baae8061bdd512e913a94aab054f`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/164b795ca63cd80551f366f3241d5007f036fe4d/Kourovka/Problem55/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a clean build, the comparison of the statement, the Lean kernel checks, Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with its definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** Lean calls the statement `Question`: a finitely generated `G`, a surjection onto a group `Q` with abelian kernel, a series in `Q` with cyclic quotients (three maps to `Z` and a cyclic last kernel), and for every finitely generated `M` with commutative commutator subgroup and every homomorphism `G → Aut(M)`: it is not injective. Finitely generated groups are countable, so the restriction of `M` to the lowest universe loses nothing.
