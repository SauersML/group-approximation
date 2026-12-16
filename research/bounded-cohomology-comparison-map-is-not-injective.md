---
rg: 2
id: bounded-cohomology-comparison-map-is-not-injective
kind: claim
title: "The comparison map from continuous bounded cohomology to continuous cohomology of SL_3(C) is not injective in degree 5 (Kupers, Rudenko and Sierra)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Alexander Kupers, Daniil Rudenko and Ismael Sierra, [*On the injectivity conjecture of Monod*](https://arxiv.org/abs/2612.22720), arXiv 2612.22720v1, 14 December 2026, Theorem A and Theorem 2.1.

**Statement.** All coefficients are real.
1. The comparison map `H^5_{cb}(SL_3(C)) → H^5_c(SL_3(C))` is not injective.
2. `H^5_{cb}(SL_3(C))` has dimension at least 2.

**The question it answers.** One half of a problem of Monod, who asked whether the comparison map is an isomorphism for every connected semisimple Lie group with finite centre. The other half, surjectivity, is true by the same authors (`bounded-cohomology-surjects-for-semisimple-lie-groups`). The paper says that Zixiang Zhou also found a counterexample, with AI tools. The kernel is given by a cocycle of Goncharov, which the paper shows to be bounded.

**What it gives us.** For every lattice `Γ` in `SL_3(C)`, for example `SL_3(Z[i])`, the comparison map `H^5_b(Γ) → H^5(Γ)` is not injective either. Restriction from `SL_3(C)` to `Γ` commutes with the comparison maps, so it sends a nonzero class of the kernel to a class in the kernel; and on bounded cohomology this restriction is injective, because integration over the quotient of `SL_3(C)` by `Γ`, which has finite volume, gives a left inverse.
