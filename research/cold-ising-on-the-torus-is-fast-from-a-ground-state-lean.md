---
rg: 2
id: cold-ising-on-the-torus-is-fast-from-a-ground-state-lean
kind: route
title: "Keep the law from all plus between the plus phase and a box whose spins are freed one at a time (checked in Lean)"
target: cold-ising-on-the-torus-is-fast-from-a-ground-state
requires: []
artifacts:
  - GroupApproximation/Ising/Bubbles.lean
  - GroupApproximation/Ising/Stages.lean
  - GroupApproximation/Ising/PlusStart.lean
  - GroupApproximation/Ising/PlusStartPower.lean
  - GroupApproximation/MarkovChain/Flux.lean
  - GroupApproximation/MarkovChain/Shielded.lean
  - GroupApproximation/Ising/Torus/Defs.lean
  - GroupApproximation/Ising/Torus/Cube.lean
  - GroupApproximation/Ising/Torus/Above.lean
  - GroupApproximation/Ising/Torus/Contours.lean
  - GroupApproximation/Ising/Torus/Peierls.lean
  - GroupApproximation/Ising/Torus/Phase.lean
  - GroupApproximation/Ising/Torus/HasPlusPhase.lean
  - GroupApproximation/Ising/Torus/Main.lean
  - GroupApproximation/Ising/Torus/Theorem.lean
---

The whole proof is in Lean and assumes nothing: `ColdIsing.Torus.randomStart`. This page says how it goes, with the names of the steps. Notation as on the claim page; `μ` is the equilibrium on the torus and `m`, `r` are of order `log(n/ε)`.

## The box with plus outside, from all plus

1. **Contours.** With plus outside, a configuration is a family of contours, the closed surfaces between plus and minus. Let each contour vanish at rate one and let new ones appear at the rate that keeps the equilibrium. Two copies of this process approach each other at a constant rate, so it has a Poincaré inequality whose constant does not depend on the box.
2. **Back to single spins.** A contour with at most `k` plaquettes is removed by flipping the spins inside it in a good order, at a cost of `exp(3bk)`. Longer contours are rare. This gives, for each `k` and every function `f` on the configurations of a box `Λ`, the weak Poincaré inequality
   `Var f ≤ |Λ|² exp(3bk) E(f) + |Λ| exp(-(b - b₀) k) (max f - min f)²`, with `b₀ = log(128 d²)` (`Bubbles.variance_le_of_no_interface`). Here `E(f)` is the energy of `f` for the dynamics that redraws one spin at a time.
3. **Free the sites one at a time.** Begin with all spins frozen at plus. Each equilibrium is a warm start for the next one, with a density of at most `1 + exp(2db)`, and all plus stays below this process and above the equilibrium. The errors add up (`PlusStart.tv_plus_start_le`).
4. **Choose `k`** of order `(log L)/b`. Then `b` cancels in the exponent of the time. This gives the theorem for the box (`PlusStart.tv_plus_start_pow`). For the torus the boxes are small, and `k` is taken of order `log(n/ε)/b` instead.

## The torus

5. **The plus phase.** Call a configuration short if every connected set of plaquettes between unequal spins has fewer than `m` elements. By Peierls' argument all but a part `2d n^d exp(-m)` of `μ` is short (`chance_not_short_le`). A short configuration is plus or minus with small islands (`ground_const`). This defines a set `G`, the plus phase, and its mirror image.
6. **It is hard to leave.** One flip leads out of `G` only into rare configurations. A reversible chain started from `μ` conditioned on `G` is at time `t` within `t · flux(G)/μ(G)` of that law (`tv_push_conditioned_le`). So `ν = μ(· | G)` hardly moves for a long time, and the law from all plus stays above it.
7. **From above.** At each site, the law from all plus gives a plus at most the chance that it has in a box of radius `r` around the site with plus outside, at the same time (`evolve_spinAt_le`). By step 3 this is almost the equilibrium of that box (`evolve_spinAt_le_add`).
8. **The plus phase agrees with that box.** In `G` each site lies in a small region with plus all around it (`exists_shield`). The largest such region inside the box of radius `r` is known from the spins outside it, and up to rare configurations these spins also decide whether the configuration lies in `G`. So, given them, the spins inside follow the equilibrium with plus outside, and by monotonicity the chance of a plus is at least the one in the larger box. So under `ν` it is at least that chance, up to a small error (`mean_mul_sum_le_add`, `plusInBox_mul_chance_le`, `hasPlusPhase`).
9. **Two ordered laws.** If one law lies above another, their distance is at most the sum over the sites of the differences of the chances of a plus. By steps 6 to 8 the law from all plus is close to `ν` (`tv_lawFromPlus_le`).
10. **Symmetry.** The same holds for all minus and the mirror image of `G`, and `μ` is almost the mean of `ν` and its mirror image (`tv_gibbs_le`). The distance to a stationary law does not increase, so the bound holds at all later times (`tv_lawFromBoth_anti`).
11. **The constants.** With `ε ≥ exp(-a n)` the boxes of radius `r` fit into the torus, and the exponent `c = 33d + 12(d + 2) + 14` works for all `b ≥ b₁` at once (`randomStart_of_hasPlusPhase`).

No step uses that the distance from all plus is sub-multiplicative in time. R. Gheissari and A. Sinclair warn that it need not be (https://arxiv.org/abs/2106.11296, version 4, section 3.3).

## Where the steps come from

- **The plan of steps 5 to 10** is that of Gheissari and Sinclair (section 1.1): a phase that is hard to leave, weak spatial mixing within the phase, which is step 8, a small box with plus outside, and the equilibrium as a mean of the two phases. Their Theorem 3.1 needs only a bound from all plus; they put in known bounds from the worst start. A general criterion of this kind for monotone models is in P. Smolarova's thesis *Rapid mixing beyond worst-case initialisation* (Oxford 2026, https://doi.org/10.5287/ora-6r9mxqbob): Theorem 1.5, stated for the random-cluster model, and Section 3.1.3 for other monotone models. There local mixing is used only for the chain that begins in the extreme state. The thesis names Gheissari and Sinclair as the source of the method. Which parts of it were read is said on the claim page.
- **Steps 3 and 4** follow S. Ganguly and R. Gheissari (https://arxiv.org/abs/2611.31180, Lemmas 3.2 and 3.9), who prove the weak Poincaré inequality in dimension two by cut-width. Weak Poincaré inequalities are due to M. Röckner and F.-Y. Wang (2001).
- **Step 1.** Contours, and the bound for long ones in step 5, go back to R. Peierls. Births and deaths of contours are in R. Fernández, P. A. Ferrari and N. L. Garcia (https://arxiv.org/abs/math/9806131). The constant rate comes from the contraction method of M.-F. Chen and the path coupling of R. Bubley and M. Dyer.
- **Step 2.** A comparison of this kind with single spins is in Z. Chen, A. Galanis, L. A. Goldberg, W. Perkins, J. Stewart and E. Vigoda (https://arxiv.org/abs/1901.06653, sections 5.1 to 5.3), for expander graphs.
- **Steps 3, 7 and 8** use the inequalities of C. Fortuin, P. Kasteleyn and J. Ginibre and of R. Holley.
