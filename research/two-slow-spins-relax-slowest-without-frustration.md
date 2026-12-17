---
rg: 2
id: two-slow-spins-relax-slowest-without-frustration
kind: claim
title: "In an Ising model on any graph where all but at most two spins are refreshed infinitely fast, the ferromagnet has the smallest odd spectral gap among all sign choices of its bonds, and strengthening a ferromagnetic bond never makes the gap larger"
---

**Status.** Ours: AI proof, 17 December 2026. Read by a second AI agent, no human expert has checked it. We found no earlier version. The case of one slow spin with all bonds ferromagnetic is Theorem 1 of Mike N. (see Credit).

**In plain words.** Magnets on a network want to agree with some neighbours and to disagree with others. If the wishes contradict each other, the network is frustrated. We think that frustration always helps the network to forget its past: with the same strengths, the network without contradictions forgets slowest. We prove this when at most two of the magnets are slow and all others adjust at once. A short argument then shows that in this case a stronger tie never means faster forgetting.

## Setting

`G` is a finite graph with bonds `J_e` of any sign, `w(s) = exp(sum J_xy s_x s_y)`, no field. Spin `x` is refreshed from its law given the others at rate `r_x > 0`. The *odd gap* is the smallest value of (Dirichlet form)/(variance) over functions with `f(-s) = -f(s)`. For a connected ferromagnet it is the spectral gap, because the slowest function can be taken odd and increasing. Lemma 3 in [Nacu's paper](https://arxiv.org/abs/math/0305056), due to Peres, gives an increasing slowest function `f` for equal rates, and the proof is the same for any positive rates. Then `f(s) - f(-s)` is odd, increasing and not zero.

Let `S` be a set of slow spins and let the rates outside `S` go to infinity. The gap converges to the gap of the *averaged chain* on `{±1}^S`: a slow spin `a` is refreshed at rate `r_a` while all fast spins are in equilibrium given `S`.

## Statement

**Theorem.** Let `|S| <= 2`.

1. For all signs `eps_e = ±1` the averaged chain with bonds `eps_e |J_e|` has odd gap at least that of the averaged chain with bonds `|J_e|`.
2. For `J_e >= 0` the gap of the averaged chain is non-increasing in every single `J_e`.

**Reduction (any `S`, also `S` = all spins).** If statement 1 holds for a graph with given rates and for all strengths, then statement 2 holds for it. So the question of Peres, [whether a stronger ferromagnetic bond always slows Glauber dynamics](ising-spectral-gap-decreases-in-every-coupling.md), would follow from: *frustration never slows the odd sector*.

For `S = {a}` the gap is `r_a E[1/cosh^2(h_a)]`, where `h_a = sum_y J_ay s_y` is the local field.

## Credit

* The case `S = {a}` of statement 2, that is, `E[1/cosh^2(h_a)]` is non-increasing in each bond: Mike N., [Physics Commons PC-651, issue 34](https://github.com/OpenRSI-Foundation/physics-commons/issues/34), Theorem 1, December 2026. We use the same kernel and the same calculus inequality; the comparison of all signs at once is ours.
* Quasi-concavity of the odd gap in `tanh J_e` for one bond, from the concavity of the conductances: Yohtaro Soga, [issue 104](https://github.com/OpenRSI-Foundation/physics-commons/issues/104), December 2026. The reduction applies that argument to all bonds together.
* The duplication of the spin system goes back to Percus and to Ginibre; the inequalities of Griffiths and of Fortuin, Kasteleyn and Ginibre are used.

Proof: [here](two-slow-spins-relax-slowest-without-frustration-proof.md).
