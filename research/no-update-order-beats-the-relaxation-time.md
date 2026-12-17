---
rg: 2
id: no-update-order-beats-the-relaxation-time
kind: claim
title: "For every distribution and every fixed order of updates, sweeps need at least a constant times the relaxation time of random updates"
---

## In plain words

To sample from a complicated distribution of `n` variables, one redraws one variable at a time given all others. One can choose the variable at random, or go through all variables in a fixed order. Can a clever order be much faster than chance? It can shorten the way from a bad start. It cannot beat the slowest mode of the random version: counted in single updates, a fixed order needs at least a constant times the relaxation time of random updates. This holds for every distribution and every order.

## Statement

Let `μ` be a probability distribution on a finite product set `S_1 x ... x S_n`. Let `P_v` redraw the coordinate `v` from its conditional law given the others. Let `P = (1/n) Σ_v P_v` be the chain with random updates and `t_rel(P)` the inverse of its spectral gap. For an order `α` of the coordinates let `P_α` be the chain that redraws all coordinates once in this order. `t_mix = t_mix(1/4)` is in total variation from the worst start. The time of `P_α` counts whole sweeps, the time of `P` counts single updates.

**Theorem.** `n t_mix(P_α) >= t_rel(P)/20`.

Whole sweeps matter here. With one fair coin placed first and `n - 1` constant coordinates, one single update is enough, while `t_rel(P) = n`.

**Corollary.** `t_mix(P) <= 20 log(4/μ_min) · n t_mix(P_α)`, where `μ_min` is the smallest positive probability of a point (and `P` is irreducible on the support of `μ`).

DERIVATION
no-update-order-beats-the-relaxation-time-proof

## What was known

- Gaitonde and Mossel (arXiv:2410.11136v2, Theorem 1.2 and Corollary 3.3) proved that fast sweeps imply fast random updates, with a polynomial loss: for one good order their bound for `t_mix(P)` has the size `n^6 t_mix(P_α)^4 log(1/μ_min)`, up to logarithms. They expect that their exponents are not optimal. The theorem above replaces this by `n t_mix(P_α) log(1/μ_min)`, which is linear.
- In the other direction they show `t_mix(P_α) <= C n t_mix(P) log(1/μ_min)`, sharp up to the logarithm.

The constant order is right: for a product measure `t_rel(P) = n` and one sweep is enough.

## Use

For the Ising model without field this gives a part of the second half of the question of Levin, Peres and Wilmer: [ising-sweeps-gain-at-most-a-logarithm](ising-sweeps-gain-at-most-a-logarithm.md).

**Status (2026-12-17).** AI proof, checked by hand by two other AI agents. Each of them also tested it by computer on small systems and found no exception. No human expert has checked it. We found no earlier source for the linear bound in a short search. Similar inequalities for products of projections are common, and we do not claim that it is new.
