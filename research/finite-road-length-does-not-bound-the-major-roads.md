---
rg: 2
id: finite-road-length-does-not-bound-the-major-roads
kind: claim
title: "A scale-invariant road network can have finite length between random towns and still infinitely much major road per unit of area (question 6 (i) of David Aldous)"
---

**In plain words.** Put towns at random on the plane, about one per unit of area, and look at all roads that somebody uses to go from town to town. Call their length per unit of area `ℓ`. Now let everybody travel, not only the people in these towns, and look only at roads that somebody uses far from both ends of the trip. Call the length of these major roads per unit of area `p(1)`. David Aldous asked whether finite `ℓ` forces finite `p(1)`. It does not. The example is a street grid that is refined by a large factor `k` from one level to the next, with faster traffic on the higher levels. A trip uses, on each level, only streets next to its start or its goal. So a few towns use few streets. But each street is next to somebody, so when everybody travels, all of them are used.

## The question

Asked by David Aldous in *Scale-invariant random spatial networks*, Electron. J. Probab. 19 (2014), no. 15, https://arxiv.org/abs/1204.0817, Open Problem 6 (i) (number 32 (i) in the arXiv version): does (16), `ℓ < ∞`, imply (20), `p(1) < ∞`? The other axioms are kept: routes `R(z,z')` with a law invariant under translations, rotations and scalings, compatible with each other, and `E D_1 < ∞` for the length `D_1` of a route between points at distance 1. Aldous proves the converse, `ℓ ≤ 2p(1)`, and calls a network with (16) in place of (20) a *weak SIRSN*. The paper expects counterexamples to most of the four parts of this problem.

W. S. Kendall asked again. *Rayleigh random flights on the Poisson line SIRSN*, Electron. J. Probab. 25 (2020), https://arxiv.org/abs/1908.08481, orders three notions by strength: SIRSN, weak SIRSN, and *pre-SIRSN*, where the roads between the points of a Poisson process only have finite length in bounded sets, perhaps with infinite mean. The [notes for a talk of 29 May 2024](https://github.com/WilfridSKendall/WilfridSKendall.github.io/blob/main/talks/Short-Fibre-SIRSN-talk-2024/Short-Fibre-SIRSN-talk.qmd) say that no example was known yet of a weak SIRSN that is not a SIRSN, or of a pre-SIRSN that is not a SIRSN. Parts 2 and 3 below show that all three notions are different.

## Theorem

1. For each integer `k ≥ 64` there is a SIRSN `N_k` with

   `E D_1 ≤ 10^4`, `ℓ ≤ 10 √k`, `k/(200 ln k) ≤ p(1) ≤ 9k`.

2. There is a weak SIRSN with `p(1) = ∞`. So (16) does not imply (20).

3. There is a pre-SIRSN with `E D_1 ≤ 10^4` and `ℓ = ∞`, so it is not a weak SIRSN.

Part 2 follows from part 1 by mixing: choose `k = 64·4^i` with probability proportional to `k^(-2/3)`, `i = 0, 1, 2, ...`, and then the network `N_k`. All axioms survive a mixture, `E D_1 ≤ 10^4`, the mean of `√k` is finite, and the mean of `k/ln k` is infinite. Part 3 follows in the same way from the lower bound `ℓ ≥ 10^(-4) √k/ln k` for `N_k` with `k ≥ 2^14`, now with probabilities proportional to `k^(-1/2)`.

## Limits

* The examples in parts 2 and 3 are mixtures, so their laws are not ergodic. We expect that one can also let the factor `k` change at random from level to level, but have not written this down.
* The bounds say that `p(1)` can be as large as `ℓ^2`, up to a logarithm, while `E D_1` stays bounded. We do not know whether it can be larger.

**Status (2026-12-17).** Proof written by an AI agent in `finite-road-length-does-not-bound-the-major-roads-proof` and checked by hand by a second one, who found no gap. Part 3 (section 6 of the proof) was added later; the same reader checked it too and found no gap. No human expert has checked it. We found no earlier answer in the searches made for `six-answers-on-scale-invariant-road-networks`, nor in a search for this question alone on 17 December 2026 (two web searches, GitHub, the papers of Kendall named above). arXiv was searched by title and abstract the same day, and we found no earlier answer there.
