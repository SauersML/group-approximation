---
rg: 2
id: ising-spectral-gap-decreases-in-every-coupling
kind: claim
root: true
title: "Ising model without external field: strengthening any one attraction between two spins never makes random single-spin updates relax faster, on every finite graph (open)"
---

**OPEN, as far as we know.** We found no proof for all graphs and no counterexample. The title states the answer "yes" only to fix the statement.

**In plain words.** Magnets sit on the points of a network, and each wants to agree with its neighbours. At random times a magnet looks at its neighbours and chooses again. The network slowly forgets its start. If one of the ties is made stronger, is the forgetting always slower? It sounds obvious. But a stronger tie also holds a magnet that lies between two sides on one of them, and then it carries less news from one side to the other.

## The question

Asked in D. A. Levin, Y. Peres and E. L. Wilmer, [Markov Chains and Mixing Times](https://pages.uoregon.edu/dlevin/MARKOV/), second edition 2017, Chapter 26, Question 2. S. Nacu names Y. Peres as the source of the conjecture.

Weights `exp(sum J_xy s_x s_y)` with `J_xy >= 0`; each spin `x` is refreshed from its law given the others, at rate `r_x`. (In the book all rates are equal. All that we saw points to the same answer for all rates.) Is the gap non-increasing in each `J_xy`? A yes contains the questions about the temperature and about added edges.

The book's still more general question, about the distance `dbar(t)` at a fixed time, has the answer [no](a-stronger-ising-bond-can-lower-the-mixing-distance.md). It was first given by Yitzchak Shmalo in November 2026; that page has the references.

## What is known

* **Cycles:** S. Nacu, [Glauber dynamics on the cycle is monotone](https://arxiv.org/abs/math/0305056), 2003. The same paper has the lemma of Peres that the slowest function can be taken increasing.
* **Complete graph, temperature only:** V. Kargin, [arXiv:1103.0327](https://arxiv.org/abs/1103.0327), 2011.
* **December 2026, on Physics Commons (problem PC-651), found with AI help:** Mike N., [issue 34](https://github.com/OpenRSI-Foundation/physics-commons/issues/34): the best linear function gives a monotone bound on every graph, and this settles degree at most two. Yohtaro Soga, [issue 104](https://github.com/OpenRSI-Foundation/physics-commons/issues/104): every bridge, so all trees; the gap is quasi-concave in `tanh J_e` for each bond, so it is enough to look at a bond of strength 0, and there the issue gives an exact test; for every bond the gap is monotone once the bond is strong enough, with its asymptotics; weak backgrounds; one family on four spins. Denis Titov, [issue 199](https://github.com/OpenRSI-Foundation/physics-commons/issues/199): if the two ends of a bond have the same strengths to all other spins, then for `s < t` the gap at strength `s` is at least the smaller of the gap at strength `t` and the gap of the graph without the two ends. This gives monotonicity for triangles that share the bond, for a path or a cycle outside with symmetric attachments, and for a symmetric pendant triangle on any graph. We have read the statements, not checked the proofs.
* **Ours:** [the case where all but at most two spins are infinitely fast](two-slow-spins-relax-slowest-without-frustration.md), on any graph.

## A cleaner statement behind it

**Frustration never slows.** Give the bonds arbitrary signs and keep their strengths. Then the smallest decay rate among odd functions is at least that of the ferromagnet.

This implies the monotonicity in every bond, by a short convexity argument ([Section 1 here](two-slow-spins-relax-slowest-without-frustration-proof.md)). In floating-point searches with at most 5 spins and arbitrary rates we found no exception beyond rounding.

## Attempts

All of 17 December 2026; the numbers are floating point.

* **A Griffiths inequality for every order of updates.** Let `K_x` be the refresh of spin `x`. If `E[s_a K_{x1} ... K_{xm} s_b]` were increasing in each bond for every word `x1 ... xm`, the conjecture would follow. Millions of random tests agree with it, but it is **false**: path `2 - 1 - 0 - 3` with `J_12 = 2.628`, `J_01 = 1.784`, `J_03 = 1.336`, `a = b = 1`, word `1 0 1 0 1 3 0 1 0 1 0 1`: the derivative in `J_01` is about `-6 * 10^-5`. With the average over all orders, `E[s_a P^t s_b]`, we found no exception on at most 4 spins. This averaged form is a second candidate for the statement behind the conjecture.
* **Duplication of whole histories.** The proof for one slow spin compares two copies and fixes where they agree. If one does the same for the whole history of the dynamics, single histories give negative terms. Only their sum is positive.
* **General attractive interactions.** The conjecture is false for the heat bath when four-spin terms are allowed: centre 0 with rate 0.1, three leaves with rate 1, bonds 0.5, and a term `K s_0 s_1 s_2 s_3`. For `K = 0, 0.1` the gap is `0.051375, 0.051665` (repeated by a second agent with another program, as was the derivative above). So a proof has to use that the interactions are between pairs. For the dynamics with conductances `sqrt(w w')` or `(w + w')/2` four-spin terms did no harm in our tests.
* **A cone of positive functions.** For the slowest function `f` all character coefficients of `sqrt(w) f` are positive in random tests with at most 4 spins. This fails at the star with four leaves.
* **Where the next case stands.** For three slow spins the odd functions have dimension 4 and contain `s_a s_b s_c`. The comparison with signs needs, besides `E[1/cosh^2 h_a]`, the numbers `E[s_b s_c / cosh^2 h_a]`, and for these we have no inequality. In tests with up to 4 fast spins the inequality still holds with room to spare.
* **A formula that may help.** For the slowest function `f` with rate `l`, the conjecture for the bond `uv` says `E[ s_u s_v ( l f^2 - sum_x r_x (f - K_x f)^2 ) ] >= 0`: the places where `f` is large agree more often than the places where the energy sits.
