---
rg: 2
id: fleming-viot-particles-in-plane-lipschitz-domains
kind: claim
root: true
title: "In a bounded plane Lipschitz domain, three or more particles, each reborn at a survivor when it hits the wall, never die infinitely often in finite time (open; the plane case of a question of Krzysztof Burdzy, November 2026)"
distinct_from:
  fleming-viot-particles-in-steep-lipschitz-domains: "that page is dimension 3 and higher, where infinitely many deaths can happen, given a theorem of Lin and Lu"
---

**OPEN.** The title states the answer that we expect, only to fix the statement. We have no proof.

**In plain words.** Three or more particles wander at random in a flat room. When one touches the wall it dies, and at the same moment one of the others, chosen at random, splits in two. Can infinitely many deaths happen in a finite time, so that the process breaks down? The wall is locally the graph of a function with bounded slope, however steep. In dimension 3 and higher this can happen in specially built rooms, if a theorem from a recent preprint holds; that is the page `fleming-viot-particles-in-steep-lipschitz-domains`. **In the plane the question is open.** We expect that it cannot happen there, and have no proof.

## The question

It is the case `d = 2`, `N ≥ 3` of number 6 on Burdzy's list [My favorite open problems](https://sites.math.washington.edu/~burdzy/open_mathjax.php), in the version of 11 November 2026.

`D` is a bounded connected open set in the plane whose boundary is locally the graph of a Lipschitz function. `N` particles move as independent Brownian motions in `D`. When one hits the boundary it jumps to the place of one of the other `N-1`, chosen uniformly. `τ_∞` is the limit of the times of the jumps. Is `τ_∞ = ∞` almost surely?

## What is known

* **Two particles: it never breaks down**, in every bounded domain. M. Kwaśnicki, *Fleming-Viot couples live forever*, Probability Theory and Related Fields 188 (2024), 1385-1408, [arXiv:2307.04143](https://arxiv.org/abs/2307.04143).
* **Walls that are not steep: it never breaks down.** M. Bieniek, K. Burdzy and S. Finch, *Non-extinction of a Fleming-Viot particle model*, same journal 153 (2012), 293-332, [arXiv:0905.1999](https://arxiv.org/abs/0905.1999), Theorem 5.1 of the arXiv version. In the plane, by our calculation, their condition says: near each boundary point the domain contains, uniformly, a wedge with an angle larger than `πN/(2(N-1))`. That is 135 degrees for `N = 3` and comes down to 90 degrees for large `N`. For a graph with `N = 3` the slope has to be below `√2 - 1`.
* **Integrable Martin kernel: it never breaks down.** I. Grigorescu and M. Kang, *Immortal particle for a catalytic branching process*, same journal 153 (2012), 333-361. We could not open the full text, so we do not say which angles it covers.
* **No circulation on trees.** Y. Lin and T. Lu, *Ancestral circulation beyond two Fleming-Viot particles*, [arXiv:2610.12589](https://arxiv.org/abs/2610.12589), a preprint on particles that move on a graph: the line of ancestors of the later population can run around a cycle for `N ≥ 3`, but not on a tree.

## Why the construction from higher dimension does not work

In dimension 3 and higher many thin obstacles stand on the floor. A particle can walk around each of them, so together they act like a medium that kills, and some such media carry the whole cloud in one direction. In the plane the cross-section at height `y` is an open set on a line. An obstacle that reaches up to height `y` cuts it into two rooms, and nobody gets from one to the other except over the top. The rooms at all heights form a tree. So there is no medium that a cloud could travel through, and by the result on trees no circulation is to be expected. This rules out one construction. It is not a proof that nothing else works.

## Attempts

All of this is heuristic.

**1. The exponent for very steep walls.** If the walls are very steep, the horizontal position settles much faster than the height changes. The height of the cloud then behaves like a Bessel process of dimension `2N`. Such a process reaches 0 only if its dimension is below 2. In other words, the exponent is `2N - 1`, where less than 1 would be needed. So there is much room, but only for walls that are very steep and change slowly.

**2. Monotonicity.** Let `w_i` be the chance that the line of particle `i` takes over. If `w_i` grew with the height of `i`, the cloud would be pushed upwards. *Where it breaks:* for `N ≥ 3` a longer life of one particle can hurt its relatives. The other page has an example with three particles.

**3. Straighten the walls.** Near a boundary point map the domain conformally to a strip, so that the boundary point becomes the left end. Brownian motion becomes Brownian motion with a clock that depends on the place, one clock for each particle. All the geometry is in the clocks. Let `Ψ` be the coordinate along the strip. It is harmonic, so the average of `Ψ` over all particles changes on average only at deaths, and the cloud comes to the boundary point only if `Ψ` goes to minus infinity. The question becomes: **is `Ψ(survivor) - Ψ(dead)` at least 0 on average, over long times?** For a wedge with angle `α` this reads: is `log(r_survivor / r_dead)` at least 0 on average, where `r` is the distance to the corner? *What is missing:* a proof, even for one wedge with a small angle and `N = 3`.

**4. A soft model on a line.** Let the particles move on a line and die at a rate `k(y)` that decreases with the height `y`, instead of at walls. Take `Ψ` with `Ψ' = √k` and let `M` be the average of `Ψ` over all particles. Between deaths `M` loses at the rate `(1/N) Σ_i |k'(y_i)| / (4 √k(y_i))`. By deaths it gains at the rate

`(1/(N(N-1))) Σ_{i<j} (k(y_i) - k(y_j)) (Ψ(y_j) - Ψ(y_i))`,

which is never negative, since the lower particle dies faster. If `k` changes slowly, the cloud is to leading order the one for constant `k`. Two particles then have a common ancestor about `(N-1)/(2k)` ago, so the mean square of their distance is `(N-1)/k`, and the gain is `(N-1)|k'|/(2√k)`. That is `2(N-1)` times the loss. For `k = a²/y²` with large `a` this gives a Bessel process of dimension `2N - 1`. In a wedge the cross-section also widens with the height, which adds 1. So it agrees with attempt 1. *What is missing:* the same for `k` that changes quickly, where the cloud can sit in special positions and the gain can be small for a long time. Even this model is open for us when `N ≥ 3`.

**Next steps that look possible.** Attempt 4 for every decreasing `k`. Attempt 3 for a single wedge and three particles.

**Status (2026-12-17).** Open, as far as we found. Searched together with the other page: this repository, web searches, DataCite, OpenAI's list of titles and the public collections of several authors who work on Burdzy's list. arXiv's own search has not been used yet. Not searched: MathOverflow, MathSciNet, zbMATH, Google Scholar. The site Left to Solve [lists the whole question](https://lefttosolve.com/p/burdzy-fleming-viot-lipschitz-nonextinction), the plane included, as open. Written by an AI agent.
