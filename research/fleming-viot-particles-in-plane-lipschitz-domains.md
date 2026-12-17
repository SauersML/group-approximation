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

All of this is heuristic, except attempt 5 and the formulas in attempt 6.

**1. The exponent for very steep walls.** If the walls are very steep, the horizontal position settles much faster than the height changes. The height of the cloud then behaves like a Bessel process of dimension `2N`. Such a process reaches 0 only if its dimension is below 2. In other words, the exponent is `2N - 1`, where less than 1 would be needed. So there is much room, but only for walls that are very steep and change slowly.

**2. Monotonicity.** Let `w_i` be the chance that the line of particle `i` takes over. If `w_i` grew with the height of `i`, the cloud would be pushed upwards. *Where it breaks:* for `N ≥ 3` a longer life of one particle can hurt its relatives. The other page has an example with three particles.

**3. Straighten the walls.** Near a boundary point map the domain conformally to a strip, so that the boundary point becomes the left end. Brownian motion becomes Brownian motion with a clock that depends on the place, one clock for each particle. All the geometry is in the clocks. Let `Ψ` be the coordinate along the strip. It is harmonic, so the average of `Ψ` over all particles changes on average only at deaths, and the cloud comes to the boundary point only if `Ψ` goes to minus infinity. The question becomes: **is `Ψ(survivor) - Ψ(dead)` at least 0 on average, over long times?** For a wedge with angle `α` this reads: is `log(r_survivor / r_dead)` at least 0 on average, where `r` is the distance to the corner? *What is missing:* a proof, even for one wedge with a small angle and `N = 3`.

**4. A soft model on a line.** Let the particles move on a line and die at a rate `k(y)` that decreases with the height `y`, instead of at walls. Take `Ψ` with `Ψ' = √k` and let `M` be the average of `Ψ` over all particles. Between deaths `M` loses at the rate `(1/N) Σ_i |k'(y_i)| / (4 √k(y_i))`. By deaths it gains at the rate

`(1/(N(N-1))) Σ_{i<j} (k(y_i) - k(y_j)) (Ψ(y_j) - Ψ(y_i))`,

which is never negative, since the lower particle dies faster. If `k` changes slowly, the cloud is to leading order the one for constant `k`. Two particles then have a common ancestor about `(N-1)/(2k)` ago, so the mean square of their distance is `(N-1)/k`, and the gain is `(N-1)|k'|/(2√k)`. That is `2(N-1)` times the loss. For `k = a²/y²` with large `a` this gives a Bessel process of dimension `2N - 1`. In a wedge the cross-section also widens with the height, which adds 1. So it agrees with attempt 1. *What is missing:* the same for `k` that changes quickly, where the cloud can sit in special positions and the gain can be small for a long time. Even this model is open for us when `N ≥ 3`.

**5. Soft killing around a point, in every dimension: it never breaks down (proved below, read by nobody but its author).** Let `N ≥ 2` particles move as Brownian motions in `R^d`, `d ≥ 2`, and let a particle at `x ≠ 0` die at the rate `K(|x|)`, where `K` is a decreasing function, for example `K(r) = κ/r²`. This is a cone or a spike with its walls replaced by a medium that kills. Then there are only finitely many deaths in finite time. (The construction in dimension 3 and higher on the other page uses walls that are far from symmetric around the point.)

*Proof.* Let `Ψ(x) = log|x|` for `d = 2` and `Ψ(x) = -|x|^{2-d}` for `d ≥ 3`. It is harmonic, so between deaths `S = Σ_i Ψ(x_i)` is a local martingale. By the deaths `S` drifts at the rate

`(1/(N-1)) Σ_{i<j} (K(|x_i|) - K(|x_j|)) (Ψ(x_j) - Ψ(x_i)) ≥ 0`,

because `K` decreases and `Ψ` increases with `|x|`. The largest `|x_i|` never jumps up. So until it reaches a level `c`, `S` is a local submartingale that is bounded above, and it converges to a finite limit. Hence the particles cannot all tend to 0. Now let `ε > 0`. Whenever some particle has `|x_i| ≥ ε`, the following has a probability of at least `p(ε) > 0`: this particle stays near its place and alive for a time `h(ε) > 0`, and every other particle that dies in this time picks it the first time and then also stays near and alive. Then there are at most `N-1` deaths in the time `h(ε)`. So if the largest `|x_i|` came back above `ε` again and again while infinitely many deaths happened, this would take an infinite time. If it did not come back for any `ε`, all particles would tend to 0, which is excluded. ∎

The line in attempt 4 has a loss only because it leaves out that the room widens with the height. In the plane the harmonic `Ψ` has no loss. So the difficulty is in the hard walls: there the danger for a particle depends on how near it is to the wall, and not only on `Ψ`.

**6. Hard walls: one wedge.** Map the wedge to the strip `|θ| < π/2` with the coordinate `ρ` along it. The clock of particle `i` then runs at the rate `g(ρ_i)`, `g` decreasing, and dies when `θ_i` reaches `±π/2`. Let `w_l(θ_1, ..., θ_N)` be the chance that the line of particle `l` takes over if all clocks ran equally fast, and `Q = Σ_l w_l ρ_l`. The jumps of `Q` have mean 0, and `Q` drifts at the rate

`Σ_i g(ρ_i) Σ_l M_il (ρ_l - ρ_i)` with `M_il = (1/2) ∂²w_l/∂θ_i²`.

The rows and columns of `M` add up to 0. If `M_il ≥ 0` for all `i ≠ l`, then `M` is a sum of cycles, and for each cycle the drift is at least 0: take a concave `Γ` with `Γ' = g`, then `g(ρ_a)(ρ_b - ρ_a) ≥ Γ(ρ_b) - Γ(ρ_a)`, and the right sides add up to 0. For `N = 2` this works: `w_2` is the chance that particle 1 dies before particle 2, and it is convex in `θ_1`, since the chance to survive up to time `t` decreases in `t`. *Where it breaks:* for `N ≥ 3` the boundary rule gives `M_il = -(1/(N-1)) Σ_{j≠i} ∂_i ∂_j w` at the wall `θ_i = ±π/2`, taken after the jump of `i` to `j`. By a rough formula for `w` this is negative when `l` is in the middle of the strip and a third particle is near the wall. Then an early death of `i` hurts `l`, because `i` may come back as a copy of the third one. *What would revive it:* a bounded correction that depends on the differences `ρ_i - ρ_j`, or a proof that the drift is at least 0 on average.

**Next steps that look possible.** Attempt 6 for a single wedge and three particles. Then domains where the clock depends on `θ` too.

**Status (2026-12-17).** Open, as far as we found. Searched together with the other page: this repository, web searches, DataCite, OpenAI's list of titles and the public collections of several authors who work on Burdzy's list. arXiv's own search (17 December, 20 questions by title words, abstract words and authors) shows no earlier answer either. Not searched: MathOverflow, MathSciNet, zbMATH, Google Scholar. The site Left to Solve [lists the whole question](https://lefttosolve.com/p/burdzy-fleming-viot-lipschitz-nonextinction), the plane included, as open. Written by an AI agent.
