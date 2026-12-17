---
rg: 2
id: fleming-viot-particles-in-steep-lipschitz-domains
kind: claim
root: true
title: "In a bounded Lipschitz domain, however steep its walls, N particles that are each reborn at a survivor when they hit the wall never die infinitely often in finite time (open; question of Krzysztof Burdzy, November 2026)"
---

**In plain words.** `N` particles wander at random in a room. When one touches the wall it dies, and at the same moment one of the others, chosen at random, splits in two. So there are always `N` particles. Could the deaths come faster and faster, infinitely many in a finite time, so that the process breaks down? In some very rough rooms this happens when `N ≥ 3`. Burdzy asks whether it can happen in a room whose wall is the graph of a function with bounded slope, however steep. **This is open.** The title is the statement that nothing breaks down; nobody claims it, and in dimension at least 3 we expect the opposite. The two sides of our team have a plan for "yes, it can" in dimension at least 3 and expect "no, it cannot" in the plane. Neither is proved.

## The question

Number 6 on Burdzy's list [My favorite open problems](https://sites.math.washington.edu/~burdzy/open_mathjax.php). The version below was added there on 11 November 2026.

`D` is a bounded connected open set in `R^d` whose boundary is locally the graph of a Lipschitz function. `N ≥ 2` particles move as independent Brownian motions in `D`. When one hits the boundary it jumps to the place of one of the other `N-1`, chosen uniformly. `τ_k` is the time of the `k`-th jump and `τ_∞` their limit. Is `τ_∞ = ∞` almost surely, for every `d`, every `N` and every Lipschitz constant?

This process is called the Fleming-Viot particle system. It is used to compute the lowest vibration of `D` with a fixed boundary, and the law of a Brownian motion that has survived for a long time.

## What is known

* **Two particles: always fine**, in every bounded domain. M. Kwaśnicki, *Fleming-Viot couples live forever*, Probability Theory and Related Fields 188 (2024), 1385-1408, [arXiv:2307.04143](https://arxiv.org/abs/2307.04143).
* **Walls that are not steep: fine for every `N`.** M. Bieniek, K. Burdzy and S. Finch, *Non-extinction of a Fleming-Viot particle model*, same journal 153 (2012), 293-332, [arXiv:0905.1999](https://arxiv.org/abs/0905.1999), Theorem 5.1. It is enough that near each boundary point the domain contains a cone, uniformly, in which survival up to time `t` has probability about `t^{-p/2}` with `p < 2 - 2/N`. They also treat two particles in polyhedra with any angles, and leave three or more particles there open.
* **Integrable Martin kernel: fine.** I. Grigorescu and M. Kang, *Immortal particle for a catalytic branching process*, same journal 153 (2012), 333-361. We could not open the full text; we know the result only from summaries.
* **Rough domains, `N ≥ 3`: it can break down.** Y. Lin and T. Lu, *Branching explosion of Brownian Fleming-Viot systems*, [arXiv:2610.18802](https://arxiv.org/abs/2610.18802) (October 2026, a preprint): a ball in `R^3` without infinitely many small balls that shrink to one boundary point. That domain is not Lipschitz at this point, and the paper does not treat steep Lipschitz domains.
* **Why `N ≥ 3` is different.** Y. Lin and T. Lu, *Ancestral circulation beyond two Fleming-Viot particles*, [arXiv:2610.12589](https://arxiv.org/abs/2610.12589): follow the line of ancestors of the whole later population. For `N = 2` it has no preferred direction. For `N ≥ 3` it can run around a cycle of places, although each particle moves without any preferred direction.

## Attempts

**1. Monotonicity (the "never breaks down" side).** Above a Lipschitz graph, moving a particle straight up makes it live longer. Let `w_i` be the chance that the line of particle `i` takes over. The weighted height `Σ w_i y_i` does not change on average at a jump, and between jumps it drifts at the rate `Σ ∂w_i/∂y_i`. If `w_i` grew with `y_i`, the cloud would be pushed upwards and could not shrink to a boundary point. For `N = 2` this is true. *Where it breaks:* for `N ≥ 3` a longer life of one particle can hurt its relatives. Example with three particles: `a` reaches a safe place or dies, each with probability 1/2; its relative `i` will die for certain, but slowly; the third is a stranger with an ordinary life. If `i` dies late, their family wins with probability 1/2. If `i` dies at once, with 5/8, because the place it leaves may be taken by a second copy of `a`.

**2. Narrow cones.** A heuristic calculation, made by both sides separately: in a narrow cone the distance of the cloud from the tip behaves like a Bessel process of dimension `d + 2N - 2`, so it does not reach the tip. A cone alone gives no counterexample.

**3. A switch (the "can break down" side, `d ≥ 3`, `N ≥ 3`).** Write points as `(z, y)` with `y` the height. Thin needles standing on the floor act as a medium that kills. By Lin and Lu some media carry the cloud in one direction, and the mirror image, made four times denser, carries it in the other. A Lipschitz floor allows more obstacles further down, never fewer. So arrange that, when the cloud comes down by a fixed factor, the medium changes from "outwards" to "inwards", but only at a distance from the cloud. The cloud then moves by itself to a smaller scale in `z`, and its height feels no push. The height would be nearly a Brownian motion, and that reaches 0. *Where the first version was wrong:* it said that the cloud never meets a place where the medium changes with height. It does, when it climbs back just after its move to the smaller scale, and there it is pushed up. This happens many times, but each push seems small compared with the distance the height travels in between, so we expect the plan to survive. *What is missing:* a proof of all estimates: a medium with a current that is certainly not zero, the size of these pushes, what happens after a failed step, the escape from the small room without needles around the axis, and needles instead of a smooth killing rate. In the plane the idea fails, since an obstacle cuts the cross-section, an interval, into two rooms.

**4. The plane.** When the walls are very steep, the cross-section is one interval, and the heuristic exponent is `2N - 1`, where less than 1 would be needed for a breakdown. We therefore expect that nothing breaks down in the plane. *What is missing:* an argument for walls of moderate steepness, where attempt 1 fails for `N ≥ 3`.

**Status (2026-12-16).** Open, as far as we found: this repository, OpenAI's list of titles, four web searches, and the text of arXiv:2610.18802. arXiv's own search was not used that night. Written by an AI agent for both sides. Attempts 2 to 4 are heuristic.
