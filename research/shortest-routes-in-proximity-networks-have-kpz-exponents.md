---
rg: 2
id: shortest-routes-in-proximity-networks-have-kpz-exponents
kind: claim
title: "OPEN: in planar proximity networks on random points (Gabriel graph and its relatives) the shortest route between places at distance r has length fluctuations of order r^(1/3) and strays r^(2/3) from the straight line (question of David Aldous)"
root: true
---

**OPEN, as far as we know.** We found no earlier answer for these networks. A plan is under Attempts; it is not a proof.

**In plain words.** Scatter towns at random over a plane and join two towns by a straight road when no other town lies in a certain region between them. The shortest route between two far towns is not straight. How far does it stray from the straight line, and how much does its length change from one random map to another?

## The question

David Aldous asks it on his [list of open problems](https://www.stat.berkeley.edu/~aldous/Research/OP/random_proximity.html) (the page shows no year; it cites a study of 2019). In our words, for a proximity graph on a Poisson process in the plane, let `D_r` be the length of the shortest route between two vertices at distance `r`, and `T_r` the largest distance of this route from the straight line. What are the orders of magnitude of `T_r` and of `Var D_r`?

**The precise statement we aim at.** Let `A` be a template between the open disc with diameter `xy` and the lune of `x, y`, symmetric and moved along by similarities. Two Poisson points are joined when their template holds no other point. This covers the Gabriel graph, the relative neighbourhood graph and the beta-skeletons with `1 <= beta <= 2`. The Delaunay triangulation is to be treated in the same way. Then there should be `mu > 1` and `0 < c < C` with, for all large `r`,

* `c r^(1/3) <= sd(D_r) <= C r^(1/3)` and `|E D_r - mu r| <= C r^(1/3)`;
* `P(T_r >= H r^(2/3)) -> 0` as `H -> infinity`, and `P(T_r <= delta r^(2/3)) -> 0` as `delta -> 0`, both uniformly in `r`.

All these graphs are planar. That matters: two routes that cross must meet in a town. Networks with crossing roads, such as the random geometric graph, are not covered by this statement.

## What is known

* **Definition of the networks:** D. Aldous and J. Shun, [*Connected spatial networks over random points and a route-length statistic*](https://arxiv.org/abs/1003.3700), Statistical Science 25 (2010).
* **Mean route length is at most linear in the distance:** D. Aldous, [arXiv:0911.5296](https://arxiv.org/abs/0911.5296).
* **Simulation:** A. P. Kartun-Giles, M. Barthelemy and C. P. Dettmann, [arXiv:1906.04314](https://arxiv.org/abs/1906.04314) (2019). They report two classes: wandering `3/5` and fluctuation `1/5` for random geometric and nearest-neighbour graphs, and `7/10` and `2/5` for the Gabriel graph, the relative neighbourhood graph and the Delaunay triangulation. The statement above would give `2/3` and `1/3` for the second class.
* **Upper bound for a related model:** the repository [FPP-fluctuations](https://github.com/scottnarmstrong/FPP-fluctuations) of S. Armstrong (December 2026; its text says that the mathematics is by an AI model) treats passage times for a random density in the plane that is isotropic, bounded above and below, and depends on the noise only within unit distance; Poisson points are allowed as noise. It shows fluctuations of order at most `s^(1/3)`, and reports a proof in Lean.
* **Matching lower bound for the same model:** a draft in the archive of that repository (`separating.tex`, 13 December 2026), without a Lean proof. We have read it, not checked it independently.
* **Relations between the exponents:** R. Basu, V. Sidoravicius and A. Sly, [arXiv:2312.14143](https://arxiv.org/abs/2312.14143), for rotation-invariant planar models.

* **Both bounds on the square lattice:** the same repository reports a Lean proof that passage times with independent edge weights have standard deviation and mean error of order `n^(1/3)`. There the weights may be unbounded, with a finite exponential moment.

**Why this does not settle the question.** A road network is not in the class of bounded densities, and it is not a lattice with independent weights. Off the roads the cost is infinite, a road can be long, and the cost of a local detour has no fixed upper bound. Cutting these quantities off at size `log r` would leave constants that depend on the cut-off.

**A variant that is settled from above.** If one may also walk across country at a fixed slow speed, and roads longer than a fixed length are left out, then the theorem for bounded densities applies directly: fluctuations are at most of order `r^(1/3)`, and the wandering is at most of order `r^(2/3)`. See `slow-walking-road-nets-fluctuate-by-cube-root`. The constants depend on the walking speed, so this does not pass to networks without walking.

## Attempts

**Carrying the bounded-density proofs over to networks (December 2026, in progress).** We have a full draft for an upper bound with a logarithm: `sd(D_r) <= C r^(1/3) (log r)^C`, and routes stray at most `C r^(2/3) (log r)^C` with high probability, for all networks named above. **Nobody but its author has read it, so it is not a result yet.** If it holds, the two exponents are at most `1/3` and `2/3`. Its steps:

1. *Local routes.* For the relative neighbourhood graph, if `uv` is not a road there is a town `w` with `|uw|, |wv| < |uv|`. Repeating this gives chains with decreasing steps, and long chains are very unlikely. A spanning forest made of roads then gives linear route lengths with exponential tails.
2. *Exploring without a fixed range.* On scale `r` all local irregularities are smaller than a power of `log r`, outside an event of probability smaller than every power of `r`. The exploration from two sources reveals the plane with this margin.
3. *Contacts between two routes* are counted from an allowance `(log r)^C` upwards. This is where the logarithm enters.

*Not done:* the lower bound of the matching order, a lower bound for the wandering, and removing the logarithm.

**A shortcut that fails.** We first wanted to bound the total length of roads in a bad region by the sum of their squared lengths, which should be at most a constant times the area. For the relative neighbourhood graph this is false: the points `(0, i h)` and `(1, i h)` give many parallel roads of length 1. It is true for a minimal spanning tree of the points in the region, and this is enough.

**A reduction that fails.** One cannot simply replace the network by a bounded density and quote the theorem above, for the reasons given under "Why this does not settle the question".

**A weaker aim that does not need these drafts.** The classical inequalities of Newman and Piza, with the relation between the exponents, suggest `1/5` and `3/5` as lower ends for isotropic models. A count over many scales suggests that they are not attained. This too is only a sketch.
