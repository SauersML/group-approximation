---
rg: 2
id: slow-walking-road-nets-fluctuate-by-cube-root
kind: claim
title: "Random road networks in which one may also walk slowly across country: travel times over distance r fluctuate by at most order r^(1/3), and optimal routes stray at most order r^(2/3) (an application of a theorem from the repository FPP-fluctuations)"
---

**In plain words.** Scatter towns at random over the plane and build roads between near towns by some local rule. On a road you move at speed 1. You may also leave the roads and walk, at a small fixed speed. How long is the best trip between two places at distance `r`, and how far does it stray from the straight line? The travel time varies by at most a constant times `r^(1/3)`, and the best trip stays within about `r^(2/3)` of the straight line.

## Whose result this is

* **The question** behind it is by David Aldous, on a public [list of open problems](https://www.stat.berkeley.edu/~aldous/Research/OP/random_proximity.html): how large are these two quantities for proximity networks *without* walking? For that question see `shortest-routes-in-proximity-networks-have-kpz-exponents`. For Delaunay, Voronoi and relative neighbourhood graphs C. Hirsch, D. Neuhäuser and V. Schmidt proved that the length differs from `mu r` by at most `r^b` for every `b > 1/2`, and conjectured the exponent `1/3` for Delaunay and Voronoi in the plane ([ESAIM Probab. Stat. 20 (2016)](https://www.numdam.org/item/10.1051/ps/2016012.pdf)).
* **Item 1 is a special case of a theorem of others.** It is Theorem A of [FPP-fluctuations](https://github.com/scottnarmstrong/FPP-fluctuations) (S. Armstrong's repository, December 2026), for a homogeneous Poisson process. According to the repository the mathematics was obtained by the AI model Astra 6.3 on 12 and 13 December 2026, and the theorem is proved in Lean. It builds on work of S. Armstrong and A. Bou-Rabee. We only observe that networks with walking satisfy its assumptions.
* **Item 2** is deduced from item 1 in the proof page. That fluctuations and wandering are linked in this way is well known; for rotation-invariant planar models see R. Basu, V. Sidoravicius and A. Sly, [arXiv:2312.14143](https://arxiv.org/abs/2312.14143). We claim no novelty for it.

## Statement

Let `w` be a Poisson process of rate 1 in the plane. Fix a greatest road length `l > 0` and a slowness `M > 1`. A *local road rule* joins some pairs `x, y` of points of `w` with `|x-y| <= l` by the straight segment `xy`. Whether `xy` is a road depends measurably only on the points of `w` within distance `l` of every point of `xy`, and the rule commutes with translations and rotations. Examples, each with the roads longer than `l` left out:

* the random geometric graph: all pairs at distance `<= l`;
* the Gabriel graph, the relative neighbourhood graph, and every proximity graph whose template lies in the lune of `x, y`;
* the Delaunay triangulation, if only edges with an empty circumscribed disc of radius `<= l/2` are kept.

Moving along a road costs 1 per unit of length, and moving anywhere else costs `M` per unit of length. One may enter, leave and change roads at every point, also where two roads cross. Let `T(u,v)` be the smallest cost of a trip from `u` to `v`, and `T_r = T(0, r e_1)`.

There are `mu` in `[1, M]` and `C, c > 0`, depending on the rule, `l` and `M`, such that for all `r >= 1`:

1. `E exp( ( |T_r - mu r| / (C r^(1/3)) )^(3/2) ) <= 2`. In particular `Var T_r <= C' r^(2/3)`.
2. For all `H >= 1`, with probability at least `1 - C exp(-c H^3)`, every trip from `0` to `r e_1` of cost at most `T_r + 1` stays within distance `H r^(2/3)` of the segment from `0` to `r e_1`.

## What it says about the simulations, and what it does not say

A. P. Kartun-Giles, M. Barthelemy and C. P. Dettmann ([arXiv:1906.04314](https://arxiv.org/abs/1906.04314)) report exponents `2/5` and `7/10` for the Gabriel graph, the relative neighbourhood graph and the Delaunay triangulation. With walking allowed, at any fixed speed however small, and a greatest road length, such exponents are impossible, because they exceed `1/3` and `2/3`. This does not contradict their numbers, which are for networks without walking.

* The constants depend on `M` and `l`, and nothing is said about how. So one cannot let `M` or `l` go to infinity.
* There is no lower bound here. A draft in the same repository (`separating.tex`) proposes one of the matching order for the class of item 1, under the extra condition that there is a strictly favourable crossing on one fixed scale. It has no Lean proof, and we have not checked it.
