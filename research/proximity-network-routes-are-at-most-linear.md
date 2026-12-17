---
rg: 2
id: proximity-network-routes-are-at-most-linear
kind: claim
title: "In the Gabriel graph, its relatives and the Delaunay triangulation on random points, the shortest route is at most a constant times the distance, with exponential tails"
---

**In plain words.** Scatter towns at random over a plane and build roads by one of the usual rules for near towns. Then the shortest route between two places is at most a fixed multiple of their distance. A longer route is exponentially unlikely in the extra length.

**Statement.** Let `w` be a Poisson process of rate 1 in the plane, and let `G` be one of these networks on `w`: the Gabriel graph, the relative neighbourhood graph, the beta-skeletons with `1 <= beta <= 2`, every proximity graph with a template between the open disc with diameter `xy` and the lune of `x, y`, and the Delaunay triangulation. Let `D(y,z)` be the length of the shortest route between the points of `w` nearest to `y` and `z`. There are `K, C, c` such that for all `y, z` in the plane and all `t >= 1`

    P( D(y,z) > K(|y-z| + t) ) <= C exp(-c t) .

The same holds for other point processes in which far regions are independent, large empty squares are unlikely and points do not cluster; see the end of the proof.

**What was known.** That the mean length is at most linear: D. Aldous, [arXiv:0911.5296](https://arxiv.org/abs/0911.5296). For Delaunay, Voronoi and relative neighbourhood graphs C. Hirsch, D. Neuhäuser and V. Schmidt ([ESAIM Probab. Stat. 20 (2016)](https://www.numdam.org/item/10.1051/ps/2016012.pdf), Theorem 2.1) prove `|D_r - mu r| <= r^b` for every `b > 1/2`, outside an event of probability at most `c_1 exp(-r^(c_2))`. That is stronger for long routes. The bound here is written out because `planar-road-nets-fluctuate-at-most-by-cube-root` needs a rate linear in `t`, for all these networks. We claim no novelty for it.

**Status (2026-12-17).** Proved by an AI agent in `proximity-network-routes-are-at-most-linear-proof`. A second AI agent read it line by line and found it correct (report in `research-reviews/`); by the account of both a third agent found it correct too. No human expert has looked at it.
