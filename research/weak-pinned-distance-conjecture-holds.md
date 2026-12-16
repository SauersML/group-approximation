---
rg: 2
id: weak-pinned-distance-conjecture-holds
kind: claim
title: "For every eps > 0 all but o(n) points of each set of n points in the plane have at least n^(1 - eps) different distances to the other points (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The weak pinned planar distance theorem*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-weak-pinned-planar-distance-theorem-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 1.2.

**Statement.** For a set `P` of `n` points in the plane and different `x, y` in `P` let `k(x, y)` be the number of points of `P` that have the same distance to `x` as `y`, with `y` included. For every fixed `s > 0` the share of ordered pairs `(x, y)` with `k(x, y) >= n^s` tends to 0 as `n -> ∞`, uniformly over all `P`. It follows that for every fixed `ε > 0` the share of points
`x` in `P` with fewer than `n^{1-ε}` different nonzero distances to the points of `P` tends to 0, uniformly over all `P`.

**The question it answers.** The weak pinned form of the distinct distance problem, asked by Erdős in 1957: does every large set of `n` points in the plane have a point with at least `n^{1-ε}` different distances? The best exponent before was any number below `(48 - 14e)/(55 - 16e) = 0.864137...` (Katz and Tardos, after Solymosi and Tóth and Tardos). For the distances of all pairs together Guth and
Katz proved the bound `n / log n` up to a constant.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** The stronger form with `n / √(log n)` distances from one point. A rate for the convergence to 0.
