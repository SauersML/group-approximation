---
rg: 2
id: distinct-distances-conjecture-from-dimension-3
kind: claim
title: "For each d >= 3 every set of n >= 2 points in R^d has at least c_d n^(2/d) different distances, where c_d > 0 depends only on d (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The higher-dimensional Erdős distinct-distances conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-higher-dimensional-Erdos-distinct-distances-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** For every integer `d >= 3` there is a constant `c_d > 0` such that for every set `P` of `n >= 2` points in `R^d` the set of all distances `|p - q|`, `p ≠ q` in `P`, has at least `c_d n^{2/d}` elements. The power `2/d` is best possible: take the grid `{1, ..., t}^d`.

**The question it answers.** The higher-dimensional case of a problem of Erdős from 1946. In the plane Guth and Katz proved the bound `n / log n` up to a constant; in dimension three `n^{2/3 - o(1)}` was known (Tidor, Yu and Zakharov).

**What it gives us.** For finite groups of isometries: let a finite group `G` act on `R^d`, `d >= 3`, by isometries, and let `P` be an orbit with `n >= 2` points. Then the stabilizer of a point `p` of `P` has at least `c_d n^{2/d}` orbits on the other points of `P`. Proof: the distance to `p` is constant on each of these orbits, and every distance in `P` is a distance to `p`, since `G` is
transitive on `P`.

**What it leaves open.** The plane, which the theorem does not treat; there the square grid has only `O(n / (log n)^{1/2})` distances. The values of `c_d`.
