---
rg: 2
id: lamplighter-tiles-are-much-larger-than-balls
kind: claim
title: In the lamplighter group every tile around the ball of radius n is exponentially larger than the ball, as n grows
distinct_from:
  tiles-of-bounded-size-in-rooted-tree-groups: that bounds tiles from above by the number of elements; this compares tiles with balls and gives a lower bound from coding theory.
artifacts:
  - research/artifacts/tree-lattices/street-of-lamps.svg
---

Let `L = Z/2 ≀ Z` be the lamplighter group with the generators `t` (one step) and `a` (switch the lamp here). Let `B(n)` be the ball of radius `n`, and let `t(n)` be the smallest size of a finite set that contains `B(n)` and tiles `L` by translates.

## Statement

For all `n ≥ 1`

    |B(n)| ≤ (n+1)^2 φ^{n+3},              φ = 1.6180…, the golden ratio,
    2^{4n/5} / (n+6) ≤ t(n) ≤ (2n+1)(n+1) ρ^{2n+7},     ρ = 1.3247…, the real root of ρ^3 = ρ + 1.

Here `2^{4/5} = 1.7411…` and `ρ^2 = 1.7548…`. So `t(n)/|B(n)|` grows exponentially, at least like `1.076^n`, and the growth rate of `t(n)` is known up to one percent. (With these constants the lower bound passes the size of the ball only for `n` in the hundreds.)

![Six centres in a street of nine lamps](artifacts/tree-lattices/street-of-lamps.svg)

The lower bound holds already for packings: in a disjoint union of translates of `B(n)` the balls cover only an exponentially small part of the group.

**Contrast.** In a free group, with a free basis as generators, every ball is itself a tile (Akhmedov and Fulghesu, as cited by MacManus and Mineh, [arXiv 2401.09545](https://arxiv.org/abs/2401.09545)). In the lamplighter group balls do not even pack well.

**By-product.** In a vector space over the field with `p` elements any `m` vectors lie in a tile with at most `1 + (p−1)m(m−1)/2` elements. So there the price is at most quadratic, not exponential.

**Idea.** The centres of a tiling by a set that contains `B(n)` are far apart. Centres that differ only in the lamps of one interval form a code: 0-1-words any two of which differ in many places. Plotkin's bound says that such codes are small. In the other direction, a greedy choice of a linear code (Gilbert and Varshamov) gives a tile.

**Literature.** We found no earlier statement about packings or tilings by balls in the lamplighter group (this graph and one web search, 2026-12-16).

**The exact rate, given a conjecture on codes.** It is an old open question whether the greedy bound is optimal for long binary codes, that is, whether words of length `w` that differ pairwise in at least `τw` places, `τ < 1/2`, number at most `2^{w(1−H(τ)) + o(w)}`, where `H` is the binary entropy. If this holds for `τ = ρ^{−3} = 0.4302…`, then `t(n)^{1/n}` converges to `ρ^2` (remark of the referee; Step 5 of the proof).
