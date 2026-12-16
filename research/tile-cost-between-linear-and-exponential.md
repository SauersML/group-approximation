---
rg: 2
id: tile-cost-between-linear-and-exponential
kind: claim
title: In the wreath product of Z/2 with a free group the cost of a tile grows faster than linearly and at most cubically
distinct_from:
  lamplighter-tiles-are-much-larger-than-balls: that is about balls in Z/2 wr Z, where no polynomial upper bound is known; this gives a finitely generated group with a polynomial bound from both sides.
---

For a group `G` let `f_G(m)` be the smallest `N` such that any `m` elements of `G` lie in a tile of `G` with at most `N` elements (`∞` if there is none, and `f_G(m) = |G|` if `m > |G|`).

**Sharper since 2026-12-16:** for `Z/2 ≀ F_2` the cost is quadratic, between `κ m^2` and `2m^2`, and statement 2 holds with `κ m^2` (`groups-with-hyperbolic-quotients-have-cheap-tiles`). Statement 1 is used there and elsewhere as it stands.

## Statement

1. **Extensions.** If `K` is a normal subgroup of `G`, then

       f_G(m) ≤ max { f_{G/K}(c) · f_K(m − c + 1) : 1 ≤ c ≤ m }.

   So if the cost is polynomial in `K` and in `G/K`, it is polynomial in `G`.
2. **A lower bound from codes.** Let `G` have an amenable normal subgroup that contains a copy of `(Z/2)^N` for every `N`. Then there is a constant `κ > 0` such that for all `m ≥ 2`

       f_G(m) ≥ κ m^e / log m,    e = 1/H(1/4) = 1.2326…,

   where `H(x) = −x log_2 x − (1−x) log_2 (1−x)`.
3. **A finitely generated example.** Let `G = Z/2 ≀ F_2`, the lamplighter group over the free group of rank 2. For all `m ≥ 2`

       κ m^{1.2326} / log m ≤ f_G(m) ≤ (m + 2)(m^2 − m + 2)/2.

So there are finitely generated groups whose cost lies between the linear cost `m + 2` of free groups of rank at least 2 and exponential cost. The lower bound in 2 also holds for `Z/2 ≀ Z`, where we know only an exponential upper bound.

**More examples of polynomial cost.** By 1, a direct product of `k` groups with cost at most `m + 2`, for instance of `k` free groups of rank at least 2, has cost at most `(m + 2)^k`.

**Idea.** For 1, tile the quotient first, and fold the parts of the set in different cosets on top of each other. For 2, take for the `m` elements all 0-1-words of length `N` with at most `N/4` ones. The centres of a tiling around them form a code in which words differ in more than half of the places, and there are at most `N + 1` such words, by Plotkin's bound. For 3, combine both with the cost `m + 2` of the free group of rank 2 and the quadratic cost of vector spaces.

**Questions.** Which exponents occur? Is there a group whose cost is neither bounded by a polynomial nor at least exponential?
