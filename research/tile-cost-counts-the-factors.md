---
rg: 2
id: tile-cost-counts-the-factors
kind: claim
title: In a product of n free groups, n extra elements turn every finite set into a tile, and fewer than n are not always enough
distinct_from:
  groups-with-hyperbolic-quotients-have-cheap-tiles: that is about one hyperbolic quotient and arbitrary kernels, up to constants; this is about several factors, and the count is exact.
  general-type-hyperbolic-actions-are-monotileable: that is the case of one factor; this gives the exact number for products, with a lower bound.
artifacts:
  - research/artifacts/tree-lattices/one-extra-element-is-too-thin.svg
---

A finite subset `T` of a group `G` is a *tile* if `G` is a disjoint union of translates `cT`. Let `f_G(m)` be the smallest `N` such that any `m` elements of `G` lie in a tile with at most `N` elements.

**In plain words.** Take a finite set in a product of `n` free groups of rank at least 2. Add `n` suitable elements, and copies of it fill the group without gaps and overlaps. With fewer than `n` extra elements this fails for some sets. So the sizes of tiles know the number of factors.

## Statement

Let `𝓗` be the class of all groups `H = Γ/K` of the following kind: `Γ` acts by isometries on a geodesic hyperbolic space with an action of general type, `K` is the subgroup of all elements that fix every point of the limit set, and no nontrivial element of `H` fixes every point of a nonempty open subset of the limit set. All acylindrically hyperbolic groups without nontrivial finite normal subgroups are in `𝓗`, for instance free groups of rank at least 2.

1. **(n are enough.)** Let `G = H_1 × … × H_n` with all `H_s` in `𝓗`. For every finite nonempty `F ⊂ G` there are `z_1, …, z_n` in `G` such that `F ∪ {z_1, …, z_n}` is a tile with `|F| + n` elements.
2. **(n are needed.)** Let `G` be any group with a normal subgroup that is the direct sum of subgroups `H_s`, `s ∈ S`. Suppose that conjugation by elements of `G` permutes the `H_s`, and that every `H_s` contains an element of infinite order.
   - If `S` has `n` elements, then `f_G(m) ≥ m + n` for all `m ≥ 4n^2 + n + 1`.
   - If `S` is infinite, then `f_G(m) ≥ m + m^{2/3}/4` for all large `m`.
3. **(Together.)** For `G` as in 1, `f_G(m) = m + n` for all `m ≥ 4n^2 + n + 1`. For the direct sum of infinitely many groups from `𝓗`, `m + m^{2/3}/4 ≤ f_G(m) ≤ 2m − 1` for all large `m`.
4. **(Arbitrary kernels.)** Let `K` be a normal subgroup of `G` such that `G/K` is a product of `n` groups from `𝓗`. Then `f_G(m) ≤ 2m^2 − m + n` for all `m ≥ 2`, whatever `K` is.

![One extra element is too thin to fill a square](artifacts/tree-lattices/one-extra-element-is-too-thin.svg)

## Consequences

- **Right-angled Artin groups.** Such a group is given by a finite graph: one generator for each vertex, and generators commute if they are joined. If the centre is trivial, `f(m) = m + n` for all large `m`, where `n` is the number of connected components of the complementary graph. If the centre is not trivial, `f(m) ≥ κ m^2` with some `κ > 0`, by `groups-with-hyperbolic-quotients-have-cheap-tiles`. So the cost is linear exactly if the centre is trivial.
- **An answer.** Let the *completion number* `k(G)` be the smallest `k` such that every nonempty finite `F ⊂ G` lies in a tile with at most `|F| + k` elements. For products of `n` groups from `𝓗` it is `n`. If `K` is a finite normal subgroup and `G/K` is such a product, it is `|K| + n − 1` (`completing-finite-sets-counts-direct-factors`). `small-tiles-without-invariant-random-tilings` asks whether, for infinite `G`, `k(G)` is finite exactly if the largest amenable normal subgroup of `G` is finite. The answer is no, also for finitely generated groups: in the wreath product `F_2 ≀ Z` this subgroup is trivial, and `k` is infinite by 2. The other direction is true, with one possible exception: a finite `k(G)` forces this subgroup to be finite, unless it is an infinite group of bounded exponent without infinite abelian subgroups (`wreath-products-with-free-groups-have-cheap-tiles`, part 4).
- **Linear is not one kind of growth.** For the direct sum of infinitely many free groups of rank at least 2 the cost is at most `2m − 1`, but not `m` plus a constant.

**Why n are enough.** Put copies of the tile from the inside to the outside. Each uncovered element `x` takes the role of one of the `z_i`, such that the rest of the copy lies further out. In each factor at most one `i` leads back inside. So with `n + 1` extra elements there is always a way out. With `n` there are places without one, but only where every factor spoils exactly one `i`. Such places are isolated, and there `x` can take the role of an element of `F`.

**Why n are needed.** For `n = 2` look at a large square, a product of one interval from each factor. Let `F` contain so many differences that two copies of `F` never start close together in one factor. Then each element of `F` covers at most one cell in each column, and one extra element, even if we do not know where it is, covers at most one cell in each row of a suitably shifted square. Together they are too thin to fill the square. For `n` factors take a cube, and one direction for `F` and for each extra element.

**What was known.** For one factor, part 1 is due to MacManus and Mineh for acylindrically hyperbolic groups ([arXiv 2401.09545](https://arxiv.org/abs/2401.09545)): one long element is enough. For the whole class `𝓗` see `general-type-hyperbolic-actions-are-monotileable`, where this is remarked. That products of monotileable groups are monotileable is due to Chou. We found no earlier statement on the number of extra elements in products, and no lower bound (this graph and two web searches, 2026-12-16; a short search only).

## Questions

1. Is `k(G)` finite for `SL_3(Z)`? This group has no infinite amenable normal subgroup and is not a product. *Answered since:* yes, `k` is 1, 2 or 3, and `k(G)` is finite for all linear groups whose largest amenable normal subgroup is finite, see `tile-cost-gap-for-linear-groups`. The exact value for `SL_3(Z)` is open.
2. How fast does `f_G(m) − m` grow for the direct sum of infinitely many free groups of rank 2? It lies between `m^{2/3}/4` and `m − 1`.
