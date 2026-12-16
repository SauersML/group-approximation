---
rg: 2
id: wreath-products-with-free-groups-have-cheap-tiles
kind: claim
title: For every group L, any m elements of the wreath product F_2 wr L lie in a tile with at most 2m elements
distinct_from:
  tile-cost-counts-the-factors: that is about direct products and sums; here an arbitrary group L permutes the factors, and nothing is assumed about L.
  groups-with-hyperbolic-quotients-have-cheap-tiles: that needs a hyperbolic quotient; here the quotient L is arbitrary and the kernel is a sum of free groups.
artifacts:
  - research/artifacts/tree-lattices/two-windows-share-a-place.svg
---

A finite subset `T` of a group `G` is a *tile* if `G` is a disjoint union of translates `cT`. Let `f_G(m)` be the smallest `N` such that any `m` elements of `G` lie in a tile with at most `N` elements. A group is *monotileable* if every finite subset lies in a tile.

> **What part 4 below proves.** If the largest amenable normal subgroup `A` of `G` is infinite, the cost is at least `κ m^2`, with one possible exception: `A` has bounded exponent (there is `n` with `x^n = 1` for all `x ∈ A`), has only finite abelian subgroups, and is not locally finite. We know no such group. If one exists, there is also an infinite, finitely generated, simple, amenable group of bounded exponent.
>
> **Is the cost linear if `A` is finite?** This page asked so. The answer is no (`amenable-confined-subgroups-make-tiles-expensive`). It is yes for `F_2 ≀ L`, for linear groups and for others. The question that is open now is about C*-simple groups; it is in the box of `how-large-must-a-tile-be`.

The wreath product `H ≀ L` is the semidirect product `N ⋊ L`, where `N` is the direct sum of copies of `H`, one for each element of `L`, and `L` permutes the copies by left multiplication. `F_2` is the free group of rank 2, and `𝓗` is the class of groups defined in `tile-cost-counts-the-factors`. It contains all acylindrically hyperbolic groups without nontrivial finite normal subgroups, for instance `F_2`.

## Statement

Let `H` be in `𝓗`, for instance `H = F_2`.

1. **(No condition on L.)** For every group `L` the group `H ≀ L` is monotileable, and `f(m) ≤ 2m` for all `m`.
2. **(Finite L.)** If `L` is finite, then `f(m) = m + |L|` for all `m ≥ 4|L|^2 + |L| + 1`. So the sizes of tiles know the order of `L`.
3. **(Infinite L.)** If `L` is infinite, then `m + m^{2/3}/4 ≤ f(m) ≤ 2m` for all large `m`.
4. **(The other side.)** Let `A` be an infinite amenable normal subgroup of a group `G`. Suppose that `A` contains an infinite abelian subgroup, or elements of infinite or of arbitrarily large finite order. Then there is `κ > 0` with `f_G(m) ≥ κ m^2` for all `m`.

![Two windows share a place](artifacts/tree-lattices/two-windows-share-a-place.svg)

**Why 1 is a surprise.** Whether every group is monotileable is an open question of Chou and Weiss (`every-group-is-monotileable`). The wreath product `F_2 ≀ L` maps onto `L` and contains `L`. Still it has small tiles, even if we know nothing about tiles in `L`. The free groups do all the work, and `L` only moves them around.

**Idea of 1.** Think of an element of `H ≀ L` as a place in `L` together with an element of `H` at every place, almost all of them trivial. Choose a finite window of places. The extra elements of the tile are long at all places of the window, in different directions. If two copies of the tile stand at different places of `L`, their windows are shifted against each other. Choose the window such that shifted windows still share a place whenever the two copies could meet. At this place the two copies use different directions, so they do not collide.

## Tiles do not see soficity

Not every group is sofic (OpenAI 2026, `openai-leavitt-unit-nonsofic`). If `L` is a countable group that is not sofic, then `L * Z` is not sofic either, since it contains `L`. But any `m` elements of `L * Z` lie in a tile with at most `m + 1` elements, by the theorem of MacManus and Mineh. That `L * Z` is monotileable goes back to Chou. The groups `F_2 ≀ L` are further examples, with `2m` elements.

## Remarks on part 4

- `small-tiles-without-invariant-random-tilings` asked first whether a bound `m + C` holds exactly if the largest amenable normal subgroup is finite. This is false: `F_2 ≀ Z` (`tile-cost-counts-the-factors`) and Thompson's group `T` (`completing-finite-sets-counts-direct-factors`) have no nontrivial amenable normal subgroup and no such bound. For linear groups it is true (`tile-cost-gap-for-linear-groups`).
- Whether amenable groups of bounded exponent are always locally finite is asked in Sapir, *Some group theory problems* ([arXiv 0704.2899](https://arxiv.org/abs/0704.2899)). If they are, the exception in the box does not occur.
- In particular, apart from this exception every infinite amenable group has at least quadratic cost.

**In Lean.** For `H = F_2`, part 1 and the upper bound of part 2 are proved in Lean 4 with Mathlib, without assumptions: `wreathProductsHaveCheapTiles`, `wreathProductsAreMonotileable` and `finiteTopCostsAtMostItsOrder` in [`GroupApproximation/Tiles/Answer.lean`](../GroupApproximation/Tiles/Answer.lean). The upper bound `f(m) ≤ m + |L|` is proved there for all `m ≥ 1`. A fourth theorem, `existsNonsoficWithCheapTiles`, gives a group that is not sofic in which any `m ≥ 1` elements lie in a tile with at most `2m` elements; it is `F_2 ≀ G` for a group `G` that is not sofic. The definitions are in `Statement.lean` in the same folder. The other groups `H`, the lower bounds in parts 2 and 3, and part 4 are not in Lean.

**What was known.** Extensions of monotileable groups by monotileable groups are monotileable (Chou), so `F_2 ≀ L` was known to be monotileable if `L` is. We found no earlier statement for arbitrary `L` (this graph and two web searches, 2026-12-16; a short search only).
