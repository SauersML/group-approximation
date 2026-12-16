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

## Linear or at least quadratic?

By 4, an infinite amenable normal subgroup makes tiles expensive, at least quadratic, with one possible exception: groups `A` that contain an infinite finitely generated group in which all orders are bounded. We do not know an amenable group of this kind. Whether one exists is a known open question (Sapir, *Some group theory problems*, [arXiv 0704.2899](https://arxiv.org/abs/0704.2899)). In particular, apart from this exception every infinite amenable group has at least quadratic cost.

Now let the largest amenable normal subgroup be finite. In all such groups for which we know the growth of the cost, it is linear: the groups in `𝓗`, their direct products and sums, and the wreath products above. The same holds for all linear groups whose largest amenable normal subgroup is finite, for instance `SL_3(Z)`: `tile-cost-gap-for-linear-groups`. In `small-tiles-without-invariant-random-tilings` it was asked whether a bound `m + C` holds exactly if the largest amenable normal subgroup is finite. This is false (`tile-cost-counts-the-factors`). The following question with `Cm` in place of `m + C` survives all examples.

**Question.** Let `G` be an infinite group. Is `f_G(m) ≤ Cm` for some constant `C` exactly if the largest amenable normal subgroup of `G` is finite?

One half is known by 4, apart from the exception: linear cost forces this subgroup to be finite. The other half is open. A yes would show that every group without infinite amenable normal subgroups is monotileable. For linear groups the answer is yes: `tile-cost-gap-for-linear-groups`. So a counterexample cannot be a linear group.

**What was known.** Extensions of monotileable groups by monotileable groups are monotileable (Chou), so `F_2 ≀ L` was known to be monotileable if `L` is. We found no earlier statement for arbitrary `L` (this graph and two web searches, 2026-12-16; a short search only).
