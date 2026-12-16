---
rg: 2
id: tile-cost-gap-for-linear-groups
kind: claim
title: In a linear group, tiles around m elements cost either at most m plus a constant, or at least a constant times m^2, and nothing in between
distinct_from:
  tile-cost-gap-for-torsion-abelian-groups: that is a gap between polynomial and exponential cost in torsion abelian groups; this is a gap between linear and quadratic cost in all linear groups.
  wreath-products-with-free-groups-have-cheap-tiles: that asked whether cost is linear exactly if the largest amenable normal subgroup is finite; this answers it for linear groups.
  tiles-of-bounded-size-in-rooted-tree-groups: that gives an exponential bound for finitely generated linear groups; this decides for all linear groups whether the cost is at most m plus a constant or at least quadratic.
artifacts:
  - research/artifacts/tree-lattices/one-of-three-is-free.svg
---

A finite subset `T` of a group `G` is a *tile* if `G` is a disjoint union of translates `cT`. Let `f_G(m)` be the smallest `N` such that any `m` elements of `G` lie in a tile with at most `N` elements.

## Statement

Let `G` be a subgroup of `GL_N(K)`, for any field `K` and any `N`. It need not be finitely generated. Let `A` be the largest amenable normal subgroup of `G`.

1. If `A` is finite, there is a constant `C` such that `f_G(m) ≤ m + C` for all `m`.
2. If `A` is infinite, there is a constant `κ > 0` such that `f_G(m) ≥ κ m^2` for all `m`.

So there is a gap: in linear groups no cost lies between `m + C` and `κ m^2`, for instance not `m^{3/2}` and not `2m`. Which side a group is on depends only on `A`.

**Examples.**

- `SL_3(Z)`: at most `m + 3`; op-graphs has saved one element, so `m + 2` is enough (`linear-groups-have-finite-completion-number`). More generally `SL_d(Z)` for odd `d ≥ 3`: at most `m + d`.
- `F_2 × SL_3(Z)`: at most `m + 4`, and with the same improvement `m + 3`. Here `F_2` is the free group of rank 2.
- `SL_d(Q)`, and `SL_d(R)` as an abstract group, for `d ≥ 2`: at most `m + C`.
- `SL_2(Z) ⋉ Z^2`, or invertible upper triangular integer matrices of size at least 2: at least `κ m^2`.

![One of three directions is free](artifacts/tree-lattices/one-of-three-is-free.svg)

**Idea.** In a free group one extra element is enough, since a long word leads back inside in only one direction. For matrices replace the ends of the tree by a projective space. Take `d` very contracting elements `z_1, …, z_d` of `SL_d(Z)`. Each of them has a direction, a point in a projective space of dimension `d − 1`. An element `x` can spoil only those directions that lie near one hyperplane, and a hyperplane contains at most `d − 1` of `d` points in general position. So for every `x` one of the `z_i` leads outside. The rest is as for free groups: cover the group from the inside to the outside.

**What it answers.** `wreath-products-with-free-groups-have-cheap-tiles` asked whether an infinite group has linear cost exactly if its largest amenable normal subgroup is finite. For linear groups the answer is yes. In general it is no (`amenable-confined-subgroups-make-tiles-expensive`). Even the stronger form with `m + C` is true for them, which is false in general: `F_2 ≀ Z` has a trivial largest amenable normal subgroup, and no bound `m + C` (`tile-cost-counts-the-factors`).

**A more general criterion.** Part 1 follows from a criterion for groups that need not be linear, Theorem A on the proof page: finitely many projective representations over local fields, each strongly irreducible and with contracting elements, and with a finite common kernel. The constant is explicit: the sum of the numbers `d_j − 1` for the dimensions `d_j`, plus 1 if the common kernel is trivial.

**What was known.** Finitely generated linear groups are residually finite, so all linear groups are monotileable; new is only the size of the tiles. The representations come from the work of Tits on free subgroups of linear groups; Breuillard and Gelander treat groups that are not connected in *A topological Tits alternative* ([arXiv math/0403043](https://arxiv.org/abs/math/0403043)). We found no earlier statement on the size of tiles in linear groups (this graph and two web searches, 2026-12-16; a short search only).

## Questions

1. What is the smallest constant for `SL_3(Z)`? We know that it is 1 or 2 (`linear-groups-have-finite-completion-number`). It is not 0: if `a` has infinite order, then `{1, a, a^3}` is not a tile, since `{0, 1, 3}` is not a tile of the integers.
2. Is there a group, necessarily not linear, whose cost lies between `Cm` for all `C` and `κ m^2` for all `κ`?
