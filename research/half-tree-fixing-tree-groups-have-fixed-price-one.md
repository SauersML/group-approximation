---
rg: 2
id: half-tree-fixing-tree-groups-have-fixed-price-one
kind: claim
title: A countable group acting faithfully, minimally and of general type on a tree has fixed price one if a nontrivial element fixes a half-tree
distinct_from:
  micro-supported-groups-have-fixed-price-one: that is the general statement for groups of homeomorphisms; this verifies its hypothesis on the boundary of a tree from one single element.
  kun-thom-wreath-and-double-have-fixed-price-one: that treats one amalgam through its infinite vertex and edge groups; this is a criterion on the Bass--Serre action which needs no information on vertex groups.
---

Let `T` be a simplicial tree and `G` a countable group acting faithfully on `T` by automorphisms. Suppose the action
- is minimal: no proper nonempty subtree is `G`-invariant;
- is of general type: some two hyperbolic elements have disjoint pairs of ends in `∂T`.

A half-tree is one of the two components left after removing the interior of an edge. If some `g ≠ 1` in `G` fixes a
half-tree pointwise, then `G` has fixed price one.

**Contrapositive.** Suppose `G` acts faithfully on `T`, minimally and of general type, and `G` does not have fixed price
one, for example `beta_1^(2)(G) > 0` (Gaboriau's inequality, `fpbs-amen2-betti-cost-input`). Then every nontrivial element of `G` moves a vertex in every half-tree. An
element that is trivial on a nonempty open set of ends fixes a half-tree (the part "Contrapositive" of the route), so the boundary action
`G ↷ ∂T` is topologically free.

**Case of amalgams.** Let `A` and `B` be countable and `G = A *_C B` with `[A:C] ≥ 3` and `[B:C] ≥ 2`, and suppose `C` contains no nontrivial normal
subgroup of `G`. If some nontrivial element of `G` fixes a half-tree of the Bass--Serre tree, then `G` has fixed price
one.

Route: `half-tree-fixing-tree-groups-proof`.
