---
rg: 2
id: general-type-hyperbolic-actions-are-monotileable
kind: claim
title: A group with a general type action on a hyperbolic space is monotileable if its kernel on the limit set is
---
**Definitions.** A group G is *monotileable* if every finite subset of G lies in a finite set T such that G is a disjoint union of left translates cT. An action of G by isometries on a geodesic Gromov hyperbolic space X is of *general type* if G contains two loxodromic elements without a common fixed point in the boundary ∂X. The *limit set* Λ is the closure in ∂X of the set of fixed points of loxodromic elements. The space need not be proper, and nothing is assumed about point stabilizers.

**Statement.** Let G act by isometries on a geodesic hyperbolic space X, with an action of general type. Let K be the normal subgroup of the elements that fix every point of Λ. If K is monotileable, then G is monotileable. In particular this holds if K is trivial or finite.

**Consequences.**

- *Groups acting on trees.* Let a group act on a tree without inversions and minimally, with two hyperbolic elements without a common end. If the kernel of the action is monotileable, so is the group. (An element k that fixes every point of Λ preserves the axis of each hyperbolic element with both its ends, and it also fixes an end in Λ that branches off this axis, which exists since Λ is infinite. So k fixes the axis pointwise, and the tree is the union of these axes.) For example every amalgam A *_C B with C ≠ A and C ≠ B is monotileable as soon as C contains no nontrivial subgroup that is normal in both A and B. There is no condition on A and B. (If C has index 2 in both, then C is trivial and the group is infinite dihedral.)
- *Simple groups.* Every simple group that is such an amalgam is monotileable. This includes the finitely presented simple groups of Burger and Mozes (lattices in products of two trees), which are amalgams of two free groups over a common subgroup of finite index. MacManus and Mineh ([arXiv 2401.09545](https://arxiv.org/abs/2401.09545), Section 6) name these groups as an example of CAT(0) groups not known to be monotileable. Their own method also gives this case after a small change (remark by pal-scout): it uses the acylindrical action only through finitely many elements of the group, so one long element completes F to a tile whenever its two fixed points are moved off themselves by finitely many given elements; and in these groups no nontrivial element fixes an open set of ends of the first tree. Their Question 6.1, whether all CAT(0) groups are, stays open.
- *Acylindrically hyperbolic groups*: this is the theorem of MacManus and Mineh. For an acylindrical action K is finite, since it moves all points of one orbit by a bounded amount.

**Idea.** There are two cases, and both are known as a dichotomy for boundary actions. If some nontrivial element is trivial on an open part of the limit set, then conjugation by loxodromics makes elements of arbitrarily small support, and `micro-supported-groups-are-monotileable` applies. If not, there are two long loxodromics z_1, z_2 that every nontrivial element of FF⁻¹ turns into a different direction. Then F ∪ {z_1, z_2} is a tile: cover the group from the inside to the outside, and give each uncovered element the role z_1 or z_2, whichever leads away from the base point. MacManus and Mineh, after Akhmedov, used one long element in Cayley graphs with an acylindrical action. We take two because it makes the choice of centres simple; pal-scout pointed out that one is enough here as well.

**How many elements are needed?** If the kernel is trivial and no nontrivial element is trivial on an open part of the limit set, one extra element is enough. In a product of n such groups n extra elements are enough, and fewer are not always enough: `tile-cost-counts-the-factors`.

**Products of trees.** For groups acting with finite vertex stabilizers on finite products of trees see `groups-on-products-of-trees-are-monotileable`.

**Literature.** We found no earlier statement for amalgams or for lattices in products of trees (graph, arXiv listings, Zenodo, six web searches, 2026-12-16).
