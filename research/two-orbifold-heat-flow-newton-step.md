---
rg: 2
id: two-orbifold-heat-flow-newton-step
kind: claim
title: For every closed hyperbolic 2-orbifold group, almost representations with a spectral gap are corrected by a heat flow on the hyperbolic plane, with constants free of the dimension
distinct_from:
  surface-relator-newton-step: that is the case of closed orientable surfaces, with one relator; here all closed 2-orbifolds are treated at once.
  polygon-reflections-newton-step: that is the case of right-angled polygons.
  twisted-surface-relator-newton-step: that is a surface equation with a fixed right-hand side.
---
**Idea.** The obstruction to correcting an almost representation of G lies in second cohomology with matrix coefficients. If G acts on the plane, Poincare duality turns the equation for the correction into the heat equation for matrix-valued functions on the vertices of a G-invariant triangulation. The heat flow contracts the operator norm and the 2-norm. This is why surfaces need a gap for commutators and mirrors a gap for anticommutators: duality twists by the orientation character.

**Setting.** G is a group acting faithfully, properly and cocompactly by isometries on the hyperbolic plane H^2 (a *closed hyperbolic 2-orbifold group*), and w: G -> {1,-1} is its orientation character. ||.|| is the operator norm and ||.||_2 the normalised Hilbert-Schmidt norm on M_d.

*Cut.* A cut of G is a properly embedded, piecewise geodesic line l in H^2 such that each translate gl is l or disjoint from l, and such that the stabiliser B of l is infinite and preserves both sides of l. An element of B that fixes l pointwise is 1. So B = <u> is infinite cyclic, or B = <s,s'> is infinite dihedral and u = ss'. Let S_B = {u} or {s,s'}. If w = 1, then B is cyclic, because an orientation-preserving involution in B would be a half-turn about a point of l, which exchanges the sides. By Bass-Serre theory G is an amalgam G_1 *_B G_2, or an HNN extension of G_1 with stable letter t, where B and tBt^-1 are subgroups of G_1. The *vertex groups* G_1, G_2 are stabilisers of components of the complement of the lines gl. They act properly and cocompactly on contractible surfaces with non-empty boundary, so they are fundamental groups of finite graphs of finite groups.

*Cut representation.* A cut representation (r,U) of G in M_d consists of a unitary representation r of the vertex group on C^d (in the amalgam case a pair r = (r_1,r_2) of representations of G_1, G_2 on C^d) and a unitary U in M_d. Let b_1, b_2 be the representations of B given by b_1 = r_1|B, b_2 = r_2|B in the amalgam case, and b_1(x) = r(txt^-1), b_2 = r|B in the HNN case. The *defects* are

def(r,U) = max_{x in S_B} ||U b_2(x) U^* - b_1(x)||, def_2(r,U) = max_{x in S_B} ||U b_2(x) U^* - b_1(x)||_2.

If def = 0, then r_1 and U r_2 U^*, respectively r and t -> U, define a representation of G. If w = 1 and def < 1, the *winding* is Tr( -i log( U b_2(u) U^* b_1(u)^* ) ).

*Double gap.* Fix finite symmetric generating sets of the vertex groups that contain S_B and, in the HNN case, t S_B t^-1. Let (S_j) be the unitaries r_1(g), U r_2(g) U^*, respectively r(g), U, and w_j the values of w at the corresponding elements of G. (r,U) has *double gap k* if for e = 1 and for e = w and all x in M_d

max_j ||S_j x - e_j x S_j||_2 >= k ||x - e(x)||_2, where e(x) = tr(x) 1 if e = 1, and e(x) = 0 if e = w is not 1.

**Claim.** Let G have a cut. For every integer J >= 1 there is C, depending only on G, l, J and the generating sets, such that the following holds. Let 0 < k <= 1, 0 < h <= 1/C, C h^(1/2) log(1/h)^2 <= k^4, d >= 1, and let (r,U) be a cut representation in M_d with double gap k and def(r,U) <= h, and with winding 0 if w = 1.

1. There is a cut representation (r',U') in M_d with max_j ||S'_j - S_j|| <= C k^-2 h log(1/h) <= h^(1/2), double gap k/2, def(r',U') <= C h, def_2(r',U') <= h^(J/2), and winding 0 if w = 1.
2. If moreover d <= 1/h, there is a representation of G on C^d whose generators are within C k^-2 h log(1/h) of the S_j in operator norm.
