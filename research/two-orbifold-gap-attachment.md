---
rg: 2
id: two-orbifold-gap-attachment
kind: claim
title: Bending a cut representation of a 2-orbifold group along the cut into a gapped representation creates a dimension-free spectral gap without changing the defect
distinct_from:
  surface-relator-gap-attachment: that is the case of a non-separating curve on an orientable surface.
  polygon-reflections-gap-attachment: that is the case of right-angled polygons.
---
Notation as in `two-orbifold-heat-flow-newton-step`; the vertex groups are named so that G_1 is not virtually cyclic, and the generating sets are those of `two-orbifold-representations-with-gap-and-given-edge` (enlarged by S_B, and by t S_B t^-1 in the HNN case). For a cut representation (r,U), let (S_j) be its list of unitaries, w_j the values of w, and let b be the restriction to B of the representation of G_1 (so b = b_1 in the amalgam case and b = b_2 = r|B in the HNN case). The letter a stands for 1 or w, with values a_j.

**Claim.** Let G be a closed hyperbolic 2-orbifold group with a cut. There are an integer n and a constant c > 0, depending only on G and the cut, such that the following holds. Let (r,U) be a cut representation in M_d, b~ a representation of B on C^d with ||b~(x) - b(x)|| <= z for x in S_B, e a projection of rank m >= 1 that commutes with b~(B), and 0 < k <= 1 such that for both a and all x in M_d

(H) max_j ||S_j x - a_j x S_j||_2 + ||e x||_2 + ||x e||_2 >= k ||x||_2.

Then there is a cut representation (r+,U+) in dimension d + nm such that

1. def(r+,U+) <= def(r,U) + 2z and def_2(r+,U+) <= def_2(r,U) + 2z; if z = 0 and w = 1, the winding is the same as that of (r,U) whenever def(r,U) < 1;
2. r+ is the direct sum of r and another representation, and U+ differs from a direct sum U + U'' by an operator of rank at most 2m;
3. (r+,U+) has double gap c k (m/d)^3.
