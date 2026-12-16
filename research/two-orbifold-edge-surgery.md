---
rg: 2
id: two-orbifold-edge-surgery
kind: claim
title: A cut representation of a 2-orbifold group with a small defect in the 2-norm gets a small defect in the operator norm after adding few dimensions, by shifting eigenvalues along a dense spectrum
distinct_from:
  surface-relator-small-rank-surgery: that rounds one generator of a surface group to finite order; here no generator is changed inside the vertex groups, and all closed 2-orbifolds with a cut are treated.
  polygon-reflections-rounding-step: that is the case of right-angled polygons.
---
Notation (cut representation (r,U), defects, winding) as in `two-orbifold-heat-flow-newton-step`.

**Claim.** Let G be a closed hyperbolic 2-orbifold group with a cut. There is C, depending only on G and the cut, such that the following holds for 0 < h <= 1/C. Let (r,U) be a cut representation in M_d with def_2(r,U) <= h^100.

1. If d <= h^-40, then def(r,U) <= h, and the winding is 0 if w = 1.
2. If d >= h^-40, there is a cut representation (r+,U+) in dimension d+ with d <= d+ <= (1+h^16) d such that def(r+,U+) <= C h, and the winding is 0 if w = 1. Here r+ = r + r'' is a direct sum (of representations of the vertex groups), and U+ = X (U + U'') with unitaries U'' and X, ||X - 1||_2 <= h^8.

**Idea.** The two representations of the cut subgroup B that should agree do so on most of the space. The small rest consists of a few eigenvalues that do not fit. Add a true representation of G in which u has eigenvalues everywhere on the circle, at distance h. A misfit eigenvalue can then be moved to any place by shifting a chain of eigenvalues by one step each, as in Hilbert's hotel. Shifting a full circle changes the winding by 2 pi.
