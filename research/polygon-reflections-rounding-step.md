---
rg: 2
id: polygon-reflections-rounding-step
kind: claim
title: Reflections that satisfy the polygon relations up to a small Hilbert-Schmidt error can be changed, in the same dimension, so that they satisfy them up to a small operator-norm error
distinct_from:
  surface-relator-small-rank-surgery: that is the analogous step for closed orientable surfaces, where extra dimensions are needed; for reflection groups of polygons none are needed.
---
Notation as in `polygon-reflections-newton-step`.

**Claim.** There is C = C(n) such that for 0 < h <= 1/C, d >= 1 and every n-tuple S of reflections in M_d with def_2(S) <= h^40 there is an n-tuple S' of reflections in M_d with

1. def(S') <= C h;
2. S'_j - S_j = a_j + b_j with ||a_j|| <= C h and ||b_j||_2 <= h^8 for every j.
