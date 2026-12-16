---
rg: 2
id: polygon-reflections-gap-attachment
kind: claim
title: A small representation of a polygon Coxeter group can be attached to a tuple of reflections so that all commutator defects are unchanged and a spectral gap appears
distinct_from:
  surface-relator-gap-attachment: that is the analogous statement for the relator of a closed orientable surface, with a rotation in one free generator; here the rotation conjugates one mirror and two copies of the new block with opposite signs are needed.
---
Notation as in `polygon-reflections-newton-step`; n >= 5.

**Claim.** There is c = c(n) > 0 with the following property. Let S be an n-tuple of reflections in M_d, let e be a projection of rank m >= 1 that commutes with S_1 and S_3, and let 0 < k <= 1 be such that for both signs a = 1 and a = -1 and all x in M_d

(H) max_j ||S_j x - a x S_j||_2 + ||e x||_2 + ||x e||_2 >= k ||x||_2.

Then there are a representation of W_n by reflections s_1,...,s_n in M_{24m} and an n-tuple S+ of reflections in M_{d+24m} with

1. S+_j = S_j + s_j (direct sum) for all j except j = 2, and S+_2 - (S_2 + s_2) has rank at most 6m;
2. [S+_j,S+_{j+1}] is unitarily equivalent to the direct sum of [S_j,S_{j+1}] and 0, for all j modulo n; so def(S+) = def(S) and def_2(S+) <= def_2(S);
3. S+ has double gap c k (m/d)^3.
