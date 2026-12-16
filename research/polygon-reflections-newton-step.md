---
rg: 2
id: polygon-reflections-newton-step
kind: claim
title: Reflections with a spectral gap that almost satisfy the polygon commutation relations can be corrected superpolynomially well by a small change, with constants free of the dimension
distinct_from:
  surface-relator-newton-step: that is the analogous step for the single relator of a closed orientable surface; here the group is a reflection group and the relevant gap concerns anticommutators.
---
**Setting.** n >= 5 is fixed and indices are modulo n. A *reflection* is a self-adjoint unitary matrix. For an n-tuple S = (S_1,...,S_n) of reflections in M_d let

def(S) = max_i ||[S_i,S_{i+1}]|| (operator norm), def_2(S) = max_i ||[S_i,S_{i+1}]||_2 (normalised Hilbert-Schmidt norm).

So def(S) = 0 exactly if S defines a representation of the right-angled Coxeter group W_n of the n-cycle. Say that S has *double gap k* if for all x in M_d

max_j ||[S_j,x]||_2 >= k ||x - tr x||_2 and max_j ||S_j x + x S_j||_2 >= k ||x||_2.

**Claim.** For every integer J >= 1 there is C = C(n,J) such that the following holds. Let 0 < k <= 1 and 0 < h <= 1/C with C h^(1/2) log(1/h)^2 <= k^4, let d >= 1 and let S be an n-tuple of reflections in M_d with double gap k and def(S) <= h. Then there is an n-tuple S' of reflections in M_d with

1. max_j ||S'_j - S_j|| <= h^(1/2), and S' has double gap k/2;
2. def_2(S') <= h^(J/2) and def(S') <= C h.
