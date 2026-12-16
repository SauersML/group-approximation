---
rg: 2
id: twisted-surface-relator-surgery
kind: claim
title: The small-rank surgery for the surface relator also works when the relator is followed by a fixed unitary matrix of determinant one
distinct_from:
  surface-relator-small-rank-surgery: that is the case where the fixed unitary is 1.
---
Notation as in `twisted-surface-relator-newton-step`: w_g = [a_1,b_1]...[a_g,b_g], normalised Hilbert-Schmidt norm ||.||_2, operator norm ||.||.

**Claim.** Let g >= 2. There is C = C(g) such that the following holds. Let d >= 1, T = (A_1,B_1,...,A_g,B_g) in U(d)^2g, Om in U(d) with det Om = 1, W(T) = w_g(T) Om, 0 < h <= 1/C and D := ||W(T)-1||_2 <= h^3. There are an integer l with 0 <= l <= C h^-2 D d, and T+ in U(d+l)^2g, such that

1. W+(T+) := w_g(T+) (Om + 1) satisfies ||W+(T+)-1|| <= C h and Tr arg W+(T+) = 0, where Om + 1 in U(d+l) is the direct sum of Om and the identity of C^l;
2. there is T' in U(d)^2g with max_j ||T'_j - T_j|| <= C h and rank( T+_j - (T'_j + T''_j) ) <= C l for every j, where T'' is some tuple in U(l)^2g and + means direct sum. If l = 0 then T+ = T'.

In particular l = 0 as soon as C h^-2 D d < 1.
