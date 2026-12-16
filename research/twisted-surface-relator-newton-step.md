---
rg: 2
id: twisted-surface-relator-newton-step
kind: claim
title: The Newton step for the surface relator also works when the relator is followed by a fixed unitary matrix of determinant one
distinct_from:
  surface-relator-newton-step: that is the case where the fixed unitary is 1; the version here is needed when a surface with boundary is glued to another group, whose representation is kept fixed.
---
**Setting.** Notation as in `surface-relator-newton-step`: g >= 1, w_g = [a_1,b_1]...[a_g,b_g], ||x|| is the operator norm, ||x||_2 the normalised Hilbert-Schmidt norm, and T in U(d)^2g has *gap k* if sum_j ||[T_j,x]||_2^2 >= k^2 ||x||_2^2 for every x in M_d with tr x = 0. In addition a unitary Om in U(d) with det Om = 1 is given, and

W(T) = w_g(T) Om.

The gap concerns T only; nothing is assumed about Om except det Om = 1.

**Claim.** There is a constant C = C(g) with the following property. Let 0 < k <= 1, let J >= 1 be an integer, and let 0 < h <= 1/C satisfy C J^2 h^(1/2) log(1/h)^2 <= k^4. Let d >= 1 and let T in U(d)^2g have gap k, with ||W(T)-1|| <= h and Tr arg W(T) = 0. Then there is T' in U(d)^2g with

1. max_j ||T'_j - T_j|| <= h^(1/2);
2. ||W(T')-1||_2 <= h^(J/2) and ||W(T')-1|| <= 4h;
3. Tr arg W(T') = 0, and T' has gap k/2.

The constant C does not depend on d or on Om.
