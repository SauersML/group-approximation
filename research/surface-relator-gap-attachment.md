---
rg: 2
id: surface-relator-gap-attachment
kind: claim
title: A unitary tuple can be glued to a small expander block along a projection commuting with one generator, without changing the surface relator, and the glued tuple has a spectral gap whenever the projection sees all almost central operators
---
Notation as in `surface-relator-newton-step`: w_g = [a_1,b_1]...[a_g,b_g], T = (A_1,B_1,...,A_g,B_g) in U(d)^2g, W(T) = w_g(T), ||.|| the operator norm and ||.||_2 the normalised Hilbert-Schmidt norm.

**Claim.** Let g >= 2. There is a constant c = c(g) > 0 with the following property. Let T in U(d)^2g, let e be a projection of rank m >= 1 commuting with B_1, and let 0 < k <= 1 be such that for every self-adjoint x in M_d

(H) max_j ||[T_j,x]||_2 + ||x e||_2 >= k ||x||_2.

Then there are a homomorphism s from the surface group < a_1,b_1,...,a_g,b_g | w_g > to U(9m) and a tuple T+ in U(d+9m)^2g with

1. W(T+) = W(T) + 1 (direct sum);
2. T+_j = T_j + s_j for all generators except a_1, and A_1+ - (A_1 + s(a_1)) has rank at most 2m;
3. T+ has gap k_+ = c k (m/d)^3 in the sense of `surface-relator-newton-step`: sum_j ||[T+_j,x]||_2^2 >= k_+^2 ||x||_2^2 for every x in M_{d+9m} with tr x = 0.
