---
rg: 2
id: surface-relator-newton-step
kind: claim
title: For unitary tuples with a spectral gap, a surface relator that is close to 1 in operator norm can be made superpolynomially close to 1 in Hilbert-Schmidt norm by an operator-norm small change, with constants free of the dimension
---
**Setting.** Fix g >= 1 and the word w_g = [a_1,b_1]...[a_g,b_g], with [a,b] = a b a^-1 b^-1. Norms on M_d: ||x|| is the operator norm and ||x||_2 = tr(x*x)^(1/2) with tr the normalised trace. For T = (T_1,...,T_2g) = (A_1,B_1,...,A_g,B_g) in U(d)^2g put W(T) = w_g(T). Say that T has *gap k* if sum_j ||[T_j,x]||_2^2 >= k^2 ||x||_2^2 for every x in M_d with tr x = 0. For a unitary W with ||W-1|| < 1 let arg W be the self-adjoint logarithm, W = exp(i arg W).

**Claim.** There is a constant C = C(g) with the following property. Let 0 < k <= 1, let J >= 1 be an integer, and let 0 < h <= 1/C satisfy C J^2 h^(1/2) log(1/h)^2 <= k^4. Let d >= 1 and let T in U(d)^2g have gap k, with ||W(T)-1|| <= h and Tr arg W(T) = 0. Then there is T' in U(d)^2g with

1. max_j ||T'_j - T_j|| <= h^(1/2);
2. ||W(T')-1||_2 <= h^(J/2) and ||W(T')-1|| <= 4h;
3. Tr arg W(T') = 0, and T' has gap k/2.

The point is that C and the exponents do not depend on d. The proof works because every generator occurs in w_g exactly twice, with opposite signs, so the linearised problem is governed by the generator of a trace-preserving Markov semigroup, which contracts the operator norm.
