---
rg: 2
id: twisted-surface-gap-gives-nearby-solution-proof
kind: route
title: Iterate surgery, gap repair and the Newton step, with errors shrinking faster than the gap
target: twisted-surface-gap-gives-nearby-solution
requires: [twisted-surface-relator-newton-step, twisted-surface-relator-surgery, diagonal-projection-catches-almost-central-operators, surface-relator-gap-attachment]
---
This is the proof of `surface-relator-gap-gives-nearby-representation`, written out again with the fixed factor. For d* >= d write Om* for the direct sum of Om and the identity of C^{d*-d}; it has determinant 1. For T in U(d*)^2g put W(T) = w_g(T) Om*. (d* is determined by T.) All dimensions below are at least the original d, and when the dimension grows, Om* is replaced by its direct sum with an identity matrix.

C >= 1 and c > 0 are constants depending only on g; the c in condition (0) is chosen last. We may assume e_0 <= 1. Put P = 12 and J = 74. Let K_* >= 2 be a power of 2, K_* >= C/e_0^2, and K_j = 2^j K_*.

**Stage j.** Input: T in U(d)^2g with gap k and ||W(T)-1||_2 <= h^P, where, with K = K_j,

(0) h <= c (k/K)^200.

Output: d+ >= d and T~ in U(d+)^2g with gap k~ >= c k^2 K^-6 and ||W(T~)-1||_2 <= h^{3P}.

*(a) Surgery.* Apply `twisted-surface-relator-surgery` with this h and D = ||W(T)-1||_2 <= h^12 <= h^3. We get l <= C h^10 d, T' in U(d)^2g within C h of T in operator norm, and T_1 in U(d+l)^2g with ||W(T_1)-1|| <= C h, Tr arg W(T_1) = 0, which differs from T' + T'' in rank at most C l. By (0), T' has gap k/2. If l = 0, then T_1 = T' has gap k/2; put T_2 = T_1 and go to (c).

*(b) Gap repair, if l >= 1.* Now d >= c h^-10 >= 2K. Let d_1 = d + l <= 2d, H = C^d. Let x in M_{d_1} be self-adjoint, ||x|| <= 1, r = max_i ||[T_{1,i},x]||_2. As T_1 - (T'+T'') has rank at most C l, ||[T'+T'',x]||_2 <= r + C (l/d)^(1/2). The H-block of [T'_i + T''_i, x] is [T'_i, x_H], so the gap of T' gives a number q with ||x_H - q||_2 <= C k^-1 (r + (l/d)^(1/2)); the other blocks of x have rank at most 2l. Hence

||x - q||_2 <= C k^-1 ( r + (l/d)^(1/2) ).

Let (xi_i) be an orthonormal basis of eigenvectors of the b_1-component B of T_1, and f the projection onto the span of ceil(d_1/(2K)) of them; since d_1 >= 2K, 1/(2K) <= tr f <= 1/K. Then |q| (tr f)^(1/2) <= ||x f||_2 + ||x-q||_2, so

(1) ||x||_2^2 <= C K k^-2 ( r^2 + ||x f||_2^2 + l/d ).

Let L and h_t be as in `diagonal-projection-catches-almost-central-operators` for the 2g unitaries T_{1,i} and f. With a = c k^2/K, (1) says <L x, x> >= a ||x||_2^2 - l/d for self-adjoint x with ||x|| <= 1. This applies to x = h_t, as 0 <= h_t <= 1. So y(t) = ||h_t||_2^2 satisfies y' = -2 <L h_t, h_t> <= -2 a y + 2 l/d and y(0) = 1, whence

y(t) <= e^{-2at} + l/(a d).

Take t = C a^-1 log K >= 1. By (0), l/(ad) <= C h^10 K k^-2 is much smaller than K^-2, so y(t) is at most the constant of that lemma times K^-2. The lemma gives a projection e >= f commuting with B, with tr e <= 3/K, satisfying (H) of `surface-relator-gap-attachment` for T_1 with constant c/(tK) >= c k^2 K^-3. That claim gives T_2 = (T_1)+ in dimension d_1 + 9m, m = rank e, d_1/(2K) <= m <= 3 d_1/K. It has gap at least c k^2 K^-3 (2K)^-3 >= c k^2 K^-6. Since w_g(T_2) = w_g(T_1) + 1 (direct sum), W(T_2) = W(T_1) + 1. And it differs from a direct sum of T_1 with another tuple in rank at most 2m.

*(c) Newton step.* In both cases T_2 has gap k_2 >= c k^2 K^-6, ||W(T_2)-1|| <= C h, Tr arg W(T_2) = 0. By (0) the hypothesis of `twisted-surface-relator-newton-step` holds for k_2, J = 74 and C h in place of h. We get T~ within (C h)^(1/2) of T_2 in operator norm, with gap k_2/2 and ||W(T~)-1||_2 <= (C h)^37 <= h^36 = h^{3P}, since h is small.

*Size of the change.* In stage j the dimension grows by a factor at most (1 + C h^10)(1 + 27/K_j). And T~ differs from the direct sum of T with some tuple by an element of operator norm at most C h^(1/2) plus an element of rank at most C d (h^10 + 1/K_j). If l = 0 the dimension does not change and only the operator-norm part occurs.

**Iteration.** Let k_{j+1} = c k_j^2 K_j^-6 and h_{j+1} = h_j^3, where h_0 is to be chosen. Then log(1/k_j) <= 2^j B with B depending only on k_0, K_* and g, because log(1/k_{j+1}) = 2 log(1/k_j) + 6 log K_* + 6 j log 2 + log(1/c) and sum_j 2^-j (1 + j) is finite. Since log(1/h_j) = 3^j log(1/h_0), one can choose h_0, depending only on k_0, K_* and g, so small that (0) holds for (h_j,k_j,K_j) at every stage j >= 0. Put D_0 = h_0^P. Starting from T_(0) = T we get T_(j) in U(d_j)^2g with gap k_j and ||W(T_(j))-1||_2 <= h_j^P for all j.

The dimensions satisfy d_j <= d prod_i (1 + C h_i^10)(1 + 27/K_i) <= d (1 + C/K_*) <= (1+e_0) d. They are bounded non-decreasing integers, hence constant, = d', for j >= j_0. From then on l = 0 in every stage (otherwise the dimension would grow), and T_(j+1) is within C h_j^(1/2) of T_(j) in operator norm. So T_(j) converges to some R in U(d')^2g, with W(R) = w_g(R) Om* = 1.

Let p_j be the projection of C^{d_j} onto C^d and norms be normalised by d. Compressing to C^{d_j} and then to C^d,

|| p_{j+1} T_(j+1) p_{j+1} - p_j T_(j) p_j ||_2 <= C h_j^(1/2) + C ( h_j^10 + 1/K_j )^(1/2).

The sum over j is at most C K_*^(-1/2) + C h_0^(1/2) <= e_0, if C in the choice of K_* is large enough and h_0 is small. So R has the required properties. QED
