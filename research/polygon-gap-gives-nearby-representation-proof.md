---
rg: 2
id: polygon-gap-gives-nearby-representation-proof
kind: route
title: Iterate rounding, gap repair and the Newton step for polygon reflections, with errors shrinking faster than the gap
target: polygon-gap-gives-nearby-representation
requires: [polygon-reflections-newton-step, polygon-reflections-rounding-step, polygon-reflections-gap-attachment, diagonal-projection-catches-almost-central-operators]
---
C >= 1 and c > 0 depend only on n; the c in (0) is chosen last. We may assume e_0 <= 1. Let K_* >= 2 be a power of 2 with K_* >= C/e_0^2, and K_j = 2^j K_*.

**Stage j.** Input: an n-tuple S of reflections in M_d with double gap k and def_2(S) <= h^40, where, with K = K_j,

(0) h <= c (k/K)^200.

Output: d+ >= d and an n-tuple S~ of reflections in M_{d+} with double gap at least c k^2 K^-6 and def_2(S~) <= h^120.

*(a) Rounding.* Let S' be as in `polygon-reflections-rounding-step`: def(S') <= C h and S'_j - S_j = a_j + b_j with ||a_j|| <= C h, ||b_j||_2 <= h^8. For a sign a = 1 or -1 and x in M_d let q = tr x if a = 1 and q = 0 if a = -1. Since q commutes with everything if a = 1, for ||x|| <= 1

(1) max_j ||S'_j x - a x S'_j||_2 >= k ||x - q||_2 - C h ||x - q||_2 - C h^8 >= (k/2) ||x - q||_2 - C h^8.

*(b1) Small dimension.* If d <= h^-12, then ||b_j|| <= d^(1/2) ||b_j||_2 <= h^2, so ||S'_j - S_j|| <= C h, and S' has double gap k/2 by (0). Put S'' = S' and go to (c).

*(b2) Large dimension.* Let d > h^-12, so d >= 2K. Let u = S'_1 S'_3, and let f be the projection onto the span of ceil(d/(2K)) members of an orthonormal basis of eigenvectors of u. So 1/(2K) <= tr f <= 1/K. On C^d + C^d consider the n unitaries S^_j = S'_j + (-S'_j) (direct sum), the projection f^ = f + f, and a self-adjoint x^ = [[x_1, y],[y^*, x_2]]. The blocks of [S^_j,x^] are [S'_j,x_1], -[S'_j,x_2] and S'_j y + y S'_j (up to adjoints). Let r = max_j ||[S^_j,x^]||_2. If ||x^|| <= 1, then (1) gives, with q_i = tr x_i,

||x_i - q_i||_2 <= C k^-1 (r + h^8) and ||y||_2 <= C k^-1 (r + h^8).

As |q_i| (tr f)^(1/2) <= ||x_i f||_2 + ||x_i - q_i||_2, we get

(2) ||x^||_2^2 <= C K k^-2 ( r^2 + ||x^ f^||_2^2 + h^16 ).

Let L and h_t be the operator and the family in `diagonal-projection-catches-almost-central-operators` for the unitaries S^_1,...,S^_n and f^ on C^{2d}. (There the letter h_t is unrelated to h.) With b = c k^2/K, (2) says <L x^, x^> >= b ||x^||_2^2 - h^16 for self-adjoint x^ with ||x^|| <= 1. This applies to x^ = h_t: by the Trotter formula e^{-tL} is a limit of products of maps x -> e^{-sf^} x e^{-sf^} and of averages of conjugations by unitaries, which preserve positivity and do not increase the operator norm, so 0 <= h_t <= 1. So Y(t) = ||h_t||_2^2 satisfies Y' <= -2bY + 2h^16, Y(0) = 1, and Y(t) <= e^{-2bt} + h^16/b. Take t = C b^-1 log K >= 1. By (0) the second term is much smaller than K^-2, so Y(t) is at most the constant of that claim times K^-2. Apply it with the orthonormal basis of C^d + C^d that consists of the full eigenbasis of u, from which f was chosen, in each copy. We get a projection e_1 + e_2 >= f + f, with e_1, e_2 commuting with u and (rank e_1 + rank e_2)/(2d) <= tr f + 2/K <= 3/K, such that for all self-adjoint x^

(3) max_j ||[S^_j,x^]||_2 + ||x^ (e_1+e_2)||_2 >= k_2 ||x^||_2, k_2 = c/(tK) >= c k^2 K^-3.

Let e be the projection onto the sum of the ranges of e_1, e_2, S'_3 e_1 S'_3 and S'_3 e_2 S'_3. As S'_3 u S'_3 = u^*, all four commute with u. So e commutes with u and with S'_3, hence with S'_1 = u S'_3. Its rank m satisfies d/(2K) <= m <= 12 d/K. With x^ = [[0,x],[x^*,0]], (3) gives (H) of `polygon-reflections-gap-attachment` for S', e and the sign -1, with constant c k_2. With x^ = x + 0, (3) gives (H) for the sign 1 and self-adjoint x; for general x apply this to the real and imaginary parts, noting that ||(x+x^*) e||_2 <= ||x e||_2 + ||e x||_2 and ||[S'_j,x^*]||_2 = ||[S'_j,x]||_2. So that claim applies to S', e and c k_2. We get S'' = (S')+ in dimension d + 24m, with def(S'') = def(S') <= C h and double gap at least c k_2 (m/d)^3 >= c k^2 K^-6. It differs from a direct sum of S' with another tuple in rank at most 6m.

*(c) Newton step.* In both cases S'' has double gap at least c k^2 K^-6 and def(S'') <= C h. By (0) the hypothesis of `polygon-reflections-newton-step` holds for S'' with J = 242 and C h in place of h. We obtain S~ within (Ch)^(1/2) of S'' in operator norm, with half the double gap and def_2(S~) <= (C h)^121 <= h^120.

*Size of the change.* In case (b1) the dimension does not change, and S~ is within C h^(1/2) of S in operator norm. In case (b2) the dimension grows by a factor at most 1 + 288/K_j, and S~ differs from a direct sum of S with another tuple by an operator of ||.||_2-norm at most C (h^(1/2) + K_j^(-1/2)).

**Iteration.** Let k_{j+1} = c k_j^2 K_j^-6 and h_{j+1} = h_j^3. Then log(1/k_j) <= 2^j B with B depending only on n, k_0, K_*, and log(1/h_j) = 3^j log(1/h_0). So h_0 can be chosen, depending only on n, k_0, K_* (and e_0), so small that (0) holds in every stage. Let D_0 = h_0^40. Starting with S we get tuples S^(j) in dimensions d_j with double gap k_j and def_2(S^(j)) <= h_j^40. All d_j are at most d prod_i (1 + 288/K_i) <= (1+e_0) d. As h_j -> 0, case (b1) holds in all stages with (1+e_0) d <= h_j^-12, that is for all j >= j_0. From then on the dimension is constant, = d', and S^(j+1) is within C h_j^(1/2) of S^(j) in operator norm. So S^(j) converges to a tuple S* of reflections in M_{d'} with def_2(S*) = 0.

Compressing to C^d, the total change in ||.||_2 normalised by d is at most C sum_j ( h_j^(1/2) + K_j^(-1/2) ) <= C h_0^(1/2) + C K_*^(-1/2) <= e_0, if C in the choice of K_* is large and h_0 is small. QED
