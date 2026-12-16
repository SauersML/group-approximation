---
rg: 2
id: two-orbifold-gap-gives-nearby-representation-proof
kind: route
title: Iterate surgery, gap repair and the heat-flow correction, with errors shrinking faster than the gap
target: two-orbifold-gap-gives-nearby-representation
requires: [two-orbifold-heat-flow-newton-step, two-orbifold-edge-surgery, two-orbifold-gap-attachment, diagonal-projection-catches-almost-central-operators]
---
C >= 1 and c > 0 depend only on G and the cut; the c in (0) is chosen last. The generating sets are those of `two-orbifold-gap-attachment`; G_1 is a vertex group that is not virtually cyclic. Let K_* >= 2 be a power of 2 with K_* >= C/e_0^2, and K_j = 2^j K_*. The letter a stands for the characters 1 and w.

**Stage j.** Input: a cut representation (r,U) in M_d with double gap k and def_2 <= h^100, where, with K = K_j,

(0) h <= c (k/K)^200.

Output: a cut representation in M_{d~}, d~ >= d, with double gap at least c k^2K^-6 and def_2 <= h^300.

*(a) Surgery.* If d <= h^-40, then by `two-orbifold-edge-surgery` (r,U) itself has def <= h and, if w = 1, winding 0. Go to (c) with (r,U).

Let d > h^-40. That claim gives (r+,U+) in dimension d+ <= (1+h^16)d with def <= C h, winding 0 if w = 1, whose unitaries are S_j+ = (S_j + S_j'') + q_j with ||q_j||_2 <= C h^8.

*(b) Gap repair.* Let b+ be the restriction to B of the representation of G_1 in r+, and let f be the projection onto the span of ceil(d+/(2K)) members of an orthonormal basis of eigenvectors of b+(u). As d+ >= 2K, 1/(2K) <= tr f <= 1/K. If w is not 1, consider on C^{d+} + C^{d+} the unitaries S^_j = S_j+ + w_jS_j+ and f^ = f + f. If w = 1, take S^_j = S_j+ and f^ = f on C^{d+}; the following is then the same with one block. Let x^ = [[x_1,y],[y^*,x_2]] be self-adjoint with ||x^|| <= 1 and d_0 = max_j ||[S^_j,x^]||_2. Up to signs and adjoints the blocks of [S^_j,x^] are S_j+x_i - x_iS_j+ and S_j+y - w_jyS_j+. Compressing to C^d and using the double gap of (r,U), we see that the C^d-block of x_i is within C k^-1(d_0 + h^8) of a scalar, and that of y within the same distance of 0. The other blocks have 2-norm at most C h^8, because d+ - d <= h^16 d. So ||x_i - l_i||_2 <= C k^-1(d_0+h^8) with scalars l_i, and ||y||_2 <= C k^-1(d_0 + h^8). As |l_i|(tr f)^(1/2) <= ||x_if||_2 + ||x_i-l_i||_2,

(1) ||x^||_2^2 <= C K k^-2 ( d_0^2 + ||x^f^||_2^2 + h^16 ).

Let L and h_t be the operator and the family in `diagonal-projection-catches-almost-central-operators` for the S^_j and f^. With g = c k^2/K, (1) gives <Lx^,x^> >= g||x^||_2^2 - h^16 for self-adjoint x^ with ||x^|| <= 1. This applies to x^ = h_t, since 0 <= h_t <= 1. So Y(t) = ||h_t||_2^2 satisfies Y' <= -2gY + 2h^16, Y(0) = 1, and Y(t) <= e^{-2gt} + h^16/g. Take t = C g^-1 log K >= 1. By (0), Y(t) is at most the constant of that claim times K^-2. Apply it with the eigenbasis of b+(u) in both copies. We get projections e_1, e_2 >= f commuting with b+(u), of ranks at most 6d+/K, such that for all self-adjoint x^, with e_1+e_2 the projection e_1 on the first copy and e_2 on the second (only e_1 if w = 1),

(2) max_j ||[S^_j,x^]||_2 + ||x^(e_1+e_2)||_2 >= k_2||x^||_2, k_2 = c/(tK) >= c k^2K^-3.

Let e be the projection onto the sum of the ranges of e_1 and e_2 and, if B is dihedral, of b+(s)e_1b+(s) and b+(s)e_2b+(s). As b+(s) conjugates b+(u) to its inverse, e commutes with b+(B). Its rank m satisfies d+/(2K) <= m <= 24d+/K. With x^ = [[0,x],[x^*,0]] and x^ = x + 0 (first for self-adjoint x, then for all x by taking real and imaginary parts), (2) gives (H) of `two-orbifold-gap-attachment` for (r+,U+), e, both a, and the constant c k_2. That claim, with b~ = b+ and z = 0, gives a cut representation of dimension d+ + nm with def <= C h, winding 0 if w = 1, and double gap at least c k_2(m/d+)^3 >= c k^2K^-6. Its unitaries differ from those of a direct sum by operators of rank at most C m.

*(c) Correction.* In both cases we have a cut representation with def <= C h, winding 0 if w = 1, and double gap k_3 >= c k^2K^-6. By (0) the hypotheses of `two-orbifold-heat-flow-newton-step` hold with J = 602, k_3 and C h in place of h. Part 1 gives a cut representation with double gap k_3/2 and def_2 <= (C h)^301 <= h^300, whose unitaries are within (C h)^(1/2) of the previous ones in operator norm.

*Size of the change.* If d <= h^-40 the dimension stays the same, and the unitaries change by at most C h^(1/2) in operator norm. If d > h^-40 the dimension grows by a factor at most (1 + h^16)(1 + C/K_j), and the new unitaries differ from direct sums S_j + S_j'' by operators of 2-norm at most C(h^(1/2) + K_j^(-1/2)).

**Iteration.** Let k_{j+1} = c k_j^2K_j^-6 and h_{j+1} = h_j^3. Then log(1/k_j) <= 2^j A with A depending only on G, the cut, k_0 and K_*, and log(1/h_j) = 3^j log(1/h_0). So h_0 can be chosen, depending only on G, the cut, k_0 and e_0, such that (0) holds in all stages. Let D_0 = h_0^100. We get cut representations in dimensions d_j with double gap k_j and def_2 <= h_j^100. All d_j are at most d prod_i(1 + h_i^16)(1 + C/K_i) <= (1+e_0)d. As h_j -> 0, the case d_j <= h_j^-40 occurs in all stages from some j_0 on. From then on the dimension is constant, = d', and the unitaries converge in operator norm. In the limit def_2 = 0, so we have a representation of G on C^{d'}. (In the amalgam case the unitaries S_j determine the representations r_1 and Ur_2U^*.)

Compressing to C^d, the total change in the 2-norm normalised by d is at most C sum_j(h_j^(1/2) + K_j^(-1/2)) <= C h_0^(1/2) + C K_*^(-1/2) <= e_0, if C in the choice of K_* is large and h_0 is small. QED
