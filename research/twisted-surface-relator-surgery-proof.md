---
rg: 2
id: twisted-surface-relator-surgery-proof
kind: route
title: Round one generator to finite order, then cancel the low-rank part of the relator by an isospectral modification of its partner
target: twisted-surface-relator-surgery
requires: []
---
This is the proof of `surface-relator-small-rank-surgery`, written out again with the fixed factor Om. C denotes constants depending only on g.

**1. Rounding.** Let N = ceil(1/h). Let B be obtained from B_1 by moving each eigenvalue to a nearest N-th root of 1. So B^N = 1 and ||B-B_1|| <= 4h. Let T' be T with B_1 replaced by B, W = W(T), W_1 = W(T'), V = W^-1 W_1. Then ||V-1|| <= C h. Joining B_1 to B by the obvious path (moving eigenvalues along short arcs) gives a path from 1 to V inside {unitaries of determinant 1 within C h of 1}, because w_g(.) Om has determinant det Om = 1. As h <= 1/C this path stays away from unitaries with eigenvalue -1. Tr arg is continuous with values in 2 pi Z on it, so Tr arg V = 0.

**2. Splitting the defect.** Let E be the spectral projection of W for the set {z : |z-1| <= h}. Then rank(1-E) <= D^2 h^-2 d. Put W^b = W E + (1-E) and Z = E + W(1-E). These commute, W = W^b Z, ||W^b - 1|| <= h, and

W_1 = W^b Z V = G Z, G := W^b (Z V Z^-1), ||G-1|| <= C h.

For unitaries X, Y close to 1 one has Tr arg(XY) = Tr arg X + Tr arg Y (both sides are continuous along (X^s, Y^s), agree modulo 2 pi, and agree at s = 0). Hence t := Tr arg G = Tr arg W^b + Tr arg V = Tr arg W^b. With arg taking values in (-pi,pi], Tr arg W is in 2 pi Z and |Tr arg W| <= d tr|arg W| <= C D d, so

(2.1) |t| <= |Tr arg W| + pi rank(1-E) <= C d (D + D^2 h^-2) <= C D d (1 + D h^-2) <= C D d.

If t is not 0, let r_1 be the least integer with r_1 h >= |t|. If Z = 1, then det G = det W_1 = 1, so t is in 2 pi Z, |t| >= 2 pi and r_1 <= 2|t|/h. If Z is not 1, then rank(1-E) >= 1 and r_1 <= |t|/h + 1 <= |t|/h + D^2 h^-2 d. In both cases r_1 <= C h^-1 D d. (So r_1 <= C h^2 d <= d, because D <= h^3 and h is small.) Let P be a projection of rank r_1 and S = exp(-i (t/r_1) P); let S = 1 if t = 0. Put G' = G S. Then ||G'-1|| <= C h, Tr arg G' = 0 and

W_1 = G' Z_1, Z_1 = S^-1 Z, rank(Z_1 - 1) <= C h^-1 D d.

Since det W_1 = 1 and det G' = exp(i Tr arg G') = 1, det Z_1 = 1. Put Z_2 = G' Z_1 G'^-1, so W_1 = Z_2 G', rank(Z_2-1) <= C h^-1 D d, det Z_2 = 1. If Z_2 = 1 take l = 0 and T+ = T'. Assume Z_2 is not 1.

**3. The isospectral modification.** Write A = A_1, B' = A B A^-1 and M = Z_2^-1 B'. Both are unitary and det M = det B'. B' has at most N eigenvalues; let F_1,...,F_N be its eigenspaces and

K = direct sum over j of ( F_j intersected with ker(Z_2 - 1) ).

Each summand has codimension at most rank(Z_2-1) in F_j, so l := codim K <= N rank(Z_2-1) <= C h^-2 D d. On K both M and B' act in the same way and preserve K. So both preserve K-perp, which has dimension l. Let o_1,...,o_l be the eigenvalues of B' on K-perp and m_1,...,m_l those of M on K-perp. Since det M = det B' and the two agree on K, prod o_i = prod m_i.

On C^l let B^0 = diag(m_1,...,m_l) and M^0 = diag(o_1,...,o_l). On C^d + C^l define B+ = B + B^0. The unitaries B' + B^0 and M + M^0 coincide on K, preserve K and its complement K-perp + C^l, and on that complement both have the eigenvalues {o_i} together with {m_i}. So there is a unitary X, equal to 1 on K, with X (B' + B^0) X^-1 = M + M^0. Here rank(X-1) <= 2l. Put A+ = X (A + 1). Then A+ B+ A+^-1 = X(B' + B^0)X^-1 = M + M^0, so

[A+,B+] = (M B^-1) + (M^0 (B^0)^-1) = ( Z_2^-1 [A,B] ) + (M^0 (B^0)^-1).

**4. Closing the new block.** The matrix R^0 = B^0 (M^0)^-1 is diagonal of determinant 1, hence a commutator of two unitaries in U(l): if R^0 = diag(n_1,...,n_l) with prod n_i = 1, let Y = diag(p_1,...,p_l) with p_i = n_1...n_i and let Q be the permutation matrix with Q diag(p_1,...,p_l) Q^-1 = diag(p_l,p_1,...,p_{l-1}); then Y Q Y^-1 Q^-1 = diag(p_i / p_{i-1}) = R^0 with p_0 = p_l = 1. As g >= 2 we may put A_2+ = A_2 + Y, B_2+ = B_2 + Q, and for i >= 3 A_i+ = A_i + 1, B_i+ = B_i + 1. Then

W+(T+) = w_g(T+) (Om + 1) = ( Z_2^-1 [A,B] [A_2,B_2]...[A_g,B_g] Om ) + ( M^0 (B^0)^-1 R^0 ) = ( Z_2^-1 W_1 ) + 1 = G' + 1.

This gives 1. For 2 take T'' = (1, B^0, Y, Q, 1, ..., 1): all components of T+ are the direct sums T'_j + T''_j except A+, which differs from A + 1 by a matrix of rank at most 2l. QED
