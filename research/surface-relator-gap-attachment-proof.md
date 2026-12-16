---
rg: 2
id: surface-relator-gap-attachment-proof
kind: route
title: Rotate the range of the projection into an expander representation of the surface group inside the commutant of one generator
target: surface-relator-gap-attachment
requires: [quantum-expander-pairs-in-every-dimension]
---
C, c denote positive constants depending only on g. Let G be the surface group and H = C^d. It is enough to prove 3 for self-adjoint x: for unitary T and self-adjoint x, y one has ||[T,x+iy]||_2^2 = ||[T,x]||_2^2 + ||[T,y]||_2^2, because [T,x] = (TxT^*-x)T with TxT^*-x self-adjoint.

**1. The expander representations.** Let v: eH -> C^m be a unitary and V = v B_1 v^* in U(m), which makes sense because e commutes with B_1. Let w_1, w_2 in U(m) be as in `quantum-expander-pairs-in-every-dimension`. For a complex number o of modulus 1 define on C^9 (tensor) C^m, with positions 0,...,8 read modulo 9,

s_o(b_1) = diag( V, w_1, w_2, o, 1, 1, 1, -1, -1 ), s_o(a_2) = u := the cyclic shift from position i to i+1, tensored with 1,

and s_o = 1 on all other generators. Then [s_o(a_1), s_o(b_1)] = 1 = [s_o(a_2), s_o(b_2)], so s_o is a homomorphism on G.

(1a) *Gap.* If y in M_9m has tr y = 0 then max( ||[s_o(b_1),y]||_2, ||[u,y]||_2 ) >= c ||y||_2. Write y = (y_ij) and let r be the maximum. [u,y] small means that ||y_{i+1,j+1} - y_ij||_2 <= C r for all i, j. Positions 4,5,6 carry 1 and positions 7,8 carry -1. The differences j - i with i in {4,5,6}, j in {7,8} are 1,2,3,4, and the differences i - j modulo 9 are 5,6,7,8. So for each l = 1,...,8 there is i such that s_o(b_1) has scalar entries of opposite sign at i and i+l; then 2||y_{i,i+l}||_2 <= C r. Shifting, all off-diagonal blocks are at most C r. All diagonal blocks are within C r of y_11. The entries 11 and 22 of [s_o(b_1),y] give ||[w_1,y_11]||_2, ||[w_2,y_22]||_2 <= C r, so ||[w_2,y_11]||_2 <= C r, and y_11 is within C r of a scalar. Thus y is within C r of a scalar, and tr y = 0.

(1b) *Disjointness.* If o, o' are different numbers of modulus 1 and Y in M_9m, then ||Y||_2 <= C |o-o'|^-1 max( ||s_o(b_1) Y - Y s_o'(b_1)||_2, ||u Y - Y u||_2 ). The same argument shows that off-diagonal blocks are small and that the diagonal blocks are close to each other; the block 33 gives |o-o'| ||Y_33||_2 <= C r.

**2. Choice of o.** Let P = ceil(8d/(9m)) and o_p = exp(i pi p/P) for p = 1,...,P; the mutual distances are at least 1/P. Claim: for some p, writing s = s_{o_p},

(2.1) max_{j not a_1} ||T_j X - X s_j||_2 >= k_1 ||X||_2 for all linear maps X: C^9m -> H, with k_1 = c P^-3, where c is small enough for the finitely many smallness conditions below.

(The norm of X is ||X||_2^2 = Tr(X^*X)/(9m).) Suppose not; let X_p be a counterexample for each p, with ||X_p||_2 = 1. For each generator j not a_1, s_j^* |X_p| s_j = |X_p s_j| and |T_j X_p| = |X_p|. By the Powers-Stormer inequality

|| s_j^*|X_p|s_j - |X_p| ||_2^2 <= || (X_p s_j)^*(X_p s_j) - (T_j X_p)^*(T_j X_p) ||_1 <= 2 k_1.

By (1a) there is a number l_p >= 0 with || |X_p| - l_p ||_2 <= C k_1^(1/2). So |l_p - 1| <= C k_1^(1/2). Let X_p = U_p |X_p| be the polar decomposition, U_p a partial isometry with the same kernel as X_p. Then ||U_p - X_p||_2 <= C k_1^(1/2), the kernel of U_p has normalised dimension at most C k_1, and ||T_j U_p - U_p s_j||_2 <= C k_1^(1/2) for j not a_1. For p different from q the operator Y = U_q^* U_p satisfies ||s_{o_q}(j) Y - Y s_{o_p}(j)||_2 <= C k_1^(1/2) for j = b_1, a_2, so ||Y||_2 <= C P k_1^(1/2) by (1b). Let R_p = U_p U_p^*, projections in B(H) of rank at least 9m/2. With the usual trace Tr,

(P 9m/2)^2 <= (Tr sum R_p)^2 <= d Tr (sum R_p)^2 = d sum_{p,q} 9m ||U_q^*U_p||_2^2 <= d 9m ( P + P^2 C P^2 k_1 ).

So 9mP/4 <= d (1 + C P^3 k_1). As 9mP >= 8d this fails if C P^3 k_1 < 1. So (2.1) holds for some p if c is small. Fix this s. Note P <= C d/m, so k_1 >= c (m/d)^3.

**3. Gluing.** On H + C^9m extend v to a partial isometry from eH onto position 0 of C^9 (tensor) C^m, zero elsewhere, and let R = exp( (pi/4)(v - v^*) ). So R is the rotation by pi/4 between eH and position 0, and R = 1 on the orthogonal complement. Since v B_1 = V v on eH, R commutes with B_1 + s(b_1). Put T+_j = T_j + s_j for j not a_1 and A_1+ = (A_1 + 1) R. Then

[A_1+, B_1+] = (A_1+1) R (B_1+s(b_1)) R^-1 (A_1+1)^-1 (B_1+s(b_1))^-1 = [A_1,B_1] + 1,

and so W(T+) = W(T) + s(w_g) = W(T) + 1. This is 1, and 2 is clear.

**4. The gap.** Norms are now normalised on H+ = H + C^9m, whose dimension is between d and 10d; restricting to blocks changes normalisations by constants or, for homogeneous inequalities, not at all. Let x be self-adjoint on H+ with tr x = 0 and r = max_j ||[T+_j,x]||_2. For j not a_1, T+_j is block diagonal. By (1a) the C^9m-block of x is within C r of l times 1, where l is the (real) normalised trace of that block. By (2.1) the off-diagonal blocks are at most r/k_1. Let x_H be the H-block and y = x_H - l. So x - l is within C r/k_1 of y + 0, and

(4.1) ||[T_j,y]||_2 <= r for j not a_1.

From [A_1+,x] we get || R (y+0) R^* - (A_1^* y A_1 + 0) ||_2 <= C r/k_1 =: r'. Multiply on the left by the projection p_0 onto position 0. Since p_0 R (y+0) = 2^(-1/2) v e y, this gives ||e y||_2 <= 2 r'. And R - 1 = (R-1)(e+p_0), so ||(R-1)(y+0)||_2 <= 2||e y||_2, and similarly on the right. Therefore ||y - A_1^* y A_1||_2 <= C r'. Together with (4.1), max_j ||[T_j,y]||_2 + ||y e||_2 <= C r'. By (H), ||y||_2 <= C k^-1 r' <= C (k k_1)^-1 r. So x is within C (k k_1)^-1 r of l. As tr x = 0, |l| satisfies the same bound, and so does ||x||_2. QED
