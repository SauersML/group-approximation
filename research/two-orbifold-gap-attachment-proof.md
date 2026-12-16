---
rg: 2
id: two-orbifold-gap-attachment-proof
kind: route
title: Choose a member of the family that is disjoint from the given representation on the vertex group, and rotate by 45 degrees inside the commutant of the cut subgroup
target: two-orbifold-gap-attachment
requires: [two-orbifold-representations-with-gap-and-given-edge]
---
C, c > 0 depend only on G and the cut. H = C^d, and j_0: eH -> C^m is a unitary. Apply `two-orbifold-representations-with-gap-and-given-edge` to the representation j_0 b~ j_0^* of B on C^m. We get s_q, 0 <= q <= 1, on L := C^{nm}, and v: C^m -> L. In the amalgam case we conjugate r_2 by U, so that U = 1. Let r_1 also denote r in the HNN case; it is a representation of G_1.

**1. Choice of q.** *There is q such that for both a and all linear X: L -> H*

(1.1) max_{g in E_1} ||r_1(g) X - a(g) X s_q(g)||_2 >= k_1 ||X||_2, where k_1 >= c (m/d)^3.

Let P = ceil(C_1 d/m), q_i = i/P for i = 1,...,P, k_1 = c_2 P^-3, where first C_1 and then a small c_2 are chosen, depending only on G and the cut. If this fails for all q_i, then for one of the two a there is a set I of at least P/2 indices i with operators X_i, ||X_i||_2 = 1 (normalised by nm), violating (1.1). Write s_i for s_{q_i}. For g in E_1, |X_i s_i(g)| = s_i(g)^*|X_i|s_i(g) and |r_1(g)X_i| = |X_i|, so by the Powers-Stormer inequality || s_i(g)^*|X_i|s_i(g) - |X_i| ||_2^2 <= 2k_1. By part 2 of the cited claim (a = 1), |X_i| is within C k_1^(1/2) of a scalar, hence of 1. So the partial isometry U_i in the polar decomposition X_i = U_i|X_i| satisfies ||U_i - X_i||_2 <= C k_1^(1/2) and, if c_2 is small, has rank at least nm/2, and ||r_1(g)U_i - a(g)U_i s_i(g)||_2 <= C k_1^(1/2). For i, i' in I, Y = U_{i'}^*U_i satisfies ||s_{i'}(g)Y - Y s_i(g)||_2 <= C k_1^(1/2), as a(g)^2 = 1. By part 3, ||Y||_2 <= C P k_1^(1/2) for i not i'. The projections R_i = U_iU_i^* on H satisfy

(|I| nm/2)^2 <= (Tr(sum R_i))^2 <= d Tr((sum R_i)^2) = d nm sum_{i,i'} ||U_{i'}^*U_i||_2^2 <= d nm ( |I| + |I|^2 C P^2 k_1 ).

So |I| nm/4 <= d(1 + C P^3k_1) <= 2d if c_2 is small. As |I| >= P/2 >= C_1d/(2m), this is false for C_1 > 16. Fix this q and write s = s_q.

**2. The rotation.** Let v_0 = v j_0: eH -> L, a partial isometry on H + L with range L_0 = v C^m. Let R = exp((pi/4)(v_0 - v_0^*)). It is the rotation by 45 degrees between eH and L_0 and 1 on the complement; R - 1 has rank at most 2m. For x in B, v_0 b~(x) = s(x) v_0. So R commutes with b~(x) + s(x).

- *Amalgam:* r_1+ = r_1 + s|G_1, r_2+ = r_2 + s|G_2, U+ = R.
- *HNN:* r+ = r + s|G_1, U+ = (U + s(t)) R.

*Part 1.* In the amalgam case the two representations of B to be compared are b_1 + s and R(b_2 + s)R^*, and b = b_1. The difference is R((b_2 - b_1) + 0)R^* + R(b_1 + s)R^* - (b_1 + s), and the last two terms differ by at most 2z, because this is 0 with b~ in place of b_1. For def_2 note that enlarging the space only lowers the normalised norm. In the HNN case b = b_2, and U+(b_2 + s)U+^* differs by at most 2z from (U + s(t))(b_2 + s)(U + s(t))^* = Ub_2U^* + s(t . t^-1), which is to be compared with b_1 + s(t . t^-1). If z = 0 and w = 1, the unitary whose winding is taken is R(b_2(u)b_1(u)^* + 1)R^* in the amalgam case and Ub_2(u)U^*b_1(u)^* + 1 in the HNN case; so the winding is the same. *Part 2* is clear (undo the conjugation by U in the amalgam case).

**3. The gap.** Let a be 1 or w, x in M(H + L), with tr x = 0 if a = 1 (subtracting a scalar does not change commutators), and d_0 = max_j ||S_j+ x - a_j x S_j+||_2. In this section ||.||_2 is normalised on H + L for all operators, those on H or L being extended by 0. This is harmless in (H), in (1.1) and in part 2 of the cited claim, which are homogeneous. We write 1_L for the projection onto L. The operators S_g+ = r_1(g) + s(g), g in E_1, are block diagonal. By part 2 of the cited claim the L-block of x is within C d_0 of l 1_L with a scalar l. By (1.1), applied to the block of x from L to H and to the adjoint of the other one, the off-diagonal blocks are at most C d_0/k_1. Put d_1 = C d_0/k_1, let y be the H-block of x, and y_0 = y - l 1_H. Then

(3.1) x = y + l 1_L + O(d_1) = l + y_0 + O(d_1), O(d_1) an operator of ||.||_2-norm at most C d_1.

*Claim.*

(3.2) ||e y_0||_2 + ||y_0 e||_2 <= C d_1,

(3.3) S_j y - a_j y S_j = O(d_1) for all j, and (1 - a_j) l 1_L = O(d_1) for all j.

*Amalgam.* For g in E_2 let S_g = r_2(g), so S_g+ = R(S_g + s(g))R^*. The operator x' = R^*xR = l + Y + O(d_1), Y = R^* y_0 R, satisfies (S_g + s(g))x' = a(g)x'(S_g + s(g)) + O(d_1). Consider the block from H to L. The scalar l does not contribute. The block of Y is Z = -2^(-1/2) v_0 e y_0 ((1-e) + 2^(-1/2)e). So s(g)Z = a(g)Z S_g + O(d_1). The range of Z is in L_0. For g = g_2 as in part 4 of the cited claim, s(g_2)L_0 is orthogonal to L_0, so ||Z||_2 = ||s(g_2)Z||_2 <= C d_1, and ||e y_0||_2 <= 2^(1/2) 2^(1/2) ||Z||_2. The block from L to H gives the bound for y_0e in the same way, with L_0 on the right side. This is (3.2). Since R - 1 = (R-1)(e + v_0v_0^*), it follows that Y = y_0 + O(d_1), so x' = x + O(d_1) = y + l 1_L + O(d_1). Now the H-block and the L-block of the relation for x' give (3.3) for g in E_2. For g in E_1, (3.3) follows from the blocks of the relation for x.

*HNN.* For g in E_1 as before. The relation for U+ reads R x R^* = a(t)(U + s(t))^* x (U + s(t)) + O(d_1), that is, by (3.1),

l + R y_0 R^* = a(t)( U^*yU + l 1_L ) + O(d_1).

The block from H to L of the left side is 2^(-1/2) v_0 e y_0((1-e) + 2^(-1/2)e), and that of the right side is O(d_1). This gives ||e y_0||_2 <= C d_1, and the other block gives the bound for y_0 e. So R y_0 R^* = y_0 + O(d_1), and the left side is y + l 1_L + O(d_1). Comparing blocks we get (3.3) for t. This proves the claim.

*End of the proof.* Let a = 1. By (3.3) and (3.2) the left side of (H) for y_0 is at most C d_1. So ||y_0||_2 <= C d_1/k, and x is within C d_1/k of the scalar l. As tr x = 0, ||x||_2 <= C d_1/k. Let a = w, w not 1. Then a_j = -1 for some j, so ||l 1_L||_2 <= C d_1 by (3.3). As rank e = m is at most dim L, ||l e||_2 <= ||l 1_L||_2, so ||e y||_2 + ||y e||_2 <= C d_1 by (3.2). By (3.3) the left side of (H) for y is at most C d_1, so ||y||_2 <= C d_1/k, and ||x||_2 <= C d_1/k by (3.1). Since d_1/k = C d_0/(k k_1) and k_1 >= c(m/d)^3, this is part 3. QED
