---
rg: 2
id: polygon-reflections-gap-attachment-proof
kind: route
title: Choose a disjoint expander representation containing two copies of the given dihedral representation, and rotate inside the commutant of the two neighbours of one mirror
target: polygon-reflections-gap-attachment
requires: [path-reflections-with-gap-and-given-dihedral-part]
---
C, c depend only on n. H = C^d. For linear maps X: C^{24m} -> H put ||X||_2^2 = Tr(X^*X)/(24m).

**1. The representation.** Let v: eH -> C^m be a unitary and D_j = v S_j v^* for j = 1, 3; these are reflections, because e commutes with S_1 and S_3. For q in [0,1] let s_j(q), v_1, v_2 be the reflections and isometries given by `path-reflections-with-gap-and-given-dihedral-part` for D_1, D_3.

*Claim: there is q such that for both signs a and all X: C^{24m} -> H*

(1.1) max_{j not 2} ||S_j X - a X s_j(q)||_2 >= k_1 ||X||_2, with k_1 = c (m/d)^3.

Let P = ceil(d/m), q_p = p/P for p = 1,...,P, k_1 = c_1 P^-3. If the claim fails, then for one of the signs a there is a set B of at least P/2 indices p for which there is X_p with ||X_p||_2 = 1 and max_{j not 2} ||S_j X_p - a X_p s_j(q_p)||_2 < k_1. Write s^p_j = s_j(q_p). As |X_p s^p_j| = s^p_j |X_p| s^p_j and |S_j X_p| = |X_p|, the Powers-Stormer inequality gives || s^p_j |X_p| s^p_j - |X_p| ||_2^2 <= 2 k_1 for j not 2. By property 3 of the cited claim, |X_p| is within C k_1^(1/2) of a scalar, which is within C k_1^(1/2) of 1. Let X_p = U_p |X_p| be the polar decomposition with U_p a partial isometry with the same kernel as X_p. Then ||U_p - X_p||_2 <= C k_1^(1/2), the kernel of U_p has normalised dimension at most C k_1, and ||S_j U_p - a U_p s^p_j||_2 <= C k_1^(1/2). For p, p' in B the matrix Y = U_{p'}^* U_p satisfies ||s^{p'}_j Y - Y s^p_j||_2 <= C k_1^(1/2) for j not 2, since a^2 = 1. By property 5, ||Y||_2 <= C P k_1^(1/2) for p' not p. The projections R_p = U_p U_p^* on H have rank at least 12m. So with b = |B|,

(12 m b)^2 <= (Tr sum_{p in B} R_p)^2 <= d Tr (sum_p R_p)^2 = 24 m d sum_{p,p'} ||U_{p'}^* U_p||_2^2 <= 24 m d ( b + b^2 C P^2 k_1 ).

Hence 6 m b <= d (1 + C P^3 k_1). But 6mb >= 3mP >= 3d. This is false if C P^3 k_1 <= 1, which holds for small c_1. This proves the claim; note P <= 2d/m. Fix this q and write s_j = s_j(q).

**2. The rotation.** Fix a real matrix g = (g_ab), a, b in {0,1,2}, in SO(3) with g_01 g_02 not 0 (an absolute choice). On H + C^{24m} consider the three mutually orthogonal copies of C^m given by v^*: C^m -> eH, v_1 and v_2, numbered 0, 1, 2. Let G be the unitary that acts on the sum of the three copies as g (x) 1 and is 1 on the orthogonal complement. For j = 1, 3 the reflection S_j + s_j preserves the three copies and acts on each of them as D_j. So G commutes with S_1 + s_1 and S_3 + s_3. Put

S+_j = S_j + s_j for j not 2, and S+_2 = G (S_2 + s_2) G^*.

As G - 1 has rank at most 3m, 1 holds. For j = 1, 2, [S+_j,S+_{j+1}] = G ( [S_j,S_{j+1}] + [s_j,s_{j+1}] ) G^* = G ( [S_j,S_{j+1}] + 0 ) G^*, and for the other j the same holds without G. This is 2.

**3. The gap.** Norms are normalised on H+ = H + C^{24m}, whose dimension is between d and 25d. (H) and (1.1) are homogeneous, so changes of normalisation only cost constants. Let a be 1 or -1, let x in M(H+) with tr x = 0 if a = 1, and r = max_j ||S+_j x - a x S+_j||_2. For j not 2, S+_j is block diagonal. By properties 3 and 4 of the cited claim, the C^{24m}-block of x is within C r of l times 1, where l is its normalised trace if a = 1 and l = 0 if a = -1. By (1.1), applied to the block of x from C^{24m} to H and to the adjoint of the other off-diagonal block, these blocks are at most C r/k_1. Let y be the H-block of x minus l. So

(3.1) x - l = (y + 0) + (an error of ||.||_2-norm at most C r/k_1),

and, since for a = 1 the scalar l commutes with everything,

(3.2) ||S_j y - a y S_j||_2 <= C r for j not 2, and || S+_2 (y+0) - a (y+0) S+_2 ||_2 <= C r/k_1 =: r'.

*Claim: ||e y||_2, ||y e||_2 <= C r'.* Let w_i be v^*, v_1, v_2 for i = 0, 1, 2, as isometries from C^m to H+. For i = 1, 2 we have w_i^* (y+0) = 0, so (3.2) gives ||w_i^* S+_2 (y+0)||_2 <= r'. Now compute this block. G^* maps y+0 to the operator with components w_i^* G^* (y+0) = g_0i v e y (i = 0,1,2) and component (1-e)y on (1-e)H. Next, S_2 + s_2 is diagonal on the copies 1 and 2, with values 1 and -1 (property 2), and maps H to H. Let P_0 = v e S_2 ( g_00 e y + (1-e) y ). So the components of (S_2+s_2) G^* (y+0) in the copies 0, 1, 2 are P_0, g_01 v e y, -g_02 v e y. Applying G,

w_i^* S+_2 (y+0) = g_i0 P_0 + ( g_i1 g_01 - g_i2 g_02 ) v e y, i = 1, 2.

Let c_i = g_i1 g_01 - g_i2 g_02. Multiply the relation for i = 1 by g_20, the one for i = 2 by g_10, and subtract. The coefficient of v e y becomes g_20 c_1 - g_10 c_2 = -g_01 (g_10 g_21 - g_20 g_11) + g_02 (g_10 g_22 - g_20 g_12). For g in SO(3) each entry equals its cofactor, so g_10 g_21 - g_11 g_20 = g_02 and g_10 g_22 - g_12 g_20 = -g_01. So the coefficient is -2 g_01 g_02, which is not 0. Hence ||e y||_2 <= C r'. The same argument for the adjoint (y^* satisfies the same relation up to the sign a) gives ||y e||_2 <= C r'.

As G - 1 vanishes on (1-e)H, (G-1)(y+0) = (G-1)(ey+0), so G^*(y+0)G is within C r' of y + 0. Conjugating (3.2) for j = 2 by G gives ||S_2 y - a y S_2||_2 <= C r'. Together with (3.2) for j not 2 and the claim, the left side of (H) for y is at most C r'. So ||y||_2 <= C k^-1 r' <= C (k k_1)^-1 r, and by (3.1) x is within C (k k_1)^-1 r of the scalar l. If a = -1 then l = 0 and ||x||_2 <= C (k k_1)^-1 r. If a = 1 then tr x = 0, so |l| <= C (k k_1)^-1 r, and the same bound holds for ||x||_2. This is 3, since k_1 = c_1 P^-3 >= c (m/d)^3. QED
