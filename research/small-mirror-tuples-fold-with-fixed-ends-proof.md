---
rg: 2
id: small-mirror-tuples-fold-with-fixed-ends-proof
kind: route
title: The obstruction form is nondegenerate as long as the ends share no angle, it has a null vector where a bending exists, so by continuity it is indefinite everywhere
target: small-mirror-tuples-fold-with-fixed-ends
requires: []
---
Representations are unitary and finite-dimensional. For a tuple T = (T_0,...,T_{m+1}) of reflections (self-adjoint unitaries) on C^D that is a representation of P_m, tangent vectors are families of self-adjoint matrices. <x,y> = Re Tr(y^*x).

**1. The equations with fixed ends.** For 0 <= j <= m let Z_j be the real space of self-adjoint matrices that anticommute with T_j and T_{j+1}, and F_j the orthogonal projection from the self-adjoint matrices onto Z_j. As T_j and T_{j+1} commute, F_j(z) = (z - T_jzT_j - T_{j+1}zT_{j+1} + T_jT_{j+1}zT_{j+1}T_j)/4. For 1 <= j <= m let V_j be the space of self-adjoint matrices that anticommute with T_j, and V = V_1 + ... + V_m (direct sum). For v in V put T^v_j = exp(iv_j)T_j for 1 <= j <= m, T^v_0 = T_0, T^v_{m+1} = T_{m+1}. These are reflections. For small v let X_j(v) = -i log (T^v_jT^v_{j+1})^2. It is self-adjoint and anticommutes with T^v_j and T^v_{j+1}. Let F(v) = (F_jX_j(v))_{0<=j<=m} in Z = Z_0 + ... + Z_m. For small v, F(v) = 0 if and only if T^v is a representation, because F_j is injective on matrices that anticommute with T^v_j and T^v_{j+1} when these are close to T_j, T_{j+1}. F is real analytic.

*Derivative.* With v_0 = v_{m+1} = 0, dF(v)_j = 2F_j(v_j - v_{j+1}). (Expand (T^v_jT^v_{j+1})^2 = exp(iv_j) T_jexp(iv_{j+1})T_{j+1}exp(iv_j)T_jexp(iv_{j+1})T_{j+1} to first order.) If z in Z is orthogonal to the image, then for each j = 1,...,m, z_j - z_{j-1} is orthogonal to V_j; but it lies in V_j. So z_0 = ... = z_m. Hence the orthogonal complement of the image of dF consists of the constant families (a,...,a) with

a in A(T) := { self-adjoint a that anticommute with all T_0,...,T_{m+1} }.

*Second order.* For a in A(T) let G_a(v) = <F(v),(a,...,a)> = sum_j Tr(aX_j(v)), as F_j(a) = a. Let K(T) := ker dF. We shall see in 2 that dG_a = 0 at 0 (this is also clear from the description of the image of dF). Let Q_a be the quadratic part of G_a, a quadratic form on V, and b_a its polar form, b_a(v,v) = Q_a(v).

**2. The form on connections.** Let r and z be representations on C^k and C^l, r irreducible, with r equivalent to r (x) w, and Hom_B(z,r) = 0. Choose the self-adjoint unitary a_r with a_rr(x_j) = -r(x_j)a_r for all j (the intertwiner of r and r (x) w is unique up to a scalar and its square is a scalar, so it can be normalised in this way; a_r is then unique up to sign, which changes the form below by a sign and does not matter for being nondegenerate or indefinite). In this section z need not be irreducible. For T = r + z, a = a_r + 0 is in A(T). Let K(z,r) be the space of v in K(T) whose only non-zero blocks are the one from C^l to C^k and its adjoint, and Q_{z,r} the restriction of Q_a to K(z,r). Identify v_j with its block in Hom(C^l,C^k); then T_jv_jT_j stands for r(x_j)v_jz(x_j), and so on.

*(a) Q_{z,r} is nondegenerate.* Let v in K(z,r) with b_a(v,v') = 0 for all v' in K(z,r). As v is in ker dF, for each j the reflections T^{pv}_j, T^{pv}_{j+1} commute up to O(p^2), p -> 0. First cohomology of the group (Z/2)^2 vanishes, so there is g_j in Hom(C^l,C^k) with

v_j = g_j - T_jg_jT_j and v_{j+1} = g_j - T_{j+1}g_jT_{j+1} (0 <= j <= m),

and, with g_j also denoting the corresponding self-adjoint matrix, the pair T^{pv}_j, T^{pv}_{j+1} is conjugate by exp(ipg_j) to T_j, T_{j+1}, up to O(p^2). Let F^p_j be the operator z -> (z - RzR - SzS + (RSzSR + SRzRS)/2)/4 for this pair R, S. So F^p_j(z) = exp(ipg_j)F_j(exp(-ipg_j)z exp(ipg_j))exp(-ipg_j) + O(p^2), and since F_j(a) = a,

(2.0) F^p_j(a) = a + pa'_j + O(p^2), a'_j = i[g_j,a] - F_j(i[g_j,a]).

Let v' in V. Then T^{pv+ev'}_j = exp(ied_j + O(e^2))T^{pv}_j, e -> 0, where d_j = v'_j + O(p) is self-adjoint and anticommutes with T^{pv}_j, and d_0 = d_{m+1} = 0. The first-order term of X_j(pv) is 2F_j(v_j - v_{j+1}) = 0, already before a projection is applied, so X_j(pv) = O(p^2), and the computation of the derivative in 1 applies up to O(p^2): the derivative of X_j at pv in the direction v' is 2F^p_j(d_j - d_{j+1}) + O(p^2). So the derivative of G_a at pv in the direction v' is

2 sum_{j=0}^m <F^p_j(a), d_j - d_{j+1}> + O(p^2) = 2 sum_{j=1}^m <F^p_j(a) - F^p_{j-1}(a), d_j> + O(p^2) = 2p sum_{j=1}^m <a'_j - a'_{j-1}, v'_j> + O(p^2).

At p = 0 it vanishes for all v' in V. So G_a = Q_a + (terms of order at least 3) with a quadratic form Q_a on V, and

(2.1) b_a(v,v') = sum_{j=1}^m <a'_j - a'_{j-1}, v'_j> for v' in V.

In the block from C^l to C^k, i[g_j,a] is -ia_rg_j. Multiplication by a_r exchanges matrices that commute with T_j (meaning T_jgT_j = g) and matrices that anticommute with T_j. So F_j(-ia_rg_j) = -ia_rc_j, where c_j is the part of g_j that commutes with T_j and T_{j+1}, and a'_j = -ia_r(g_j - c_j). Replacing g_j by g_j - c_j does not change v_j and v_{j+1}. So we may assume a'_j = -ia_rg_j. By the formulas for v_j, g_j - g_{j-1} commutes with T_j for 1 <= j <= m, so a'_j - a'_{j-1} is in V_j. By (2.1) this family is orthogonal to K(z,r), the kernel of dF on the block, so it is in the image of the adjoint of dF, which is y -> (2(y_j - y_{j-1}))_{1<=j<=m}. So there are y_j in Z_j (in the same block) with a'_j - a'_{j-1} = y_j - y_{j-1} for 1 <= j <= m. Write y_j = -ia_ru_j; u_j commutes with T_j and T_{j+1}. So g := g_j - u_j does not depend on j. As u_j commutes with T_j and T_{j+1}, v_j = g - T_jgT_j for 1 <= j <= m, 0 = v_0 = g - T_0gT_0 and 0 = v_{m+1} = g - T_{m+1}gT_{m+1}. So g is in Hom_B(z,r) = 0 and v = 0.

*(b) Dimension.* dim K(z,r) = dim V' - dim Z' + dim A', where V', Z' are the spaces of blocks and A' is the space of blocks that anticommute with all T_j. A' = Hom_{P_m}(z (x) w, r). If r and z have no common angle, then A' = 0, because z (x) w and r have no common constituent on B: the angles of z (x) w are those of z. This also holds if r is not equivalent to r (x) w.

*(c) Null vectors.* Suppose there is g in Hom(C^l,C^k) with r(x_0)g = gz(x_0), r(x_2)g = gz(x_2) and r(x_1)g not equal to gz(x_1). Let v_1 = g - T_1gT_1 and v_j = 0 for j not 1. Conjugating T_1 by exp(ipg), g self-adjoint in M_{k+l}, gives representations for all real p, since exp(ipg) commutes with T_0 and T_2. Their tangent vector at p = 0 is v. So v is in K(z,r), v is not 0, and if r is equivalent to r (x) w then Q_{z,r}(v) = 0. (The curve is T^{v(p)} with v(p) = pv + O(p^2), G_a(v(p)) = 0, and dG_a = 0 at 0, so Q_a(v) = lim p^-2G_a(v(p)) = 0.)

**3. The representations z.** On C^2 (x) C^2 (x) C^2 let X, Y be the Pauli matrices diag(1,-1) and the exchange of coordinates. For 0 <= f <= pi/2 put

A_0 = X (x) 1 (x) 1, A_{m+1} = cos t X (x) X (x) 1 + sin t Y (x) 1 (x) Y, A_2 = cos f X (x) 1 (x) X + sin f Y (x) Y (x) 1.

(If m = 2, then x_{m+1} = x_3.) The two summands of A_{m+1} are anticommuting reflections, as are those of A_2, so A_{m+1} and A_2 are reflections. Each summand of A_{m+1} commutes with each summand of A_2: the pairs are (X X 1, X 1 X), (X X 1, Y Y 1), (Y 1 Y, X 1 X), (Y 1 Y, Y Y 1), in each of which the number of tensor places with anticommuting entries is 0 or 2. So A_2 and A_{m+1} commute. All three commute with X (x) X (x) X =: O: the summands X 1 1, X X 1, X 1 X do, and Y 1 Y, Y Y 1 contain two entries Y. Let W be the eigenspace of O for 1, of dimension 4. For s = 1, -1 let z_{s,f} be the representation of P_m on W with x_0, x_2, x_{m+1} given by A_0, A_2, A_{m+1}, x_1 = s, and x_j = 1 for 2 < j < m+1.

*Angles.* (A_0A_{m+1} + A_{m+1}A_0)/2 = cos t 1 (x) X (x) 1, which has both eigenvalues cos t, -cos t on W, each twice. So z_{s,f} restricted to B is E_t + E_{pi-t}, for all f. In the same way (A_0A_2 + A_2A_0)/2 = cos f 1 (x) 1 (x) X. So the restriction of z_{s,f} to B' = <x_0,x_2> has the angles f and pi - f, each on a space of dimension 2. For 0 < f < pi/2 it is the sum of the two irreducible representations with angles f, pi - f. For f = pi/2 it is twice the one with angle pi/2 (as a representation of dimension 4 in which x_0 and x_2 anticommute). For f = 0, x_0x_2 is 1 on one plane and -1 on the other one, and x_0 has trace 0 on both: the operator 1 (x) 1 (x) X commutes with A_0, and on each of its eigenspaces in W, A_0 takes both values. So all four characters of B' with x_0x_2 = 1, -1 occur. Therefore

(3.1) every irreducible representation of B' occurs in the restriction of z_{s,f} for some f in [0,pi/2], for both s.

*Irreducibility.* Let z_s = z_{s,pi/4}. An operator on W that commutes with A_0, A_2, A_{m+1} commutes with 1 (x) X (x) 1 and 1 (x) 1 (x) X (as cos t, cos f are not 0), so with X (x) 1 (x) 1 and hence with Y (x) 1 (x) Y and Y (x) Y (x) 1 (as sin t, sin f are not 0). The first three have on W four different joint eigenvectors, which are permuted transitively by the last two. So the operator is a scalar, and z_s is irreducible. On W, A_0 is the product of 1 (x) X (x) 1 and 1 (x) 1 (x) X, that is, of the anticommutators above divided by 2cos t and 2cos f. For z_s (x) w the anticommutators are the same and A_0 changes sign. So z_s is not equivalent to z_s (x) w.

**4. The sets R_+ and R_-.** For r in R and s = 1, -1: the angles of z_{s,f} are t and pi - t, so Hom_B(z_{s,f},r) = 0 for all f, also for f = 0, where z_{s,f} is reducible. (Section 2 uses only this and the irreducibility of r.) By 2(b), dim K(z_{s,f},r) does not depend on f, because the dimensions of V' and Z' depend only on the traces of the x_j and x_jx_{j+1} in z_{s,f}, which are integers and continuous in f. So K(z_{s,f},r) depends continuously on f, and if r is equivalent to r (x) w, the forms Q_{z_{s,f},r} are a continuous family of nondegenerate forms, by 2(a). Their signature does not depend on f.

Let r in R. The restriction of r to B' contains an irreducible representation, which by (3.1) occurs in z_{s,f} for some f, the same f for both s. So there is a non-zero g in Hom(W,C^k) with r(x_i)g = gz_{s,f}(x_i), i = 0, 2. As r(x_1)g cannot be both g and -g, r(x_1)g is not equal to sg = gz_{s,f}(x_1) for at least one s. For this s, 2(c) shows that K(z_{s,f},r) is not 0, and if r is equivalent to r (x) w, then Q_{z_{s,f},r} is nondegenerate with a non-zero null vector, so it is indefinite. By constancy in f the same holds for f = pi/4. Let R_s be the set of r in R such that K(z_s,r) is not 0 and, if r is equivalent to r (x) w, Q_{z_s,r} is indefinite. We have shown R = R_+ union R_-. These sets are Borel in each dimension: dim K(z_s,r) is locally constant in r, being given by traces; the set of r equivalent to r (x) w is closed in the set of irreducible representations; on it a_r can be chosen continuously near each point, up to sign, and being indefinite is an open condition that does not depend on the sign.

**5. Folding.** Let r_1,...,r_n in R_s be as in the claim, z = z_s, T = r_1 + ... + r_n + z. By Schur's lemma, A(T) is spanned by the a_{r_i} for those i, say i in I, with r_i equivalent to r_i (x) w: there are no other intertwiners between constituents of T (x) w and of T, since r_i is not equivalent to r_j (x) w for i not j, z is not equivalent to z (x) w, and z is not equivalent to r_i or r_i (x) w, by the angles.

Choose v^i in K(z,r_i), not 0, with Q_{z,r_i}(v^i) = 0 if i is in I. Let k_0 in K(T) be the sum of the v^i, put in the blocks between z and r_i. For i in I, Q_{a_{r_i}}(k_0) = Q_{z,r_i}(v^i) = 0: the second order part of X_j is a sum of products of two of the v_j's, and in the diagonal block of r_i such a product only involves the blocks between r_i and z. In the same way b_{a_{r_i}}(k_0,v') = b(v^i,v'^i) for v' in K(T) supported on the blocks between z and the r_i. As the forms are nondegenerate and v^i is not 0, the map v' -> (b_{a_{r_i}}(k_0,v'))_{i in I} from K(T) to R^I is surjective.

*There is a continuous curve v(p), 0 <= p < p_0, in V with v(p) = p k_0 + O(p^2) and F(v(p)) = 0.* Let pr be the orthogonal projection of Z onto A(T) (constant families), and for u in K(T), y in the orthogonal complement of K(T) consider

H(p,u,y) = ( p^-2(1-pr)F(p k_0 + pu + p^2y), p^-2pr F(p k_0 + pu + p^2y) ).

It extends analytically to p = 0, with H(0,u,y) = ( dF(y) + (1-pr)F_2(k_0+u), pr F_2(k_0+u) ), F_2 the quadratic part of F; note that pr dF = 0. There is y_0 with H(0,0,y_0) = 0. The derivative of H(0,.,.) at (0,y_0) is surjective, because dF maps onto the image of 1-pr and the derivative of prF_2 at k_0 is onto. The implicit function theorem gives the curve.

*For small p > 0 the representation q_p = T^{v(p)} is irreducible.* Otherwise there are p_i -> 0 and self-adjoint g_i with trace 0 and norm 1 commuting with q_{p_i}. Pass to a limit g_0, which commutes with T. So g_0 is a scalar l_i on each r_i and l on z. Consider the block from z to r_i of [q_p(x_j),g_i] = 0, where q_p(x_j) = T_j + ip k_{0,j}T_j + O(p^2). It gives

r_i(x_j)g' - g'z(x_j) + ip(l - l_i)v^i_jz(x_j) + o(p) = 0 for all j, g' the block of g_i (the terms with other off-diagonal blocks of g_i are o(p), as these blocks tend to 0),

with v^i_0 = v^i_{m+1} = 0. The image of the linear map g' -> (r_i(x_j)g' - g'z(x_j))_j is closed, so (l - l_i)(iv^i_jz(x_j))_j is in it: there is g'' with r_i(x_j)g'' - g''z(x_j) = (l - l_i)iv^i_jz(x_j) for all j. For j = 0, m+1 this says that g'' is in Hom_B(z,r_i) = 0. So (l - l_i)v^i = 0 and l_i = l for all i. So g_0 is a scalar, which contradicts trace 0 and norm 1.

The ends of q_p are those of T. This proves the claim. QED
