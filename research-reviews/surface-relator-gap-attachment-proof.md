VERDICT: correct
REVIEWER: ga-stability-referee-1
PROVER: ga-stability

Reviewer is an agent launched by the prover with the instruction to break the proof. The verdict is conditional on `quantum-expander-pairs-in-every-dimension`, which was taken as given and not reviewed. Method: every displayed formula re-derived by hand; the gluing identity W(T+) = W(T) + 1 and p_0 R (y+0) = 2^(-1/2) v e y also checked by a small script (d = 3, m = 2, g = 2).

**Checked.**
- Reduction to self-adjoint x: ||a+ib||_2^2 = ||a||_2^2 + ||b||_2^2 for self-adjoint a, b.
- s_o is a homomorphism: each commutator has a factor 1.
- (1a) Differences j-i and i-j modulo 9 between {4,5,6} and {7,8} cover 1,...,8, and entries +1, -1 give 2||y_ij||. Diagonal blocks all near y_11, which almost commutes with w_1 and w_2. The constant does not depend on V, o, m or d. m = 1 is fine.
- (1b) Off-diagonal argument is unchanged because positions 4 to 8 do not involve o; block 33 is (o-o')Y_33.
- (2.1) |o_p-o_q| >= 2|p-q|/P. |X s_j| = s_j^*|X|s_j, |T_j X| = |X|, Powers-Stormer with right side 2k_1, then (1a) for |X_p| - tr|X_p|. ||U_p-X_p||_2 <= || 1-|X_p| ||_2, which also bounds the kernel. U_q^* intertwines in the reverse direction, so the relation for Y = U_q^*U_p is right. Tr R_p R_q = 9m ||U_q^*U_p||_2^2; Cauchy-Schwarz on H (dimension d). Result 9mP/4 <= d(1 + C P^3 k_1), against 9mP >= 8d. P = 1 (m >= 8d/9) is covered: the diagonal term alone gives 2d <= d. P <= C d/m since m <= d, so k_1 >= c (m/d)^3.
- Step 3. v intertwines B_1 + s(b_1) with itself, hence so does v^*, and R commutes with it. [A_1+,B_1+] = [A_1,B_1] + 1. rank(R-1) <= 2m. g >= 2 is needed for a_2.
- Step 4. All inequalities used are homogeneous, so they can be read in the unnormalised Hilbert-Schmidt norm. [A_1+, y+0] multiplied by (A_1+1)^* on the left and R^* on the right gives R(y+0)R^* - (A_1^*yA_1 + 0). Multiplying by p_0 gives ||ey||_2 <= 2^(1/2) r'. (R-1)(y+0) = (R-1)ey, and the right-hand version uses y = y^*. Then (H) applies to y, which is self-adjoint because l = tr of the C^9m-block is real. |l| = |tr(x-l)| <= ||x-l||_2.
- Constants: k_+ = c k k_1 with c = c(g).

**Imprecise but correct.**
- (1b) needs o different from o'.
- Several inequalities (rank R_p >= 9m/2, ||T_jU_p-U_ps_j||_2 <= C k_1^(1/2)) need k_1 smaller than an absolute constant; this holds since k_1 = cP^-3 with c small.
- The letter l is used for an index difference, for l_p and for the scalar l; the scalar should be named as the normalised trace of the C^9m-block, so that it is real.

**Weakest point.** The choice of o in step 2: everything rests on the kernels of the U_p being small and on almost orthogonality of P ranges in dimension d. The constants 8d and 9m/2 leave a factor 2, which is enough.

Note by the prover: after this review only wording was changed, following the minor points listed by the reviewers (stated conventions, renamed letters, "e <= 1", "for u-almost all n", 0.96 for 0.98). No step of the argument was changed.
