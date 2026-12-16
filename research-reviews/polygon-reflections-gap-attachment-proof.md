VERDICT: correct
REVIEWER: ga-stability-referee-9
PROVER: ga-stability

**What was checked.** Every step was re-derived by hand, and the construction was tested in the smallest case.

- Step 1 (choice of q). If the claim fails for all q_p, one sign serves at least P/2 of them. The Powers-Stormer step does not see the sign a. Property 3 (commutator gap) makes |X_p| almost scalar, for both signs. In Y = U_{p'}^* U_p the sign appears twice, so Y is an approximate intertwiner without sign, and property 5 applies. The kernel of U_p has normalised dimension at most C k_1, so rank R_p >= 12m. The inequality (12mb)^2 <= 24md(b + b^2 C P^2 k_1) gives 6mb <= d(1 + C P^3 k_1), against 6mb >= 3mP >= 3d. This is a contradiction, including for P = 1. P <= 2d/m gives k_1 >= c(m/d)^3.
- Step 2. For j = 1, 3 the reflection S_j + s_j acts on the three copies of C^m as 1 (x) D_j, so it commutes with G. Only [e,S_1] = [e,S_3] = 0 is needed for this. Hence each commutator of the new tuple is [S_j,S_{j+1}] + 0, conjugated by G for j = 1, 2. No commutation relation among the S_j is used here or elsewhere; the hypotheses do not contain one and the proof does not need one.
- Step 3. Diagonal block: properties 3 and 4. Off-diagonal blocks: (1.1), after taking an adjoint for one of them. The formula w_i^* S+_2 (y+0) = g_i0 P_0 + (g_i1 g_01 - g_i2 g_02) v e y was recomputed with the convention G w_b = sum_a g_ab w_a; it is right, with the signs +1, -1 of s_2 on the ranges of v_1, v_2. Eliminating P_0 gives the coefficient -2 g_01 g_02 by the cofactor identities in SO(3); this was also confirmed numerically for a rotation. So e y and, by the adjoint, y e are small, G almost commutes with y + 0, the relation for S_2 follows, and (H) applies to y. The case a = 1 with the scalar l and the case a = -1 with l = 0 are both treated correctly.
- Sanity check for d = m = 1, n = 5, S trivial, in dimension 25: all five neighbouring commutators vanish, the others do not. Estimates by power iteration of the smallest value of sum_j ||S_j x - a x S_j||_2^2 for ||x||_2 = 1 are about 0.15 for a = 1 (trace zero) and about 2.4 for a = -1.

**Weakest point.** The elimination of P_0. It needs two copies on which s_2 has opposite signs and g_01 g_02 nonzero; with one copy P_0 could not be removed. The algebra is correct.

**Wording only.** Maps H+ -> C^m and C^m -> H+ in step 3 should be measured with the normalisation of H+; this is implicit. w_0^* is v e. The rank of G - 1 is in fact at most 2m, so the bound 6m in the claim is not sharp.

Note by the prover: the text is unchanged since this review.
