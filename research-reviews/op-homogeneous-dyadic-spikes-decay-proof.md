VERDICT: correct
REVIEWER: op-fluids-rev-l
PROVER: op-fluids-lemma

I read only the statement and the proof. I redid every step by hand. I also checked the identities with exact rational arithmetic on random data and ran a few small simulations. I found no error and no gap. The remarks at the end are optional wording changes.

## What was checked, section by section

**Section 0.** The flux is 2u_{k-1}^2 u_k - 2u_K^2 u_{K+1}. The sup of the energy on compact time intervals dominates both boundary terms, so the limits K -> infinity and k -> -infinity are legitimate, S_k is C^1, and the energy is constant. This is exactly where energy arriving from k = -infinity is excluded, and the definition of solution covers it. F is quadratic and bounded on l^2 and <u,F(u)> = 0, so solutions are global. Non-negativity follows from the integrating factor, whose right side u_{k-1}^2 is >= 0 whatever the sign of u. The two pieces join in C^1 through (1). Uniqueness is not needed.

**Section 1.** (W) from the Theorem: N_n >= T_n^{1/3}, l_n/N_n <= r_n^{1/2} and N_n T_n^{-2/3} <= 2 r_n^{1/2} all hold for every block length 1 <= l_n <= max(1, T_n^{2/3}/n). So one-shell blocks and the longest allowed blocks are both covered, as is every real T >= T_0. (L) and (A) follow as stated. The scaling remark for energy E is right.

**Section 2.** (3), (4), (5) and (6) are correct with their index shifts. The term -(1/N) sum phi_k J_k V_{k+1}^2 comes from S_{k+2} - S_{k+1}, and the quartic identity is right. I verified (4), (5) and (6) exactly in rationals on 40 random data sets with random phi, phi', c and N.

**Section 3.** All constants check: slope 1/(RN) <= 1/N, m <= (5R)^{1/2}, 2(5R)^{1/2} + 6R <= 11R. The telescoping term is >= -1/2 because sum V_k^4 <= N^2. The shifted sum over d_{k+1} needs |k+1| <= 2RN+1 <= 3RN, which holds. The time domain contains [-3R,3R] for large n.

**Section 4.** The two-variable Helly argument is right. S is a countable supremum of Borel functions, so it is measurable, and it is monotone everywhere. Convergence holds at continuity points, and the direction (-1,1) together with Fubini shows the discontinuities are null. The exchange of neighbouring shells uses the L^2 smallness of d (order N^{-1/2}) against the L^4 bound. The three equations (7) have the right signs. Each product of limits is weak times strong.

**Section 5.** Properties (a1), (a2), (b), (c) each hold almost everywhere, so they hold together at almost every point. The set in (a1) is measurable, since rational s suffice by monotonicity. s is chosen after rho and n after s, so the order of limits is consistent. In (8) the signs are right, all shells used (up to k+2) stay in Q_{2rho}, and the constant 3 is right (2 from the first d^2 term, 1 from the second). After division by rho^2 the error is O(rho). S_rho has mean zero, its gradient converges in L^1, and it is bounded by K', so U_rho S_rho -> U_0 L in L^1. The limit 2U_0 f_0 - (3/2) q_0^2 is right. The fourth-power expansion then cancels exactly: 2(4U_0 f_0 - 3q_0^2) - 8U_0 f_0 + 6q_0^2 = 0. The diagonal sequence exists because each inner limit exists, or is a limsup bound, at fixed rho.

**Section 6.** (10) and (12) are correct, including the change of frame F(z,t) = F_b(z-3bt_0,t) - a + 2b^3 t_0. G has full measure, and (G1) and (G2) follow because F_b(.,t) is continuous in z for t in G. The chord argument is right: slope 0 is impossible by monotonicity, and squares of rationals are dense. The support of theta' lies in A, where F < 0, so the cutoff produces no term. The test function chi*Phi is non-negative, bounded and compactly supported, with t-derivative in L^{4/3} and z-derivative in L^2. These pair with V in L^4 and with (3/2)V^2 - 3bV in L^2, so mollification is justified. The bracket equals (1/2)(V-b)^4 (rechecked by hand and exactly). (13) and (14) have the right signs. The early-time vanishing needs t_0 - t >= b^{-3} with b possibly very small, which is why the whole past, i.e. T_n/N_n^{3/2} -> infinity, is needed. A bounded convex function on R is constant, so U = 0.

**Section 7.** Both comparisons use the monotonicity in the right direction, and l/N -> 0 puts the block to the left of shell floor(Nx'). Time 0 is fixed by the rescaling.

## Attempts to break it

- *Energy from k = -infinity:* excluded by the definition and by the k -> -infinity limit in Section 0.
- *Moving pulses u_k(t) = g(k-ct) of finite energy:* they would contradict (A). They are ruled out already by the first part of Lemma 1, since the sum of u_k over a window grows at rate (1/2) sum d_k^2 up to a bounded flux.
- *Late focusing:* linear ramps that focus at time t* = 6, 17, 49 were simulated. max_k u_k^2 near and after t* stays of order t^{-2/3}, with t^{2/3} max_k u_k^2 at most about 2. A single spike and five colliding pieces behave the same way.
- *Many separated pieces, or mass lost at infinity in the limit:* harmless. Section 7 needs only that S is constant, not which constant.
- *Long blocks:* covered by the choice of N_n; the argument needs only l_n = o(T_n^{2/3}).
- *Non-entropy solutions of the limit equation:* an upward jump from U = 0 to U = 1 satisfies the two S-equations in (9), but gives U_t + (3/2)(U^2)_x a negative mass (-2 + 3/2 = -1/2). It is excluded only by mu >= 0, which comes from (N/2)d_k^2 in (5) and enters Section 6 once, in the key inequality tested with chi*Phi.

The simulations are illustrations only; the verdict rests on the reading.

## Weakest point

The proof depends most on Section 5, where one identity must give exact cancellation of the fourth-moment bound, and on the key inequality in Section 6, where the only entropy information is used with a non-smooth test function. I checked both line by line, including integrability, order of limits and signs, and they hold. The result is pure compactness and gives no rate, as the statement says.

## Optional wording changes (none affects correctness)

1. Section 4, last item: say that S is Borel because it is a countable supremum of Borel functions. Section 5 (a1) and the Fubini steps use this.
2. Section 5, limit of the first term: add the line |U_rho S_rho - U_0 L| <= K'|U_rho - U_0| + U_0|S_rho - L|.
3. Section 6, after (12): say explicitly that this is the only place where U_t + (3/2)(U^2)_x >= 0 is used.
4. The Remark's two references were not looked up. The proof does not use them.
