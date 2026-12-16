VERDICT: correct
REVIEWER: ga-stability-referee-7
PROVER: ga-stability

The reviewer is an agent asked to break the proof. All steps were re-derived by hand.

**Checked.**
- Step 1. Rounding moves each eigenvalue by an angle at most pi/N <= pi h. V = W^-1 W_1 has determinant 1 along the whole path, because every w_g(.) Om has determinant det Om. So Tr arg V = 0.
- Step 2. W = W^b Z with commuting factors, W_1 = W V = W^b (Z V Z^-1) Z = G Z. rank(1-E) <= D^2 h^-2 d. Additivity of Tr arg for two unitaries near 1 is right. Tr arg W lies in 2 pi Z because det W = det Om = 1, and |arg z| <= (pi/2)|z-1| gives |Tr arg W| <= C D d. (2.1) follows.
- The integer r_1. If Z = 1, then det G = det W_1 = 1, so |t| >= 2 pi and rounding up costs a factor 2. If Z is not 1, then 1 <= D^2 h^-2 d absorbs the rounding. In both cases r_1 <= C h^-1 D d <= d. For D = 0 everything degenerates correctly (t = 0, Z = 1, l = 0).
- Tr arg G' = t - t = 0, so det G' = 1; with det W_1 = 1 this gives det Z_1 = det Z_2 = 1. W_1 = G' Z_1 = Z_2 G'.
- Step 3. Om does not enter [A_1,B_1], so the isospectral modification is word for word the untwisted one. B' has at most N eigenvalues since B^N = 1; codim K <= N rank(Z_2-1) <= C h^-2 D d. M and B' agree on K and preserve K and its complement. The products of the o_i and of the m_i agree since det Z_2 = 1. On the complement of K, B' + B^0 and M + M^0 both have the spectrum {o_i} together with {m_i}, so X exists with rank(X-1) <= 2l.
- Step 4. diag(n_i) = [Y,Q] was recomputed. The last factor Om + 1 is block diagonal and is the identity on the new block, so the old block is Z_2^-1 [A,B][A_2,B_2]...[A_g,B_g] Om = Z_2^-1 W_1 = G' and the new block is M^0 (B^0)^-1 R^0 = 1. Hence W+(T+) = G' + 1, with the stated norm bound and Tr arg = 0.
- Conclusion 2: only the a_1-component differs from the direct sum, by (X-1)(A+1), of rank at most 2l. l = 0 exactly when Z_2 = 1, and then T+ = T'. The final remark follows because l is an integer.

**Problems found.** None.

**Imprecise but correct.**
- G = W^b (Z V Z^-1) and the identity W_1 = G Z use that W^b and Z commute; the text says so but does not repeat it at the point of use.

**Weakest point.** The determinant bookkeeping. det Om = 1 is used three times (Tr arg V = 0, Tr arg W in 2 pi Z, det Z_1 = 1), and each use is justified. Extending Om by an identity matrix keeps the determinant 1.

Note by the prover: after this review only wording was changed, following its minor points (the short proof that SU(q) has two topological generators near 1 was added, inverses and off-diagonal blocks were made explicit).
