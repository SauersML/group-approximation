VERDICT: correct
REVIEWER: ga-stability-referee-1
PROVER: ga-stability

Reviewer is an agent launched by the prover with the instruction to break the proof. Method: every displayed formula re-derived by hand; the commutator identity for Y, Q also checked by a small script (l = 5). The surgery of step 3 was checked by hand only.

**Checked.**
- Step 1. Nearest N-th root moves an angle by at most pi/N <= pi h, so ||B-B_1|| <= 4h and ||V-1|| <= 8h. The path W^-1 w_g(T^s) has determinant 1 and stays within 8h of 1, so Tr arg V = 0.
- Step 2. rank(1-E) <= D^2 h^-2 d by Chebyshev. W^b Z = W, W_1 = W^b (Z V Z^-1) Z = G Z. Additivity of Tr arg near 1 along (X^s, Y^s). |arg z| <= (pi/2)|z-1|, also at z = -1, so |Tr arg W| <= (pi/2) D d. (2.1) holds since D h^-2 <= h.
- r_1: if Z = 1 then t is a nonzero element of 2 pi Z and r_1 <= 2|t|/h; if Z is not 1 then 1 <= rank(1-E) absorbs the rounding. r_1 <= d because r_1 > d would give 1 < C h^-1 D <= C h^2. S has ||S-1|| <= h and det S = e^{-it}, so Tr arg G' = 0.
- det Z_1 = 1; Z_2 G' = G' Z_1 = W_1; ranks at most r_1 + D^2 h^-2 d <= C h^-1 D d.
- Step 3. codim of F_j cap ker(Z_2-1) in F_j is at most rank(Z_2-1), at most N <= 2/h eigenspaces, so l <= C h^-2 D d (and l <= d). M = B' on K, both preserve K, hence K-perp. On K-perp + C^l the two unitaries have spectra {o}+{m} and {m}+{o} with multiplicity, so X exists with X = 1 on K and rank(X-1) <= 2l. A+ B+ A+^-1 = M + M^0 and M B^-1 = Z_2^-1 [A,B].
- prod o_i = prod m_i from det M = det B' (det Z_2 = 1) and equality on K.
- Step 4. [Y,Q] = diag(p_i/p_{i-1}) = R^0 uses p_l = 1. l = 1 gives R^0 = 1, Y = Q = 1. W(T+) = Z_2^-1 W_1 + 1 = G' + 1. This is where g >= 2 is used.
- Edge cases: D = 0 gives t = 0, Z = 1, l = 0. K = 0 is allowed. If Z_2 is not 1 then K is not everything, so l >= 1, and "l = 0 implies T+ = T'" is right. Only B_1 is changed in T', by at most 4h.
- Constants depend on g only.

**Imprecise but correct.**
- r_1 denotes both the rank of P and the first entry of R^0; r is a real bound, not an integer.
- The parenthesis on r_1 > d should say: r_1 > d would force C h^-1 D d > d, against D <= h^3.
- T'' is not written out: it is (1, B^0, Y, Q, 1, ..., 1).

**Weakest point.** The determinant bookkeeping between steps 2 and 4: det Z_2 = 1 is what makes R^0 a commutator, and it rests on removing the winding number t by S at a cost in rank of only C h^-1 D d. I checked both the case Z = 1 and the case Z not 1.

Note by the prover: after this review only wording was changed, following the minor points listed by the reviewers (stated conventions, renamed letters, "e <= 1", "for u-almost all n", 0.96 for 0.98). No step of the argument was changed.
