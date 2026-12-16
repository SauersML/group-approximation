VERDICT: correct
REVIEWER: ga-stability-referee-2
PROVER: ga-stability

Version read: proof file sha256 35a3bdd6c9771e26..., claim file b9a5f5add486677d... The verdict is conditional on the statements of the four required claims. Checked by hand; nothing was run.

**What was checked**

(a) Surgery. D <= h^12 <= h^3, so the hypothesis holds; l <= C h^-2 D d <= C h^10 d. T' keeps gap k/2 because a change of size Ch in operator norm changes (sum ||[T_j,x]||^2)^{1/2} by at most C h ||x||_2.

(b) Gap repair.
- l >= 1 forces d >= c h^-10 >= 2K by (0).
- The estimate for ||x-q||_2: the rank C l difference has operator norm at most 2 and ||x|| <= 1, so it costs C(l/d)^{1/2}. The H-block is a commutator with T'_i, and the gap applies to the trace-zero part of x_H. The other blocks have rank <= 2l, and q on C^l costs (l/d)^{1/2}.
- (1) follows with a = c k^2/K. It is needed only for self-adjoint x with ||x|| <= 1, and it is applied only to h_t, which satisfies this.
- The differential inequality and its solution e^{-2at} + l/(ad) are right.
- t = C a^-1 log K makes the first term small against K^-2; (0) does it for the second.
- The number of unitaries is n = 2g, so the constant is c/(2gtK) >= c k^2 K^-3. The projection e is diagonal in an eigenbasis of the b_1-component, hence commutes with it as the attachment claim requires, and (H) is needed only for self-adjoint x, which is what is supplied.
- d_1/(2K) <= m <= 3d_1/K gives gap c k^2 K^-6 and growth factor 1 + 27/K.

(c) Newton step. Tr arg W(T_2) = Tr arg(W(T_1) + 1) = 0 and ||W(T_2)-1|| <= Ch. The condition C J^2 (Ch)^{1/2} log^2 <= k_2^4 = c k^8 K^-24 follows from h <= c(k/K)^200 with much room. (Ch)^{37} <= h^{36} for small h. The output has gap k_2/2.

Recursion. log(1/k_j) <= 2^j B, while log(1/h_j) = 3^j log(1/h_0). So (0) holds at every stage once h_0 is small in terms of k_0, K_*, g. Order of choice: K_* from e_0 and g; then B; then h_0; then D_0 = h_0^12. There is no circularity and no dependence on d.

Totals. sum 1/K_j = 2/K_* and sum h_j^10 is smaller still, so the dimension grows by at most 1 + C/K_*. Bounded non-decreasing integers stabilise; after that l = 0, only operator-norm changes C h_j^{1/2} occur, the sequence is Cauchy, and W(R) = 1 because ||W(T_(j))-1||_2 <= h_j^12. The perturbation sum is C K_*^{-1/2} + C h_0^{1/2}.

**Minor points, all repairable in a line**

- One must assume e_0 <= 1 and K_* >= 2 (no loss). For large e_0, "K_* >= C/e_0^2" would allow K_* = 1, giving log K = 0 and t = 0, and C/K_* <= e_0 would need an argument.
- "first-generator component B of T_1 (the image of b_1)": b_1 is the second generator in the order (A_1,B_1,...). It should say "the b_1-component".
- "They are non-decreasing integers, hence constant" should say "bounded non-decreasing".
- The constant c in (0) must be chosen after the other constants; this is implicit.
- The last display normalises by d although the error matrices live on C^{d_j}; harmless since d_j <= 2d.

**Weakest point.** The proof needs the attachment and surgery claims with exactly polynomial losses in k, K and h. Any loss of the form exp(1/k) in either would break the recursion, since 3^j must beat 2^j. I therefore also read the proofs of surface-relator-newton-step, surface-relator-small-rank-surgery and surface-relator-gap-attachment. I found no error in them and the losses are polynomial as stated. That reading was not asked for and does not replace their own reviews.

Note by the prover: after this review only wording was changed, following the minor points listed by the reviewers (stated conventions, renamed letters, "e <= 1", "for u-almost all n", 0.96 for 0.98). No step of the argument was changed.
