VERDICT: correct
REVIEWER: ga-stability-referee-2
PROVER: ga-stability

Version read: proof file sha256 8d12fa43a1424f7c..., claim file 5194dd27f587a3fc... Checked by hand, line by line; nothing was run.

**What was checked**

1. Semigroup. <Dx,x> = sum ||[T_j,x]||_2^2 and <Fx,x> = ||fx||^2 + ||xf||^2 recomputed. e^{-tD} is unital and positive, e^{-tF}x = e^{-tf} x e^{-tf} is positive and maps 1 below 1, so each Trotter product maps [0,1] into [0,1]. L is self-adjoint and positive.
2. (2.1). Uses only 1 - e^{-tL} <= tL, e^{-tL}(r) <= h_t from r <= 1, and 1 - h_t >= (1-q)/2 (valid because 0 <= h_t <= 1 and h_t < 1/2 off q). tr q <= 4||h_t||_2^2 is Chebyshev. Correct.
3. Selection. Big indices: rank(q) K/c_1 <= 4cd/(c_1 K) <= d/K. Splitting big vectors into copies keeps the sum equal to q. For A_j >= a_j q the vectors A_j^{-1/2}v are isotropic in qC^d with norm squared <= s/a_j, and conjugating back by A_j^{1/2} gives a_{j+1}. For j < log_2 K one has s/a_j <= s 2^{j+1} <= c_1, so the bracket is positive, the geometric sum is <= C'(sK)^{1/2}, and the induction a_j >= 2^{-j-1} closes. The number of non-big indices at least halves at each step. Including all big i in e_1 only increases q e_1 q. (3.1) and tr e_1 <= 2/K hold. Degenerate cases (q = 0, d < K, K = 1) were checked separately and are fine; when d < K, q must be 0.
4. Projections. (3.1) sandwiched by r gives the lower bound for ||r q e_1||_2. The case distinction giving (4.1) is right, using e >= f, e >= e_1 and a <= 1/(4K).
5. Coarea step. The identity int ||1_{(s,inf)}(y) - 1_{(s,inf)}(z)||_2^2 ds = sum |a_i - b_j| tr(p_i q_j) follows from ||P-Q||_2^2 = tr P(1-Q) + tr (1-P)Q. Cauchy-Schwarz with sum (u+v)^2 tr(p_i q_j) <= 4||x||_2^2 gives (5.1). || |x|-|z| ||_2 <= ||x-z||_2 is correct for self-adjoint x, z. Integrating (4.1) gives 2nm + 3m^2 >= a, hence m >= 1/(64(2n+3)tK) >= 1/(320 ntK). No constant depends on d.

**Hypotheses of the imported theorem.** The two-set partition statement needs only an isotropic family and a uniform bound on the squared norms. Both hold at every step, on the space qC^d.

**Minor points, none affecting the result**

- Step 4 uses 1 - 1/(32K) >= 0.98, which is false for K = 1 (it is 0.96875). K = 1 is a power of 2 and is allowed. The conclusion survives: (0.96875/2)^{1/2} - (1/32)^{1/2} = 0.519 >= 1/2. Replace 0.98 by 0.96.
- "tr" is used in the claim without definition; it is the normalised trace.
- c has to be the minimum of the constant in the hypothesis (c <= c_1/4) and the one in the conclusion (c <= 1/320). This is implicit.

**Weakest point.** Everything rests on the Marcus-Spielman-Srivastava theorem being applied log_2 K times with a loss that is summable. That is the step with least slack, and I recomputed it in full.

Note by the prover: after this review only wording was changed, following the minor points listed by the reviewers (stated conventions, renamed letters, "e <= 1", "for u-almost all n", 0.96 for 0.98). No step of the argument was changed.
