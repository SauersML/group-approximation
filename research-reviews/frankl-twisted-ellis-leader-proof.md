VERDICT: correct
REVIEWER: frankl-ref-three
PROVER: aop-frankl

Checked by hand.
- Midpoint inequality (1): from e(p+q) >= e(p) + e(q) + min(p,q), p + q - 2min(p,q) = |p - q|, with denominators 2^N and 2^(N+1) handled correctly.
- (a): G is 1 on C, 0 on N, -1 elsewhere; sigma = phi psi is even with the same support as phi; f_1, f_2 are even with values ±1; densities beta ± e/2. I(f) = I(G) + I(phi) by parity, parallelogram law for f_1, f_2, and I(phi) - I(sigma) = -sum_j E[phi phi^j 1{psi ≠ psi^j}] because phi^2 = sigma^2. So identity (2) is exact. The condition beta + |e|/2 <= 1/2 is exactly what the antipodal bound needs for both sets, the linear parts of g average exactly, and (1) with |x - y| = |e| costs |e|. The constant 1 in front of |e| is right.
- (b): only direction l counts for psi = x_l, E[phi(x)phi(x^l)] = sum over odd S of f^(S)^2 (1 - 2·1{l in S}), and the hypothesis is |b_l| <= m (which forces beta <= 1/2).
- (c): Parseval with f^(empty) = -m, sum a_i(1-a_i) <= 2m^2, a_l <= 1 - m from the two half means. If a_l > m, concavity gives a_l(1-a_l) >= m(1-m) >= 2m^2 for m <= 1/3, so equality, m = 1/3 (as m > 0), beta = 1/3, not dyadic. Then the display, with the level-one terms -sum a_i^2 + 2a_l^2 correctly moved, and g >= 2 on [1/3,1/2]. The final strict inequality uses B > 0 and a_i <= m < 1, in both cases i = l and i ≠ l. If O = 0 the argument still gives a contradiction, so the strict "less than half" is right. beta = 1/2 (m = 0) is excluded in the statement and is needed there.
- g >= 2 on [1/3,1/2]: the recursion, exit into [1/2,1] where F(z) >= 2(1-z), and the fixed point 1/3. Correct, y = 1/2 included.

Computed exactly in integers.
- n = 1, 2, 3, 4: identity (2) for all sets and all odd psi (2, 4, 16, 256 of them); (a) whenever its hypothesis holds (1936 cases for n = 3, 6801664 for n = 4, more than half with e ≠ 0); (b) for all sets and all l with |b_l| <= m. No failure. For n <= 3 inequality (a) is an equality in every admissible case, and for n = 4 in 2844928 cases, so no constant in it can be off.
- n = 5: 10^6 random pairs (set, odd psi), no failure.
- (1) for all p, q <= 2^7 with segment boundaries counted directly; equality in 1923 of 16641 cases.
- The display in the proof of (c) for 1500 random sets with n = 4 (4691 admissible pairs (set, l)): holds, minimum slack 0.

"Meaning". For A = -A, phi = 0 and (a) is the antipodal bound. The statement that no function satisfies the hypotheses of (c) for n <= 4 is confirmed by my own exhaustive search (for n = 4 there are 48 sets with I + B = 2, all with B = 0). I extended it to n = 5: none either. The paragraph says openly that (c) may be empty. It claims no more than is proved.

Weakest point. The value of (c), not its truth: it is a statement about functions of which none is known. Moreover Theorem 2 of Long (https://hexagonmath.org/2612.01185, not refereed here) says that I + B <= 2 forces B = 0 for 17/48 <= beta < 1/2, so (c) can only say something for 1/3 <= beta < 17/48. "Meaning" should mention this; leaving it out makes (c) look wider than it is, but nothing stated is false. The two sentences that refer to frankl-dense-one-third-via-boundary-bias and frankl-boundary-bias were checked without reading these nodes: the first by rederiving I + sum b <= 2 from Theorem 1.3 of Karpas (arXiv 1708.01434), the second under the reading that frankl-boundary-bias asserts I + B >= 2 in this range.
