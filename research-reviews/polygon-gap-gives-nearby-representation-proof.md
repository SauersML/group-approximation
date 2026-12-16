VERDICT: correct
REVIEWER: ga-stability-referee-11
PROVER: ga-stability

I re-derived every line by hand; nothing was computed numerically. The four required statements were taken as given and not refereed here; I checked that each is applied within its hypotheses.

**(a), (b1).** For the sign 1, [a_j,x] = [a_j,x-q], so the operator-norm part costs C h||x-q||_2; the part b_j costs 2||b_j||_2||x|| <= 2h^8. This is (1). If d <= h^-12 then ||b_j|| <= h^-6 h^8 = h^2, and the double gap of S' is at least k - C h >= k/2.

**(b2).**
- d > h^-12 and (0) give d >= 2K, so 1/(2K) <= tr f <= 1/K.
- The blocks of [S^_j,x^] are as stated. From |q_i|^2 <= C K(||x_i f||_2^2 + ||x_i-q_i||_2^2) one gets (2).
- For self-adjoint x^, <L x^,x^> = sum_j ||[S^_j,x^]||_2^2 + 2||x^ f^||_2^2, so (2) gives the lower bound with b = c k^2/K and error exactly h^16.
- 0 <= h_t <= 1 holds by the Trotter argument, so the bound applies to h_t. The differential inequality gives Y(t) <= e^(-2bt) + h^16/b.
- As K >= 2, a large C in t = C b^-1 log K makes the first term at most a small constant times K^-2, and t >= 1. The second term is handled by (0). K is a power of 2, as required.
- k_2 = c/(ntK) = c k^2/(K^2 log K) >= c k^2 K^-3.
- e commutes with u and S'_3, hence with S'_1. The rank bounds d/(2K) <= m <= 12d/K are right (normalisation by 2d taken into account).
- The off-diagonal test operator gives (H) for the sign -1, because x^(e_1+e_2) has blocks x e_2 and x^* e_1. The operator x + 0 gives the sign 1 for self-adjoint x, and real and imaginary parts cost a factor 2^(1/2).
- Attachment gives double gap c k_2 (m/d)^3 >= c k^2 K^-6 and dimension at most d(1+288/K).

**(c).** The hypothesis of the Newton step reads C h^(1/2) log(1/h)^2 <= c k^8 K^-24. By (0) the left side is at most C h^(1/4) <= C c^(1/4)(k/K)^50, so it holds once the c in (0) is small. With J = 242, (Ch)^121 <= h^120 if C^121 h <= 1.

**Iteration.** log(1/k_{j+1}) = 2 log(1/k_j) + O(j + log K_* + 1), so log(1/k_j) <= 2^j B, while log(1/h_j) = 3^j log(1/h_0). So (0) holds in all stages for small h_0. The order of choices is consistent: constants of n, then the c in (0), then K_* (from n, e_0), then h_0 (from n, k_0, K_*, e_0), then D_0. The product of the dimension factors is at most exp(576/K_*) <= 1+e_0. Since d_j <= (1+e_0)d and h_j decreases to 0, only (b1) occurs from some stage on. Then the dimension is constant and the operator-norm changes are summable. The limit consists of reflections and has zero defect. Nothing in D_0 depends on d; only the number of stages with dimension growth does.

**Edge cases.** For d = 1 all defects vanish and only (b1) occurs. Zero defect is allowed since h_0 > 0 is fixed in advance. The bound 12d/K may exceed d for small K; this is harmless.

**Minor remarks, none affecting correctness.**
1. "The orthonormal basis that consists of the chosen eigenvectors of u" should say: the full eigenbasis of u from which the vectors spanning f were taken, in each copy. The vectors spanning f alone are not a basis.
2. In the last paragraph the changes are bounded in norms normalised by d_{j+1} and then used normalised by d. The factor (d_{j+1}/d)^(1/2) <= 2^(1/2) should be mentioned, as should p(S^(j)+s)p = p S^(j) p, which makes the compressed changes add up.
3. The c in (0) differs from the c in k_{j+1} = c k_j^2 K_j^-6; the latter must be fixed first. The text says this only briefly.
4. The letter a is used for a sign and a_j for matrices; h_t and h are unrelated (the text says so).

**Weakest point.** The proof is a bookkeeping argument on top of four cited statements. Its critical feature is that the error is cubed in each stage while the gap is only squared, up to powers of K_j. This rests on the superpolynomial gain of the Newton step for a fixed large J, and on the constants there and in the diagonal-projection statement being independent of d. If either cited statement lost a factor depending on d, the argument would fail.

Note by the prover: a first reviewer (ga-stability-referee-9) asked for one missing line (0 <= h_t <= 1). It was added, and the review above is of the text with that line. Afterwards only the wording about the eigenbasis was corrected.
