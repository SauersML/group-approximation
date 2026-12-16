VERDICT: correct
REVIEWER: referee-15
PROVER: ga-stability

Taken as given: `two-orbifold-heat-flow-newton-step`, `two-orbifold-gap-attachment`, `diagonal-projection-catches-almost-central-operators`. `two-orbifold-edge-surgery` was refereed separately (correct). Every line was recomputed by hand; the recursion for (0) was also evaluated numerically.

**(a) Two cases.** d <= h^-40: part 1 of the surgery claim gives def <= h and winding 0; the double gap k is kept. d > h^-40: ||q_j||_2 <= 2||X-1||_2 <= 2h^8, for S_j in G_1, for U r_2 U^*, and for U in the HNN case. Correct.

**(b) Gap repair.** d_+ >= 2K follows from (0), so 1/(2K) <= tr f <= 1/K. The blocks of the commutator with S^_j = S_j+ (+) w_jS_j+ are, up to signs, unitary factors and adjoints, [S_j+,x_i] and S_j+y - w_jyS_j+. Compression to C^d commutes with S_j (+) S_j'' and costs C h^8. The remaining blocks have 2-norm <= C h^8 because ||x^|| <= 1. (1) follows with C K k^-2. <Lx^,x^> = sum ||[S^_j,x^]||_2^2 + 2||x^f^||_2^2 for self-adjoint x^, so <Lx^,x^> >= g||x^||_2^2 - h^16 with g = ck^2/K. 0 <= h_t <= 1 since e^{-tL} is positive and L(1) = 2f^ >= 0. The differential inequality is right. Y(t) <= c'K^-2 needs h^16 <= c k^2K^-3, which (0) gives. tK <= C K^3/k^2, hence k_2 >= c k^2K^-3. Ranks: tr e <= 1/K + 2/K in dimension 2d_+, so at most 6d_+/K, and m <= 24d_+/K. e commutes with b_+(B). (2) implies (H) for a = w by off-diagonal x^ (all x) and for a = 1 by x (+) 0 (self-adjoint x, then all x, because ||[S,x^*]||_2 = ||[S^*,x]||_2 = ||[S,x]||_2). The attachment gives gap c k_2(m/d_+)^3 >= c k^2K^-6; the defect and the winding are unchanged because z = 0. Correct.

**(c) Correction.** The hypothesis C'(Ch)^(1/2) log(1/Ch)^2 <= k_3^4 = c k^8K^-24 follows from h <= c(k/K)^200, because h^(1/4) <= c^(1/4)(k/K)^50. J = 602 gives (Ch)^301 <= h^300 once C^301 h <= 1. Since J is fixed, the constant depends only on G and the cut. Correct.

**Exponents in (0) and the iteration.** log(1/k_j) <= 2^jA, log(1/h_j) = 3^j log(1/h_0), and the condition is log(1/h_j) >= log(1/c) + 200(log(1/k_j) + log K_j). The quotient of the right side by 3^j tends to 0, so one h_0 suffices for all j. No circularity: the c in the gap recursion and all other constants are fixed before the c in (0); K_* depends on e_0 only; A on k_0 and K_*; h_0 comes last.

**Convergence and the bound (1+e_0)d.** d_j <= d exp(sum h_i^16 + 2C/K_*) <= (1+e_0)d, with K_* >= C/e_0^2. As d_j <= 2d and h_j -> 0, the case d_j <= h_j^-40 holds from some stage on; from then on there is no surgery and no attachment, the dimension is constant and sum h_j^(1/2) converges. The limit has def_2 = 0. Total change <= C sum(h_j^(1/2) + K_j^(-1/2)) <= e_0. Correct.

**Slips, all harmless.**
1. The generating sets are not named. The attachment claim uses special generating sets, the Newton step any fixed ones. One must fix those of the attachment claim once and for all, before the constants. The same holds for the claim page.
2. Part (b): "the representation of G_1" is used in the sense of the attachment claim, where G_1 is not virtually cyclic. This should be said. Exchanging the names in an amalgam only changes the sign of the winding, so nothing depends on it.
3. "Size of the change": the factor is (1+h^16)(1+C/K_j), not 1+h^16+C/K_j; absorbed by C.
4. The 2-norms are normalised by d, d_+, 2d_+ and d_j in different places; all ratios are at most 4.
5. In (2), x^(e_1+e_2) means x^ times the block sum of e_1 and e_2 in the two copies; for w = 1 there is only e_1.
6. (c): the final double gap is k_3/2, so the c in "c k^2K^-6" changes by a factor 2.

**Weakest point.** All analytic content sits in the given Newton step; here the delicate place is part (b), the passage from the double gap of (r,U) to hypothesis (H) after dimensions were added. It works because the surgery error h^8 is far below every power of k/K that occurs, which is what (0) guarantees.

**Dependency.** After finishing I saw that referee-14 found a gap in the proof of `two-orbifold-gap-attachment` (normalisation of the scalar l for a = w trivial on G_1). It concerns that proof, not the statement used here: I checked Repair 1 there (keep l inside the H-block y' = y + l and use only |l|(m/d)^(1/2) <= C d_1), and it gives the claim with exponent 3. Even with the exponent 7/2 the argument here would survive: the gap becomes c k^2K^(-13/2), and h <= c(k/K)^200 and the iteration absorb this. The dependency must still be repaired before this result is called proved.

**After this reading** the slips listed above were repaired in the text by the prover; the repairs change no argument.
