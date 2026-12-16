VERDICT: correct
REVIEWER: frankl-ref-const
PROVER: frankl-pr3

Every line of the proof was re-derived by hand, and the inequalities were tested by machine. No gap was found. The literature check did find something: the statement with an unspecified constant already follows from a published theorem (see the end).

Checked by hand

- (0): b_i and |d_i| are the sum and the difference of |L∖S| and |S∖L|, so 2 s_i = b_i - |d_i|. For equal halves both differences have the same size, so the choice of S does not matter.
- Step 0: |X_i^+ ∩ X_i^-| = q - s_i. The bound e(p+q) >= e(p) + e(q) + min(p,q) needs optimal sets that are nested. Initial segments of the binary order are (Harper, Bernstein, Hart), and p, q <= 2^(m-1), so they fit in the two facets. The induction goes through. An empty node has tau = 0 and all s_i = 0, so the recursion tau(X) >= tau(X_i^+) + tau(X_i^-) + s_i(X) also holds there, and Step 1 may split empty nodes.
- Normalisation: b_j = 2^(n-1) p_j and |d_j| = 2^(n-1) |g^({j})|. For a node A_z of depth |K|, |d_j(A_z)| = 2^(n-1-|K|) |g_z^({j})|, and the sum over the 2^|K| nodes gives 2^(n-1) E_z |g_z^({j})|. The b_j(A_z) add up to b_j(A) because j is not in K.
- Step 2, law of K: given U_j = t <= s_j, another coordinate l comes before j exactly when U_l <= s_l and U_l < t. This has probability min(t, s_l), independently over l. Ties have probability 0. The fixed-order bound holds for every outcome, hence for the average; the empty choice gives V >= 0.
- Step 2, estimate: P(S in K) <= t^|S|, and Cauchy-Schwarz is applied to z and K together. (t/delta)^|S| <= t/delta for S nonempty and t <= delta. Bonami-Beckner is used as sum rho^(2|S|) w^(S)^2 <= (E|w|^(1+rho^2))^(2/(1+rho^2)) with rho^2 = delta, which is the right exponent. delta/(1+delta) = 1/(1/delta + 1) = 1/(2+2L), so the exponent is L/(1+L). The integral of kappa (t/delta)^(1/2) over [0, s] is (2/3) s kappa (s/delta)^(1/2) = (2/3) s.
- Signs in (2): s_j is replaced by its lower bound 1/(e(1+2L_j)) in the positive term and by 1 in the negative term. Both go in the right direction, and the two terms are separated before this is done.
- Step 3: the integral of t^|S| is 1/(|S|+1), and 2/(1+t) = 1 + (1-t)/(1+t). The integral of exp(-L(1-t)/2) is at most min(1, 2/L). 2/L <= 5/(1+2L) holds exactly when L >= 2, and 1 <= 5/(1+2L) exactly when L <= 2. So the constant 5 is right.
- Step 4: 1/(3e) times 1/5 is 1/(15e). 1 - mu^2 >= 1 - |mu| = min(|A|, 2^n - |A|)/2^(n-1).
- Degenerate cases: p_j = 0 is dropped consistently (it stays 0 in every node). p_j = 1 gives L = 0 and delta = s = 1, where Bonami-Beckner is Parseval. n = 1, k = 0, A empty and A full are fine.

Checked by machine (tau, b_j, d_j, p_j computed from the definitions)

- All sets for n = 1, 2, 3, 4 (65536 sets for n = 4) and 2160 random sets for n = 5: (0), the normalisations, e(k) - e(A) >= tau(A), and (1), (2), (3) and the final statement. No violation. For nonempty sets the smallest value of (|∂A| + sum |d_i| - b(k))/k was 1. The smallest ratio of the right side of (3) to Var g was 2.07 for n = 4. For n <= 4 the values e(k) were found by brute force. Superadditivity was tested for all sizes up to 600 + 600.
- Step 1 for every ordered set of coordinates: all sets for n <= 3, a sample of 60 for n = 4. Exact arithmetic, no violation.
- Step 2 with the stated law of K, integrated exactly piece by piece in t, for all sets with n <= 3 and 1500 random sets with n = 4: V is at least the average, and each coordinate contributes at least s_j(p_j/3 - |g^({j})|). The pointwise bound in t was tested on a grid. A simulation of the random order agreed with the integral on four sets.
- The example behind the remark on 3/4 was rebuilt: dimension 6, |A| = 32, all d_i = 0, tau = 12, |∂A| = 72, b(32) = 32. So a bound 2 tau(A) >= c|A| - sum |d_i| forces c <= 3/4, as the section Meaning says.

Section Meaning

It claims no more than is proved. One sentence should be updated: "We do not know whether a statement of this kind has been published."

Is it known? With an unspecified constant, yes, as a short corollary of Ellis, Keller and Lifshitz, "On the structure of subsets of the discrete cube with small edge boundary" (Discrete Analysis 2018:9, arXiv 1612.06680), Theorem 1.5: if |A| = k and |∂A| <= b(k) + l, then |A Δ G| <= C l for some copy G of the lexicographic initial segment of size k, C an absolute constant. For k <= 2^(n-1) this G lies in a half-cube, so |d_i(G)| = k for some i, and hence |d_i(A)| >= k - |A Δ G| >= k - C l. With l = |∂A| - b(k) this gives

    |∂A| - b(k) + max_i |d_i| >= max(l, k - (C-1) l) >= k/C.

This is even stronger in form, with the maximum in place of the sum. By their Remark 9.1 the proof there gives C = 2^(6·2^360), reducible to 2^360, and they conjecture C = 2, which would give the constant 1/2 here. What this proof adds is the reasonable explicit constant 1/(15e) and a short argument by a different route. The claim should cite that paper and say this. The paper was read in an online HTML version through a page-reading tool, so the theorem and remark numbers should be checked against the published text. The searches were short; no source with the sum of the |d_i| or with a comparable constant was found.

Weakest point

The proof itself: the existence of nested optimal sets in Step 0 is used without a source; it is standard, and naming the binary order would settle it. The result: its novelty, which is limited to the constant and the method.
