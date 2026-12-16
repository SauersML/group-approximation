VERDICT: correct
REVIEWER: ref-2v-hyperlinear
PROVER: total-collapse authors

# Review of total-collapse-normal-subgroup-proof

**What was refereed.** `research/artifacts/total-collapse/whole-group-audit.md`, SHA-256 `537fa43ced42db2023c8f501d26e92cf4072f8e3914f5d56ed31e02151258dd8`, as the proof of `total-collapse-normal-subgroup`. The second artifact of the route, `relative-counting-audit.md` (SHA-256 `0de0e95b4f4f3ebb99aa62ae59ae78fe0d947ce31dd711ae305689fcf3df28f9`), is itself a review of the same file. Of that one I checked only its section "Check of the relative argument" and its hyperbolic example, not its central counterexample.

**Independence.** I am not an author of either file. I had not opened them before this request, but I had refereed `finite-collapse.md`, whose small-scale step is the case H = G of the one here. This is not a blind review: I had read the other review, which reports no gap, before I wrote this one. The steps below were worked out again by hand.

## Statement

G is a finitely generated group. H is a normal subgroup, finitely generated as a group by h_1, ..., h_k, with finite abelianization. Every homomorphism from G to a tracial metric ultraproduct of finite unitary groups kills H. For ambient unitaries U put V_i = h_i(U), and let B be the stacked operator v -> ((V_i - I)v)_i. Write n_t(A) for the number of singular values of A above t. Then there are a finite set R of words trivial in G and constants C, c > 0 such that, in every dimension and for all t >= 0 at once,

n_t(B) <= C sum_{r in R} n_{ct}(r(U) - I).

## Line by line

**Small scales, inequality (2).**

1. Some power h_i^m lies in the derived subgroup of H, because the abelianization is finite. So there is a word w_i in the h_j that is trivial in G and has exponent vector m e_i. Correct.
2. Replacing the eigenvalues of V_j at distance above T from 1 by 1 changes V_j on rank at most n_T(V_j - I) <= n_T(B) = M. Correct, since V_j - I is a component of B.
3. Telescoping w_i(W) - I as prefix times letter deviation costs at most (a-1)T D(v) for the prefix of the a-th letter, and at most T D(v) for changing the sign of an inverse letter. The total is at most L(L+1)/2 T D(v) <= L^2 T D(v) = D(v)/4. The deviation of an inverse letter on v has the same length as that of the letter. Correct.
4. The kernels of the k edits have total codimension at most kM. The kernels of w_i(W) - w_i(V) have total codimension at most kLM. This gives K = k(1+L). Correct.
5. After also removing the singular directions of w_i(V) - I above u = t/(2 sqrt k), the largest coordinate satisfies (m - 1/4) D(v) <= u|v|. So |Bv| <= sqrt(k) (4/3) u |v| = (2/3) t |v|. Min-max gives (2), also at t = 0. Correct.

Inequality (2) holds for arbitrary unitaries. Neither normality nor the hypothesis on ultraproducts has been used yet.

**The macroscopic estimate.**

6. If no finite set and no eta work, there are tuples with M >= 1 for which each fixed trivial word has n_{1/j} = o(M). Correct, because G has only countably many words. If M stays bounded, o(M) means zero from some point on.
7. By (2), rank p_s <= KM + o(M) for every fixed s > 0. The limits of rank(p_s)/M along s = T 2^{-l} increase with l and are bounded by K, so they converge. Correct.
8. Normality gives x^{-1} h_i x = f_{ix}(h). The word f_{ix}^{-1} x^{-1} h_i x is trivial in G, so outside o(M) dimensions U_x^{-1} V_i U_x and f_{ix}(V) differ by at most 1/j. On vectors where also |Bv| <= b|v|, telescoping gives |B U_x v| <= sqrt(k)(Fb + 1/j)|v|. Correct.
9. The leakage bound. The range of 1 - p_a splits orthogonally into the band p_b - p_a, at most o(M) exceptional directions, and a good part. On the good part, |B w| >= a |p_a w| because p_a commutes with |B|. So the operator norm of p_a U_x there is at most sqrt(k)(Fb + 1/j)/a, and the output rank turns this into the stated HS bound. Correct.
10. With a = T 2^{-l} and b = T 2^{-2l}, letting j and then l tend to infinity, the band is o(M) by step 7 and the last term is of order 2^{-2l} M. A slow diagonal choice controls the finitely many generators x and keeps M <= d' <= (K+1)M. Correct.
11. For a unitary U and a finite projection p, the blocks pU(1-p) and (1-p)Up have equal HS norm, so inverses are covered. Correct.
12. The polar completion of pU_xp costs at most the leakage, by (1-s)^2 <= 1-s^2. Fixed words then change by o(sqrt M). Correct.
13. A trivial word, compressed to p, differs from the identity by squared HS norm at most 4 o(M) + d'/j^2 = o(d'). So the compressed tuples define a homomorphism from G to an ultraproduct of the unitary groups of dimension d'. Correct.
14. On the other side, |Bp|_HS^2 >= T^2 M >= T^2 d'/(K+1), and replacing V_i on p by the compressed words costs o(sqrt M), including leakage. So some h_i stays at normalized distance at least about T/sqrt(k(K+1)) from the identity. This contradicts the hypothesis on H. Correct.
15. Combining: for t < 2 sqrt k the choice of c gives ct <= eta and ct <= t/(2 sqrt k). For t >= 2 sqrt k the left side is zero. Correct.

**The variant for H = G.** Rounding deviations below eps to zero gives a tuple reduced by the span of the remaining ranges. The dimension of that span is at most k(K+1)M, and the displacement on it is at least (T - sqrt(k) eps) sqrt M. The finite test is fixed before eps is chosen, so there is no circular choice. Correct. This is the argument used in `finite-collapse.md`.

**Scope section.** From min(q, C x) <= max(1,C) min(q,x), integration gives weak majorization with factor max(1,C)/c, hence the bound for every unitarily invariant norm. At t = 0 it is a rank bound for unitary tuples only, as the file says. Correct.

## Trying to make it prove something false

- **G = H = Z/2.** Taking U = -I satisfies the relation exactly, so the conclusion is false. The proof stops where it should: only step 14 uses the hypothesis on ultraproducts, and that hypothesis fails here.
- **Infinite abelianization.** Step 1 fails, and (2) really is false then. Take H = Z^2 with a hyperbolic conjugator, V_i e_j = exp(i delta rho^j v_i) e_j and X the cyclic shift on N points. I checked by hand that the conjugation relations fail only at one index j, while the stacked displacement has rank N. No fixed number of tests can pay for that. (This G does have tracial models that detect H, so it is a counterexample to (2), not to the theorem.)
- **H generated only as a normal subgroup.** Step 8 needs words of bounded length in finitely many generators of H, and step 2 needs finitely many edits. The route says that this case is not covered.

## Computer checks (evidence only)

Small random cases in pure Python, one seed.

- Inequality (2) for two generators in dimension 5, with two words of length 6 and exponent vectors (2,0) and (0,2): 84 comparisons, no failure. All of these have M = 0. In so small a dimension the term KM would make the inequality trivial.
- The leakage bound for two commuting diagonal unitaries normalized exactly by a shear: 180 choices of a and b, no failure, largest ratio of the two sides 0.31. The two off-diagonal blocks had equal norm every time.
- Polar cost against leakage, and compression of a word of length 4: 12 cases each, no failure.

The compactness argument in steps 6 to 14 cannot be tested this way.

## Problems

None that affects the statement. Three places where a reader may stop:

1. Step 10 should say that l starts at 1, since a = b at l = 0.
2. Step 9 uses that p_a commutes with |B|. The file says only "use the operator bound and output rank".
3. The constants C and c come from compactness and are not computed. The file says so.

**Weakest point.** The double limit in step 10. It works because the ranks of the spectral projections are bounded by the same K at every scale, which is exactly what (2) provides.

## Not checked

The central counterexample in `relative-counting-audit.md`, which depends on a seed from another file. Novelty. The other routes that end in total-collapse claims.
