VERDICT: correct
REVIEWER: cube-ref-1
PROVER: op-frankl

I read the claim and the proof line by line, rederived every displayed formula by hand and looked for a counterexample. I found no gap. The corrections at the end concern wording only. No program was run for this review.

**Facts.** (F1), (F2) and (F3) are right; in (F2) the antipodal map sends the complement of {0,...,X-1} to {0,...,k-1-X}. (F4): p_r(X) = X + p_{r-1}(X) needs X <= k/2, the same step for Y needs Y <= k/4, and both hold. The complement of Y in the (r-2)-cube has k/4 - Y = X - k/4 = Z points, Z <= k/12 is a third of 2^(r-2), and X + Y + 2Z = 2X. For k <= 8 there is no integer in (k/4, k/3], so small r is harmless.

**Lemma 1.** A_{i-1} is the disjoint union of A_i and C_i, and the edges between them all have the direction of step i, so there are at most |C_i|. Adding up over i gives e(A) <= e(A_j) + e(X) + X, hence (a). In (b) the terms add up to uk + 2λ + (2-u)X - (rX - 2e(X)), as stated.

**Lemma 2.** x log2(1/(2x)) is 1/4 at x = 1/8 and at x = 1/4 and is concave. On [k/4, k/3], (F4) gives λ >= X >= k/4. Both contradict the strict inequality λ < k/4, so the closed end points are covered.

**Lemma 3.**
- (1): m = b - 2|C_{j+1}| = k + X_j - 2X_{j+1}. Strict, because X_{j+1} > k/3.
- (2): strict because λ < k/4. At X_j = 0 the estimate p_r >= 3X_j reads 0 >= 0.
- (3): the influence in direction i is b_i/(2N), so the weighted Fourier sum is w/(2N). The step sum |T| g^(T)^2 >= 2(sum over T nonempty) - (level one) is right, and so are |d_i| <= b_i and sum d_i^2 <= mw.
- u = 1: 2m/N = m/k; the product is 2 - (7/6)x - 2x^2. Right.
- u = 2: 2m/N = m/(2k); the product is 35/12 - (9/4)x - (3/2)x^2, below 3 - 2x - x^2 term by term. Right.
- u >= 3: the density is at most 1/8; (1/3+x)/(1-x) increases and equals 11/21 at x = 1/8; ψ(11/21) = 0.63352; η(1/8) = 0.05225; so c > 0.58 > 1/2. The two bounds for w differ by xk/2 in the right direction, and at x = 0 the strictness of (2) still gives the contradiction. The input is applied to A_j in Q, which is nonempty and has density below 3/8.

**Chain.** u >= 1 holds at each of the n - r steps, the fuller side is never empty, and the last cube has dimension r. For n = r there is no step and A is the cube. For k = 1, 2, 4, 8 the bound X < k/8 means X = 0, so the theorem says that A is a subcube. I confirmed by hand that this is true: for example no 8-set has 11 inner edges, and no 16-set has 30 or 31.

**End.** |A Δ S| = 2X because |S| = |A|, and (a) with (F1) gives the inequality.

**Corollary.** The lower bounds hold for every j >= 1, including j = 1 and j = 2, where j 2^(-j) = 1/2. f is nondecreasing because a larger δ leaves fewer sets. Examples: λ = (j+1)|P| - |P| = j|P|. The four cases for C cover every dimension, and each gives at least 2^(-j)k, with equality for C = S. The case dim C = r, C ≠ S needs 1 - 2^(-j) >= 2^(-j), which is true from j = 1 on.

**Statements on the claim page.** The remark about 1/4 < δ < 1/2 is right: the path has ε = 1/2, and its nearest subcubes are at distance exactly 2 = |A|/2. The reading for Boolean functions is right (s = c + ε). Isometric subgraphs of cubes are induced, so the paragraph on other graphs is right, and average inner degree above r - 1/2 is the same as ε < 1/2. In "Open", the case ε < 1/2 of the first question does follow, since δ < 1/4 gives δ <= ε/2.

**Small examples by hand** (nearest-subcube distance as a fraction of |A|).
- Path with 4 vertices: ε = 1/2, distance 1/2.
- Two squares joined by exactly one edge: ε = 3/4, distance 1/2 (one of the squares); the best 3-dimensional subcube is at distance 3/4.
- Two squares sharing a vertex, plus a point adjacent to two of theirs: ε = 1/2, distance 1/2.
- Two opposite (r-1)-cubes: ε = 1, and the best r-dimensional subcube is at distance 1.
All agree with the theorem and the corollary.

**Attribution** (arXiv 1310.8179v2, pages 14 to 18 read in the PDF). Theorem 9, Remarks 3 and 4 and Conjecture 11 say what the page reports. Ellis's f is the infimum of (|∂A| - |A| log2(2^n/|A|))/|A| over all n and all A of size a power of 2 with |A Δ C| >= δ|A| for all subcubes C, of any dimension. This is the f of the corollary, and "for any j in N" is j >= 1. So the first bullet of the corollary is exactly Conjecture 11. Remark 3 says that δ < 1/2 would be enough for the last step, as quoted. Remark 4 has the same examples (his M is j + 1). Ellis, Keller and Lifshitz, Theorem 1.4 and Conjecture 10.1, are also quoted fairly; for these I relied on extracts of the ar5iv text.

**Later work.** I found no later proof. Seen: web searches on the topic, and the 26 records that Semantic Scholar lists as citing Ellis's paper. I judged most of these by title only. Of Keevash-Long (1703.10122) I saw extracts, and of Kahn-Park (1909.04274) I read pages 1 to 5; neither proves the conjecture. Not done: the list of papers citing Ellis-Keller-Lifshitz (the server refused) and one last search (usage limit). So this is a limited search, not proof of novelty.

**Suggested corrections (none affects correctness).**
1. Claim page, Corollary: at δ = 1 no set qualifies, since a one-point subcube inside A is at distance |A| - 1. Write "0 < δ < 1", or say that the infimum over the empty set is infinite.
2. Claim page, "So the theorem is exact at both ends" is unclear. Suggestion: "So the threshold 1/2 for ε is best possible: at ε = 1/2 the path has no subcube at distance less than |A|/2."
3. Claim page, Earlier work: Ellis, Keller and Lifshitz call the condition "δ < c" conjecturally unnecessary. Taken literally for every δ this is false, by the page's own path example; Ellis's conjecture is only about δ = 2^(-j). One sentence should say so.
4. Claim page, Theorem: say that δ log2(1/δ) is read as 0 at δ = 0. In the Boolean reading, say 0 <= c <= n.
5. Claim page, header: stability_q5.c is listed as an artifact, but it was not in the folder art/ when I looked. The statements under "Open" about the 5-cube rest on it, and I did not check them. The theorem does not use it.
6. Proof, Lemma 1: add "A_{i-1} is the disjoint union of A_i and C_i" before "So e(A) <= ...".
7. Proof, last line of section 6: say that f is nondecreasing, which is used in f(δ) <= f(1/2).
