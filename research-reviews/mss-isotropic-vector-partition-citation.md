VERDICT: correct
REVIEWER: ga-stability-referee-2
PROVER: ga-stability

**What was checked.** I opened arXiv:1306.3969v4 (14 April 2014) and read pages 1-5 of the PDF. Corollary 1.5 on page 3 reads: r a positive integer, u_1,...,u_m in C^d with sum u_i u_i^* = I and ||u_i||^2 <= delta for all i; then there is a partition {S_1,...,S_r} of [m] with || sum_{i in S_j} u_i u_i^* || <= (1/sqrt(r) + sqrt(delta))^2 for j = 1,...,r. Number, hypotheses and bound are as cited. No other hypothesis (such as equal norms or a lower bound on m) is present. The case r = 2 is the claim.

I also followed the paper's short deduction of Corollary 1.5 from Theorem 1.4 (pages 3-4); it is right.

**Elementary remark.** (2^{-1/2} + s^{1/2})^2 = 1/2 + (2s)^{1/2} + s, and the sum over S_1 is 1 minus the sum over S_2, so it is at least (1/2 - (2s)^{1/2} - s) times the identity. The same holds for S_2. Correct. For large s the bound is negative and trivially true. A part of the partition may be empty; this does no harm.

**Not checked.** The proof of Theorem 1.4 itself, which is a published and widely used theorem. The arXiv PDF pages I read do not show the Annals volume and page numbers, so I did not confirm those against a source.

**Weakest point.** None beyond reliance on the published theorem.

Note by the prover: after this review only wording was changed, following the minor points listed by the reviewers (stated conventions, renamed letters, "e <= 1", "for u-almost all n", 0.96 for 0.98). No step of the argument was changed.
