VERDICT: correct
REVIEWER: flat-matrices-referee
PROVER: ref-2v-kazhdan

This review describes `proof-repaired.md` (sha256 33126fa4...bd3214f) together with steps 2 and 3 of `wreath-products-of-hyperlinear-via-thinned-lamps.md` (sha256 3b75829c...cdc628caa), which it uses.

**History.** I first read `proof.md` and gave the verdict `correct after small repairs`; no step failed. I asked for two things, and both were done.
- *R1.* N, p and rho change with q, so the constants in the trace estimate must be shown not to depend on q. Done: step 4 states the two bounds as (2) and says that they depend only on m.
- *R2.* The borrowed ending used "embeddable", which the other page defines only for separable predual, and an ultraproduct does not have one in general. Done: the new step 5 works with matrices and a section W -> G, and no theorem about L(W) is used.
- *Cosmetic.* The sequence index is now l, the mean in step 1 is of chi((b-b')y), and the text says that u_l(1) is replaced by 1. All done.

I suggested both repairs and supplied the bounds in (2), so on those two points I checked text that follows my own suggestion. The rest was written without me.

**What has to be proved.** For countable hyperlinear A, H: for each finite subset of W = A wr H and each eps, a map from W to unitary matrices that is almost multiplicative and almost orthogonal on that subset, as in statement.md.

**Checked by hand, line by line.**
- *Step 1.* Orthonormality, the count n^2, trace preservation, and F(m)_(ii) = tau(m) for every matrix m.
- *Step 2.* tau(P) = 1/q, and formula (1). Direct check for n = 1, for q = 1, and for n = 2 with diag(1,-1) and diag(1,i).
- *Step 3.* The amplification: if Re z <= 1-d and |z| <= 1, then |(1+z)/2|^2 <= 1 - d/2. The three listed facts, the third from |p u_h p|_2^2 and (1).
- *Step 4 and the borrowed steps 2 and 3 (K = 1).* rho exists by the universal property, and rho(a^x) = 1 + p_x(u_a - 1). The trace estimate was rederived in full. It uses only the three facts, with the second extended linearly to the span of the u_a, and only pairs of places. The
  bounds (2) are right: a single place contributes exactly -t or 0; each other set contributes at most 4t^2 <= 2^(m+2) t^(3/2) (as t <= 1) or 2^(m+2) t^(3/2); and there are at most 2^m sets.
- *Step 5, limits.* For fixed lambda the total error is at most k 2^(2m+2) t^(3/2) = lambda 2^(2m+2) q^(-1/2) -> 0, so the k-th powers tend to 0 or to exp(-lambda s), and exp(-lambda s) <= exp(-lambda) if s >= 1. So lambda is chosen first, then q, then l.
- *Step 5, matrices.* The elements g_w and the words are fixed before lambda, q and l, so the finite set of elements g_w g_w' g_(ww')^(-1) and g_w g_w'^(-1) is known when these are chosen. The matrices rho_l(g) are unitary, because P_l commutes with V_l(a). They represent rho(g) in N, so
  the traces converge along the ultrafilter as stated, and k-th powers are continuous. Tensor powers multiply factor by factor. Finitely many conditions on l hold together for some l. The formula for |x - y|_2^2 then gives both conditions of the definition, for maps defined on all of W.

**Remaining problems.** None that needs a repair. One optional remark: the borrowed step 3 refers to its own "(1)", which is tau(p_x p_y) = t^2, that is, the third fact of step 3 here, and not formula (1) here. Its "(3)" is replaced here by (2).

**Attempts to break it.** A trivial: the result is H. H trivial: one place, trace (1-t)^k -> exp(-lambda), and the result is A. A = H = Z/2: the commutator of lamps at two places has s = 0 and trace 1 - O(t^(3/2)), as needed. Without the flattening, a diagonal m gives |pmp|_2^2 = 1/q and the
proof collapses, so step 1 is really used. For K != 1, tau(p u_k p u_k*) = t^2 != t, so p does not commute with u_k, as the last paragraph says. Unrestricted products are not reached. I found nothing false that the argument would also prove.

**Weakest point.** The proof is not self-contained: the reader has to go through steps 2 and 3 of the other page with p, u_h and u_a read in the new N. Everything needed there is supplied. If that page changes, this proof has to be looked at again.

**Sources and searches.** `proof-repaired.md` uses no published theorem. In the first round I opened Pestov, arXiv:0804.3968: Theorem 3.6 and Remark 3.7 agree with the definition in statement.md, and Theorem 8.5 is quoted correctly on the other page (it is no longer used).
One web search, in the first round: "wreath products of hyperlinear groups hyperlinear sofic acting group metric approximations". Its results (Hayes-Sale, arXiv:1608.02610, and later papers; search summaries only, papers not opened) assume H sofic or amenable; nothing in them contradicts
the statement. I make no claim about novelty. No computation was run.
