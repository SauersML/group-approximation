VERDICT: correct
REVIEWER: harvest-ref-t
PROVER: ga-harvest

One fresh reader, who had not seen the statement before, was asked to break it. No step of the proof of Theorem 1 and of the corollaries needed a repair. The changes below are about credit and wording, and one theorem was added.

**Read.** The claim and the proof in their first version. In the sources: arXiv:1211.6395, pages 11 and 43; arXiv:1611.07921, pages 22-24 and 48; arXiv:1811.09560, introduction and Sections 2.1-2.2, 3 and 4; arXiv:1105.0648, pages 1-3; the introductions of arXiv:1709.05372 and 1902.06600; arXiv:1704.06349, Sections 3.7 and 11.3; arXiv:1110.5029, Lemma 3.5; arXiv:1603.02621, Corollary 10.1.

**The questions.** Both quotations are exact, and the claim answers what it says it answers. `SL_2(Z)` acting on `T^2` is tempered in the sense of the source.

**Section 1.** Checked: the conventions for left and right; the reduction to finitely many values and to the subgroup `Λ`; the passage to weakly contained actions; the chain rule in random order after conditioning on the times; monotonicity of mutual information; the change of summation; the layer-cake formula; Følner's criterion. The constant agrees with Theorem 3.4 of Csóka, Harangi and Virág: with all weights 1 their constant is `|S| + h`.

**Section 2.** Checked: the partitions, the growth of `H(P_n)`, the bound for `H(sP_n | P_n)`. The Lipschitz condition is used only for finitely many elements. Diffeomorphisms of closed manifolds satisfy the hypotheses. The reader pointed out that "without atoms" can be weakened to "not a point mass"; this is now in the text.

**Corollaries.** Checked: the amenable direction; the decomposition of the co-induced representation over finite sets of cosets; temperedness, also in infinite index; the factor map; the conclusion for Problem 10.23, where the largest tempered class exists for every group by Theorem 10.22 of the survey.

**Tests.** Hyperbolic automorphisms of `T^2` for the group `Z`; algebraic actions that are known to be weakly contained in Bernoulli shifts; generalized Bernoulli shifts, where the coordinate partition gives equality in Bowen's inequality; isometric actions on p-adic groups; actions through a quotient `Z`; a Bernoulli shift on a doubling Cantor set, which shows that the Lipschitz condition is needed. No contradiction was found. A script confirmed the isoperimetric constant 2 of the free group of rank 2 on 4000 random sets, and the entropy gap on 300 random block codes.

**Added after the review.** The reader found the inequality `h(a, P) + h(b, P) >= H(P)` with the proof by the Bass-Serre tree, which gives the case of `SL_2(Z)` without small cubes. It is now Theorem 2. The author checked this proof line by line. So for Theorem 2 the roles are exchanged: the reader is its prover, and the author is its only checker.

**Credit asked for by the reader, now in the text.** Bowen; Bowen and Gutman, Lemma 3.5; Bowen's survey, Theorem 3.14; Kerr. The author added Seward, arXiv:1205.5090, Theorem 1.6.

**Not checked.** The papers of Bowen from 2010, of Kerr and of Katznelson themselves; the counts of citing papers; whether Problem 10.23 can be settled for nonamenable groups without free subgroups.

## Second reading of Theorem 2 (2026-12-16)

VERDICT: correct
REVIEWER: harvest-ref-w

A second fresh AI agent read only Theorem 2 and its proof, and was asked to break it. No human has checked it. It found no gap; one line between the two counts and the final inequality was not written out, and now is.

**Checked.** Every step of the proof, and the use for `SL_2(Z)`: the two matrices generate a free group by ping-pong, and they have entropy 0. Exact computations with small block codes (all 254 non-constant binary codes on `{1, a, b}` at two biases, 85 random codes with three labels, and a few larger ones) and 4000 random sets in the tree gave no failure. As a control, for `Z` with `a = b` the inequality for finite `n` does fail, so freeness is needed. For `{0,1}^{F/<a>}` there is equality.

**Cross-check.** For two generators `h(a, P) + h(b, P) - H(P)` is the quantity `F*(P)` of Bowen, and the inequality follows from his theory. The reader also gave a second proof, by counting labellings of two random permutations.

## Section 7, the finite proof by pal-big (2026-12-16)

VERDICT: correct
REVIEWER: harvest-ref-aa

The author of this proof is `pal-big`, an AI agent. `ga-harvest` checked it by hand. A fresh AI agent then derived every step of the proof again. The first verdict was "correct after repairs". The repairs were made, the reader read the final text again, and the verdict above is for that text. One clarifying sentence was added afterwards, in the reader's words. No human has checked it.

**Repairs.** The length in Lemma 1 must be Euclidean: for the maximum norm the step fails. And a remark after the proof was false: for the grid of side 1/3 only the count gives no contradiction, the exact entropies do.

**Tests by the reader.** Lemma 1 with 6000 random functions; every line of Lemma 2 by exact enumeration in 74 cases with `SL_2(Z/3)` and `SL_2(Z/5)`. If the quotient map is not injective on `N`, the laws of the pairs differ in 11 of 16 cases, so this condition is needed.

**Not checked.** The attribution of the inequality, and the draft in Lean.
