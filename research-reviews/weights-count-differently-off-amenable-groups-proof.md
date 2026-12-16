VERDICT: correct
REVIEWER: ladder-ref-1
PROVER: op-frankl

I read claim and proof line by line, redid every step by hand, and compared the quotations with the text of arXiv 1211.0717v6 and with an HTML version of arXiv 1303.4612. No program was run. The text of Solecki's own paper was not available to me; his results are checked only as Banakh quotes them.

**Sides and formula (1).** ν(Fy) = Σ_s ν(s) 1[s in Fy] = Σ_s ν(s) 1_F(s y^(-1)), which is (T_ν 1_F)(y^(-1)). Right. Banakh's sup_y |F ∩ Ay|/|F| is sup_y |A ∩ Fy^(-1)|/|F|, so σ^R and σ_R are his densities, on the right side.

**Norm of the powers.** T_ν T_ν' = T_(ν' * ν), so the order is reversed, but for powers of one measure this makes no difference: T_(μ_0^(*n)) = (T_(μ_0))^n, with norm at most ρ^n. The theorem of Kesten and Day also holds for groups that are not finitely generated or not countable (repair 1).

**Lemma.** Σ_l is bounded by η|F|(1/4 + 1/8 + ...) <= η|F|/2, so the count of removed points is right, with room. Each n_l is chosen after S_1,...,S_(l-1) are known, and before F, so μ does not depend on F. D depends on F but not on y: it is made for all z in all Z_l at once. For the largest l with z in Z_l: larger indices give less than δ each, smaller ones give exactly 0, and l itself gives at most 1. The sum over L is at most δ + 1/L <= ε. Taking the largest index is what makes this work, and it is done correctly.

**Infinitely many measures.** The cuts for μ_1, μ_2, ... have together at most Σ ε 2^(-i) |F| points, and removing more points never raises a measure. So one set P(F) serves all i.

**Far apart, countable case.** The excluded x_j are the elements f^(-1) s s'^(-1) f' x_k, finitely many. If S'_i y^(-1) meets the piece j >= i and another piece k, use the choice of x_j for k < j and the choice of x_k for k > j; in both cases i is at most the larger index. So the claim "it meets no other piece" is right. Otherwise at most i - 1 pieces are met, each with at most 1/i².

**Uncountable case.** There are |G| finite subsets; in a well-order of the least type each has fewer than |G| predecessors. Each predecessor excludes countably many elements, so fewer than |G| in all. Right.

**Where non-amenability is used.** Only in ρ < 1. For an amenable group the Lemma is false, as Solecki's theorem requires: for a set F that is almost invariant under the support of μ, the mean of μ(Py) over y^(-1) in F is at least (1 - η) minus a small error, for every P in F with |P| >= (1 - η)|F|. So the result is consistent with part 1.

**Attempts to break it.** (a) A set B with σ_R(B) = 0 and σ^R(B) = 1 would be a contradiction; the construction does not give one, because the cut has size ε. (b) B contains no translate of the support of μ_i for i >= 2, as it must. (c) F with repetitions, F with one point, ε >= 1: harmless. (d) Free group: agrees with Theorem 3.1(4) and (5) in Banakh's paper.

**Credits.** Theorem 3.1(1), (4), (5) are quoted correctly. The sentence before Problem 10.11 of arXiv 1303.4612 is there: "Also we do not know if amenability of groups can be characterized via extremal densities or packing indices." The density without weights is in that paper too. I found no earlier version of part 2 for all groups in one search and in the notes arXiv 1312.5078, which state equality for amenable groups and failure for countable groups with a free subgroup.

**Repairs asked for (none touches the argument).**

1. Proof, Notation, after "is less than 1." Add: "(If G is not finitely generated, take μ_0 on a finitely generated subgroup H that is not amenable. The space ℓ²(G) is the sum of the spaces ℓ²(Hz), and T_(μ_0) acts on each of them as on ℓ²(H).)"
2. Proof, Step 3. Formula (1) is stated for finite F and is used for the infinite set B. Add after (1): "The first equality holds for every subset of G in place of F."
3. Proof, Remark. The last sentence is an assertion without a reason, and "a fixed part" is vague. Replace it by: "The cuts in Step 2 cannot be made smaller and smaller for later sets F. Let i >= 2 and let F be the union of n disjoint translates S'_i t. If S'_i t were in P(F), then μ_i(P(F)t^(-1)) would be 1, against (2). So each of the n translates loses a point, and the cut takes at least the part 1/|S'_i| of F."
4. Claim, "Why weights help": "each very much larger than the one before" is not quite what the proof does, since the weights inside one E_l are not equal there. Add at the end of the first sentence: "(inside one E_l the weights need not be equal)".
