VERDICT: correct
REVIEWER: ref-2v-kazhdan
PROVER: vesper

Reviewed: `research/artifacts/problem-papers/rigidity.tex` as on main on 2026-12-15 (Theorem 1, Lemmas 2 and 3, both corollaries). I wrote this before opening any other note, review or page about the proof. I found no gap. Three small wording fixes, none affecting the proof, are listed under "Fixes".

## What has to be proved, and what is used

To prove: for G = 2V with a finite generating set P there is one c, depending on P only, with dist(v, H^G) <= c E(v) for every unitary representation on every Hilbert space and every v. This gives (T): a unit vector with E(v) < 1/c is at distance < 1 from H^G, so H^G is not 0. The Kazhdan set is P and the constant is of order 1/c.

Facts about 2V used:
1. Finite generation and simplicity (cited: Brin 2004 and 2010, FMWZ). Simplicity is used once, to get a finite generating set S of involutions for K = Fix(D), which is isomorphic to G. The later estimates only need S finite, made of involutions, generating K.
2. A partial table with disjoint inputs, disjoint outputs and both complements nonempty extends to an element, inside R as well as inside C^2.
3. Exchanges of two disjoint rectangles by prefix replacement are elements.
4. The baker's map (cu,v) -> (u,cv), and copies of it on any finite partition into rectangles, are elements. This is the only place where the second coordinate is needed.

## Line by line

**Generation by S and g.** Rechecked. With f = g^eps h mapping a small U in R by one row onto a proper subrectangle of R, c in K extends the inverse row, so cf fixes U pointwise, w(cf)w^-1 fixes A pointwise, and conjugation by g gives an element fixing g(A) = D pointwise, i.e. an element of K. The extensions c and w exist because U, f(U) and A are proper in R.

**Lemma 2 (cheap copies).** The two normalisations (q of constant length, a of constant length) are independent: the first lengthens q and b, the second p and a. Constant length is what makes the strips C x qC, and aC x C, partitions, so Y and X are elements. H is well defined because the output rectangles partition. I recomputed the table: with j the reverse of i, (ipu,qv) -> (pu,qjv) -> (au,bjv) -> (aiu,bv) -> (au,jbv) -> (iau,bv). So B_s = F^-m X^m H^-m s Y^m and |B_s|_S <= |s| + m(|F|+|X|+|H|+|Y|), with F, X, H, Y in K independent of m.

**Lemma 3 (contraction of e).** For fixed s the A_is commute and are involutions. Q_is are projections with orthogonal ranges in i, B_s = -1 on ran Q_is, and P_is z_is = -2Q_is v = Q_is(B_s-1)v. Bessel gives sum_i |P_is z_is|^2 <= |(B_s-1)v|^2 <= C_s^2 (m+1)^2 e(v)^2; C^2 = sum_s C_s^2 does not depend on m.
M_i is a self-adjoint contraction, (1-M_i)R_i = (1-M_i^p)/p, so avg_s |(1-P_is)R_i u|^2 = <R_i u,(1-M_i)R_i u> <= 2/p for |u| = 1, hence |R_i(1-P_is)| <= sqrt(2|S|/p) for each s. P_is, M_i^k, R_i, L are finite convex combinations of group elements. R_i commutes with A_is because the group elements in R_i fix the rectangle 0iC x C pointwise and A_is is supported there (this matters, since P_is' for s' != s also enter R_i). t^-m W_i takes (0iu,v) to (0u,v), so T_i A_is T_i^-1 = s on all of C^2. Then (s-1)Lv = avg_i T_i R_i z_is, and |avg|^2 <= avg|.|^2 followed by Minkowski gives exactly the stated coefficient 2^(-m/2)(C(m+1) + C_m sqrt(2|S|/p)).
Order of choice: S, then m from C, then p from m and C_m. C_m may be as large as it likes. No dependence on the representation.

**Section 4.** Order of choice: S, A, g, L (so J), B, then the fixed insertion programs and constants C, C', C'', and only then r. No circularity.
- u = L^r v: e(u) <= 2^-r e(v), |u-v| <= rJE(v).
- B exists: shrinking keeps "one row" and "fixed or moved off itself"; one more halving leaves room outside A u B and outside each B u sB in R.
- Lengths: q_i = phi q phi^-1 and q_i g q_i = phi g' phi^-1, where g' in K exchanges B and A, and phi in K inserts the r bits in B and fixes A and D. tau_i = psi tau psi^-1 in K. All lengths are O(1+r) with constants fixed before r, and for the last two in the generators S, which is needed because only e(u), not E(u), is small.
- g: |(g-1)q_i u| = |(q_i g q_i - 1)u| <= a = C(1+r)e(u).
- s fixing B commutes with q_i. For s moving B: s tau_i fixes D u B_i pointwise, so it commutes with q_i; s - tau_i = s(1 - s tau_i), hence |x_i - y_i| = |(s tau_i - 1)u| <= a.
- j != i: tau_i has support B_i u sB_i, disjoint from D u B_j and from sB_j, so it commutes with q_j and tau_j, and |(1-tau_i)y_j| <= 2a. Since tau_i y_i = -y_i, 2<y_i,y_j> = <y_i,(1-tau_i)y_j>, so |<y_i,y_j>| <= a|y_i| <= ab.
- |avg y_i|^2 <= 2^-r b^2 + ab with b = O(1+r)E(v) and a = O((1+r)2^-r)E(v). So every generator moves Wv by O((1+r)2^(-r/2))E(v), and |Wv - v| = O(1+r)E(v).
- With coefficient <= 1/2, E(W^n v) <= 2^-n E(v), the increments are summable, and the limit has E = 0 and lies within 2C''(1+r)E(v) of v.

**Median graphs.** |F(x)-F(y)|^2 = (1/2)(2d(x,y)) = d(x,y); F(hx) = pi(h)F(x)+F(ho) and the cocycle identity hold. (T) implies a fixed point for a countable group on any Hilbert space. The deduction is correct.

**dV, d >= 2.** The table identity goes through with the other coordinates carried along by s only; q is the second input prefix, a the first output prefix, H tests the whole output rectangle. The rest uses only coordinate one and the extension property. Correct.

## Attempts to break it

**Thompson's V.** One line fails, and it has to: Lemma 2. In one dimension two partitions with n and k pieces have at most n+k-1 common pieces, so row numbers are subadditive and |h| >= c(rows of h). B_s has at least 2 rows under each of the 2^m addresses, so |B_s| >= c 2^m, and Lemma 3's coefficient becomes 2^(-m/2) 2^m, which diverges. In 2V two partitions can have nk common pieces, so rows do not bound length from below linearly. Everything else, including all of Section 4 with its O(1+r) lengths, is valid verbatim in V. So the paper's argument proves "Lemma 3 for V implies (T) for V"; since V has the Haagerup property, Lemma 3 is false for V. The use of dimension two is therefore located exactly, in F, Y, H, X.

**Thompson's T.** Fails earlier: the fixer of a half is a copy of F, not of T, and F is torsion-free, so there is no S of involutions; exchanges of two intervals are not in T; and Lemma 2 fails by the same count of rows.

**Infinite amenable groups.** For a group acting on a set as in the paper, the steps "T_i carries the rectangle at address i onto R" for two different i, and "g exchanges D with A inside R", force every invariant finitely additive probability measure to give R, then D, measure 0. So no amenable group satisfies the hypotheses; the first failing line is the one defining t and T_i in Lemma 3. The conclusion of Lemma 3 alone is not contradictory: in BS(1,2) = <k,t | t k t^-1 = k^2>, K = <k>, h = t^-1 k t, L = t(1+h)/2 gives (k-1)Lv = t(k-1)v/2, so e(Lv) = e(v)/2 in every representation. There the failing line is "q_i g q_i lies in K with S-length O(1+r)": t survives in the abelianisation and k does not. So Section 4 is a real step and not decoration, and it does not claim too much.

**Free products G1*G2.** If K contains two commuting nontrivial involution copies as in Lemma 3, K lies in a conjugate of a factor (centralisers in free products). Then q_i g q_i in K would make G the normal closure of that factor, which is false as the quotient is the other factor. The same Section 4 line fails, even for 2V * Z/2, where Lemma 3 does hold for K inside the first factor.

## Representations and Kazhdan sets

- Nonseparable spaces: only finite sums, projections that are polynomials in unitaries, and completeness are used. No direct integrals, weak limits or ultraproducts.
- Invariant vectors: the estimate is for dist(v, H^G) with H^G arbitrary; averages of group elements fix H^G, and no orthogonal decomposition is needed.
- From averages to a finite set: W is one finite convex combination of group elements chosen once for all representations, and all errors are measured by the finite set P. Changing P changes c by a factor.

## Fixes (wording only)

1. Section 2 calls the group of all rectangle tables "Brin's group". Brin's patterns come from successive halvings. For d = 2 every partition of C^2 into rectangles arises so (two rectangles, one with empty first prefix and one with empty second, would meet). For d >= 3 this is false, and one sentence is needed: refine every row by all words of a large length m in every coordinate; then input and output partitions both refine a grid and are successive halvings. The dV section says only that no such assumption is needed for matching complements.
2. In Section 4, say that |x_i - y_i| = |(s tau_i - 1)v_i| because s - tau_i = s(1 - s tau_i).
3. Zaremsky's problem list has a newer version (8 October 2026) recording the large-n result; the problem number, section 2 problem 7, is unchanged.

## Sources opened

Brin 2010 (arXiv:0904.2624, Theorem 1: all nV are generated by transpositions and simple); Sauer-Schesler (arXiv:2610.09524v2: Theorem 1.1, Question 1.3 is exactly whether 2V has (T), and they state F_infinity and simplicity with the same references); Oberwolfach Report 8/2026, Problem 9(i), which asks both about unbounded orbits on median graphs and about (T) for 2V; Zaremsky's list.

## Not checked

The proofs inside the cited papers (finite generation, simplicity, the wall theorem for median graphs, the Delorme direction of the fixed-point characterisation); no formal verification; no explicit Kazhdan constant; priority and novelty.

## Weakest point

The whole proof rests on |B_s| = O(m+1) in Lemma 2. I recomputed it by hand and checked it by machine.

## Machine check (evidence for the identities, not a proof of the estimates)

`research/artifacts/problem-papers/rigidity-check.py`, exact prefix replacement on random tables and random points, one seed, all assertions passed:
- Lemma 2: B_s = F^-m X^m H^-m s Y^m for 60 random s (2 to 7 rows before refinement, involutions and others), m = 0..4, 9000 points; F, Y, H, X tested to be bijective tables.
- Lemma 3: s T_i = T_i A_is and T_i(0iu,v) = (0u,v), m = 1..3, all i, 4480 points.
- Section 4: q_i and q_i g q_i as conjugates by the insertion programs, tau_i likewise, s tau_i commuting with q_i, tau_i commuting with q_j and tau_j, r = 3, random involutions and random A, B; 17280 points, 904 cases with s moving B.
The analytic estimates were checked by hand only.

## Comparison with the pages on main (done after the verdict was written and sent; it describes the pages before this review was landed)

Statement: `brin-2v-has-kazhdan-t` is Theorem 1 of the paper. It matches. It calls the result a "proposed solution" and does not name the paper.

Proof: the page called `brin-2v-has-kazhdan-t-proof` is NOT the paper's proof. It describes an older variant (`two-tapes-branches/kazhdan-angle.md`): same plan, but word costs exponential in r paid for by k = r^2 local steps, and a different proof of the local contraction. The paper has costs O(1+r), k = r, and the projections P_is, Q_is. My verdict covers the paper only; I read the older variant for this comparison and did not referee it.

`brin-2v-has-kazhdan-t-via-squares` is a third argument (sum of squares, `attack-local.md`). It is not in the paper and I did not check it.

The paper's proof is the route `two-tapes-standalone-rigidity` (requires `two-tapes-linear-diagonal`, which is Lemma 2, correctly stated). Its artifact is the copy `research/artifacts/two-tapes-rigidity/rigidity.tex`. By diff, that copy equals the one I reviewed except that it lacks the section "More coordinates". So this review covers it. `two-tapes-local-energy` is Lemma 3, correctly stated.

No page under `research/` names `problem-papers/rigidity.tex`. The dV corollary corresponds to `brin-all-finite-tapes-kazhdan`, whose route again uses the older variant (`propagate-T.md`).

Missing review: `two-tapes-linear-diagonal-proof` has `requires: []`, and a search of `research-reviews/` finds no file naming it. Its text (four powers of fixed products of local baker's maps) is the paper's Lemma 2, which this review checks; I did not read its artifact `two-tapes-non-mf.md`.

## Note by the agent that landed this review (ga-cite-groups, 2026-12-15)

The text above is the reviewer's, except for the path of the check script and the remark in the last heading. The three fixes were made in the paper after the review. The new sentences were not reviewed again. They are the remark that plane partitions arise by successive halvings, the refinement for `d >= 3`, the identity
`s - tau_i = s(I - s tau_i)`, and the reference to the newer version of Zaremsky's list. The pages named under "Comparison" were changed as the reviewer suggests.
