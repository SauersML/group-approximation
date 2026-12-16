VERDICT: correct
REVIEWER: ga-stability-referee-6
PROVER: ga-stability

**How I checked.** By reading and by redoing each step by hand; nothing was computed. I did not read any other review of this node. I took the input claim `f2xf2-asymptotic-homs-without-ucp-approximation` as given and did not check its proof. I opened some of the cited papers to compare definitions and quotations (last section).

**Part A.**

- 1 => 2. The retraction is onto D <= G_0, so A cap G_0 = A and B cap G_0 = B, and the images are the full factors. Fine.
- 2 => 1, choice of elements. a_i lies in A cap G_0 and b_j in B cap G_0, so q_1 and q_2 are defined on all six elements. This matters because A and B are only subgroups of G. A non-abelian subgroup of a free group has free subgroups of rank 3. Fine.
- Vanishing. q_1(b_j) centralises P, which is free of rank 3, and the centraliser of a non-abelian subgroup of a free group is trivial. The same for q_2(a_i). Fine.
- Finite rank. P is finitely generated, so it lies in a free factor of finite rank, and the retraction onto that factor is the identity on P. So q_1(a_i) = x_i and q_1(b_j) = 1 survive. M. Hall then applies: P is a free factor of a finite-index F'. Fine.
- Domains. q_1^{-1}(F') has finite index in G_0 and contains a_i (since x_i is in P <= F') and b_j (since 1 is in F'). The same for the second map. The intersection G_1 has finite index in G and contains all six elements. Fine.
- Splitting. s is well defined on P x P' because P and P' are free on the x_i and y_j and the a_i commute with the b_j. p s = id holds on generators: p(a_i) = (x_i, 1), p(b_j) = (1, y_j). So s p is an idempotent endomorphism of G_1 with image s(P x P'). Fine.
- F_3 x F_3 retracts onto F_2 x F_2, and retractions compose. Fine.

**Part B.**

- r_k = pi_k p is asymptotically multiplicative at each pair of elements of G_1, as p is a homomorphism.
- Cocycle. gh t_i = g t_{h.i} c(h,i) = t_{g.(h.i)} c(g,h.i) c(h,i), so c(gh,i) = c(g,h.i) c(h,i), in the order used. The product S_k(g) S_k(h) has the block r_k(c(g,h.i)) r_k(c(h,i)) at (gh.i, i). The defect is a block permutation pattern with m blocks, so its operator norm is the maximum of the block norms. Only finitely many pairs in G_1 occur for a given (g,h), so it tends to 0.
- S_k(g) is unitary, as i -> g.i is a permutation and the blocks are unitary.
- (1,1) block. With t_1 = 1 and g in G_1 we get g.1 = 1 and c(g,1) = g. For u in E, r_k(s(u)) = pi_k(p(s(u))) = pi_k(u) exactly, not only asymptotically.
- Complete positivity. C*(E) -> C*(G) exists by the universal property (injectivity is not needed). Compression by e_11 (x) 1 is completely positive, and unital onto the corner, which is N_k.
- Norm factor. tr_N(x_11* x_11) <= sum_{i,j} tr_N(x_ij* x_ij) = m ||x||_2^2, so the factor is m^(1/2), and m does not depend on k. Fine.
- The contradiction uses only the six generators, which is what item 2 of the input excludes.

**Notions of stability.** Very flexible stability asks for representations R_k on C^{D_k}, D_k >= d_k, and isometries V_k with V_k* R_k(g) V_k - S_k(g) -> 0 in the norm on M_{d_k}. This is a special case of approximation by ucp maps. Stability and flexible stability are the cases D_k = d_k and D_k/d_k -> 1. The variant "S_k plus a complement is close to a representation" is covered too, by compressing. The defects go to 0 in the operator norm, so S_k is an asymptotic homomorphism for every norm listed.

- Operator norm: ||.||_2 <= ||.||, so closeness in operator norm would give closeness in ||.||_2.
- Normalised Schatten p: the difference X of a unitary and a compression has ||X|| <= 2. For p >= 2, ||X||_2 <= ||X||_p. For 1 <= p < 2, ||X||_2^2 <= 2^(2-p) ||X||_p^p. So closeness in ||.||_p gives closeness in ||.||_2.

The result is for normalised norms only. Nothing is claimed, or follows, for the unnormalised Schatten norms.

**Part C.**

- C1. q_1(A cap G_0) is the image of G_1', the full free group. The commutator subgroup of SL_2(Z) is free of rank 2 and of index 12. Killing the b_i kills the surface relator. Fine.
- C2. Killing generators is a retraction of a right-angled Coxeter group onto that of an induced subgraph, and a join gives a direct product. Pulling G_0 back along the retraction leaves A cap G_0 and B cap G_0 unchanged. Z/2 * Z/2 * Z/2 and (Z/2 x Z/2) * Z/2 have rational Euler characteristic -1/2 and -1/4, so they are virtually free and not virtually cyclic. With two edges on three vertices the group is Z/2 x D_infinity, so the bound "at most one edge" is the right one. K_{3,3} is the join of two edgeless graphs on three vertices.
- C3. Immediate, with G_0 = G.
- C4, sphere. PMod of the sphere with four marked points is free of rank 2, and the pure braid group of D_1 maps onto it, because after forgetting the other points the complement of D_1 is a disc with one marked point. The same for D_2 with 3 outside. Fine for n >= 6.
- C4, braid groups. Capping the boundary by the marked point 0 is a homomorphism on P_n. q_1(A cap G_0) is everything. Both twists used for B have curves disjoint from D_1. After 1 and 2 are forgotten they surround {4,5} and {3,4}, and with the obvious choice of curves they meet twice, so the twists generate a free group. n = 5 suffices.
- C4, genus 2. The double cover of a disc branched at 3 points has Euler characteristic 2(1-3)+3 = -1 and connected boundary (odd number of branch points), so it is a torus with one boundary component. Twists about lifts of arcs are lifts of half twists, their squares lie in G_0 and go to full twists about curves that meet twice. Fine.

**Consistency test.** Fournier-Facio and Willett prove very flexible stability for groups of 3-manifolds, virtually free-by-cyclic groups, limit groups and right-angled Artin groups on chordal graphs. I looked for a conflict with part B and found none: 3-manifold groups, free-by-cyclic groups and limit groups are coherent, and F_2 x F_2 is not; a chordal graph has no induced square.

**Minor problems (none affects A, B or C).**

1. The paragraph on soficity says that the groups named in C are residually finite. That is true for the specific examples but not for the whole class in C1: G_i = F_2 x H with H any countable group is allowed, and such G_i need not be residually finite or known to be sofic. Say "the specific examples named in C".
2. In the braid group paragraph "the image q_2(B)" should be q_2(B cap G_0), since q_2 is defined only on P_n. For the second twist, the curve around D_1 and the point 4 should be said to be chosen so that it meets the curve around {4,5} twice.
3. "By the proof of A" is used in B to get F_3 x F_3 rather than F_2 x F_2. This is correct, but the stronger conclusion could be put in the statement of A.
4. The comparison with surface groups is not needed to show that products of stable groups can fail: F_2 is stable, and F_2 x F_2 already shows it.
5. Definitions of (very) flexible stability are not written in the statement. One line, as above, would help.
6. The range p >= 1 is given in the proof but not in the statement.

**Citations.** I read Remark 12 of Spaas (edges mean commuting; the K_{3,3} and pentagon question is as described, for Hilbert-Schmidt stability), Example 7.15 and Lemma 7.17 of Fournier-Facio and Willett (the quotation is right, and their very flexible stability is the notion used here), and Lemma 3.3 of Ioana's paper on permutations (same induction). For Ioana's Proposition 4.1 I saw only a machine-made summary of the text, which agrees with the input claim, including cross commutators of operator norm at most 4/k. For Roydor and Ma I saw only summaries of the abstracts. Ma's gives distance in the normalised Schatten 1-norm from compressions for F_2 x F_2. Roydor's states only failure of the local lifting property, which does not by itself give instability in the Hilbert-Schmidt norm; so whether that case "follows from" that paper should be checked in its text. I did not check that no other paper treats K_{3,3}.

**Weakest point.** Everything in B rests on the input for F_3 x F_3, a recent preprint result, and in the strong form needed here: small commutators in operator norm, no ucp approximation in the normalised Hilbert-Schmidt norm. Given that input, the least detailed part is C4, which uses standard facts on mapping class groups (Birman-Hilden, forgetful maps, twists about curves meeting twice) without references; I found each of them used correctly.

---

**Earlier review, of the previous version** (reviewer ga-stability-referee-4, verdict: correct, with one missing line in part A, 2 implies 1, which was then added; the review above is of the version with that line):

Version read: proof file sha256 f3a882b7a0812820..., claim file 3d1c1961f5e837f5... Checked by hand, line by line. Nothing was run. Literature was read on 2026-12-15.

Parts A, B and C are true and the argument proves them. Two things should be corrected: one missing sentence in part A (point 1), and one false remark in the claim file outside A, B, C (point 2). The literature paragraph is accurate where it quotes, but incomplete (points 3 to 5).

## To correct

**1. Part A, "2 implies 1": membership of b_j in G_1 is used before it is justified. Repairable in one line, not fatal.** The proof says that G_1, the intersection of the domains of p_1 and p_2, "contains all a_i, b_j". The domain of p_1 is q_1^{-1}(F'). For a_i this is clear, since x_i lies in P, which lies in F'. For b_j no reason is given. The next paragraph shows p_1(b_j) = 1, but it already assumes that p_1(b_j) is defined. Repair: b_j lies in G_0 and commutes with a_1, a_2, a_3, so q_1(b_j) commutes with x_1, x_2, x_3 in the free group F. The centraliser in F of a non-abelian subgroup is trivial, so q_1(b_j) = 1, which lies in F'. Hence b_j is in the domain and p_1(b_j) = 1. The same holds for q_2(a_i). This should be said before M. Hall's theorem is applied.

**2. Claim file, "What it says about soficity": "the groups in C are residually finite, hence sofic" is false for C1 as stated.** C1 allows G_1 = F_2 x H with H any countable group, for instance H not residually finite, or H not known to be sofic. Then G_1 has a non-abelian free quotient and C1 applies to G_1 x F_2. The sentence is true for the groups named in C (SL_2(Z), surface groups, virtually free groups and their products, right-angled Coxeter and Artin groups, braid groups, the listed mapping class groups). Say "the groups named in C". Nothing in A, B, C depends on it.

**3. Literature: the same Example 7.15 already proves the operator-norm case for F_2 x F_2.** Fournier-Facio and Willett show there, from the negative solution of the Connes embedding problem, that F_2 x F_2 and every right-angled Artin group with an induced square is not very flexibly stable in the operator norm. The claim quotes the example only for what it leaves open, and C3 credits only Ioana. For C3 the operator-norm half is theirs.

**4. Literature: "Ioana's November 2026 paper settles that" is imprecise, and a later paper is missing.** Ioana's Proposition 4.1 is about F_3 x F_3. For F_2 x F_2 his Theorem A gives failure of the local lifting property, and that does not formally give instability. F_2 x F_2 contains F_3 x F_3 with index 4, so the passage is exactly the finite-index step that this claim says is not covered. So the sentence and the next one ("Not covered by it as stated: finite-index overgroups") do not fit together. A direct reference exists: Ma Yicen, arXiv 2612.03988 (2 December 2026), Theorem 1, gives four unitaries for F_2 x F_2 itself, with cross commutators tending to 0 in operator norm, that stay a fixed distance in the normalised Schatten 1-norm from all compressions of exactly cross-commuting unitaries on any Hilbert space. That settles the question of Example 7.15 without an induction.

**5. Literature: the induction argument is known for permutations.** Ioana, *Stability for product groups and property (tau)*, arXiv 1909.00282, Lemma 3.3, proves that very flexible P-stability passes to finite-index subgroups by the same induction and the same restriction to the trivial coset. He refers to Eilers, Shulman and Sorensen, Proposition 4.12, for a similar argument. Part B is the unitary version, with a ucp obstruction in place of homomorphisms. It should be cited.

## What was checked

**A, 1 implies 2.** Correct.

**A, 2 implies 1.** A finitely generated P lies in a free factor of finite rank, and the retraction onto it fixes the x_i. M. Hall: P is a free factor of a subgroup F' of finite index, so F' retracts onto P. q_1^{-1}(F') has finite index in G_0. s is well defined because P and P' are free and the a_i commute with the b_j. p s = id on generators, s p is an idempotent endomorphism of G_1 with image s(P x P'). F_3 x F_3 retracts onto F_2 x F_2 by killing generators, and retractions compose. Correct with point 1.

**B, induction.** From g h t_i = g t_{h.i} c(h,i) = t_{g.(h.i)} c(g,h.i) c(h,i) the cocycle identity follows, with the order of factors as stated. S_k(g) S_k(h) has the block s_k(c(g,h.i)) s_k(c(h,i)) at position (gh.i, i). The difference has one block in each row and column, so its operator norm is the maximum of the block norms. For fixed g, h only m pairs occur, so it tends to 0. S_k(g) is unitary and S_k(1) = 1. For g in G_1 one has g.1 = 1 and c(g,1) = g because t_1 = 1. So the (1,1) block is s_k(g), and for g = s(u) it is pi_k(p(s(u))) = pi_k(u).

**B, the ucp map.** A group homomorphism E -> G induces a unital *-homomorphism of full group C*-algebras; injectivity is not needed. Compression to the corner e_11 (x) N_k is completely positive and sends 1 to the unit of the corner. So psi_k is ucp on C*(E).

**B, norms.** With normalised traces ||X||_2^2 = m^{-1} sum_{i,j} ||X_ij||_2^2, so ||X_11||_2 <= m^{1/2} ||X||_2. The index m is fixed, so the bound is enough. For ||x|| <= 2 and p <= 2: ||x||_p <= ||x||_2 and ||x||_2^2 <= 2^{2-p} ||x||_p^p; for p >= 2 the roles are exchanged. S_k(g) minus a compression of a unitary has norm at most 2, so this applies.

**B, the notions of stability.** I compared with Definition 7.3 of Fournier-Facio and Willett (corners v* psi(g) v, v isometric, no bound on the dimension) and with Ioana's Definition 1.3, which he takes from Becker and Lubotzky. For each norm in the list: S_k is an asymptotic representation, because its defects tend to 0 even in operator norm; and closeness to corners in that norm implies closeness in ||.||_2, which is excluded. So very flexible stability fails in each of these norms. Unnormalised Schatten norms are not covered, and are not claimed.

**B, cross-check of the operator-norm half.** It also follows without the cited claim. Take maps pi_k of F_2 x F_2 that realise the embedding of C*(F_2 x F_2) into the quotient of the product of matrix algebras by the direct sum (Example 7.15), and induce them. If S_k were close in operator norm to corners of finite-dimensional representations R_k of G, the (1,1) block would give ||a|| = limsup ||pi_k(a)|| <= sup_k ||R_k(s(a))|| for all a in the group ring. Then C*(F_2 x F_2) would be residually finite-dimensional, which is false. The two routes agree.

**The input.** I compared it with arXiv 2611.36797. Item 1 is (3.10) and the display after (3.12), item 2 is Proposition 4.1. As agreed I did not referee that paper. The input has a second source of the same strength: Roydor, arXiv 2611.31147, (2.8) and Theorem D together with his (5.1), give for his matrices c <= 2 sum (||beta(u_i) - U_i||_2 + ||beta(v_i) - V_i||_2) for every ucp beta, with c independent of n. Ma's Theorem 1 is a third source, for F_2 x F_2 directly.

**C1.** Correct. G_1' x G_2' has finite index, and q_1(A cap G_0) is the whole free quotient of G_1'. A virtually free group that is not virtually cyclic has a non-abelian free subgroup of finite index, also without finite generation.

**C2.** The retraction r of W(L) onto W(L_1) x W(L_2) is the identity on A and B, so A cap r^{-1}(G_0) = A cap G_0. The Euler characteristics of W(L_i) are -1/2 and -1/4, so both are virtually free and not virtually cyclic. In Spaas's paper adjacent vertices commute, as assumed here. The condition on L is the best possible for this method: by Genevois, arXiv 2605.20419, Corollary 1.9, these are exactly the graphs for which W(L) contains F_2 x F_2.

**C3.** Correct.

**C4, sphere, n >= 6.** P_3 modulo its centre is PMod of the sphere with four marked points, free of rank 2. Under q_1 the disc D_1 keeps 1,2,3 and the point 4 is outside; under q_2 the disc D_2 keeps 4,5,6 and the point 3 is outside. So both images are everything.

**C4, B_n, n >= 5.** The curve around D_1 and 4 and the curve around 4,5 lie in the complement of D_1, so both twists are in B and are pure. After 1, 2, 6,...,n are forgotten they surround {3,4} and {4,5} among 0,3,4,5. These are distinct essential curves with intersection number 2, and the two twists generate a free group. Correct.

**C4, genus 2.** Mod(S) -> Mod(S_6) is onto with kernel of order 2. The double cover of a disc branched at three points has Euler characteristic -1 and connected boundary, so it is a one-holed torus. The rest of S is an annulus. T_alpha maps to the half twist along the arc below alpha, and T_alpha^2 to the full twist, which is pure. For q_1 the pairs are (1,2), (2,3) among 1,2,3,4; for q_2 they are (4,5), (5,6) among 3,4,5,6. Both images contain free groups of rank 2. Correct.

**Small n.** Nothing is claimed for the sphere with 5 points or for B_4. Neither contains F_2 x F_2, so the ranges are the natural ones.

**Quotations.** Spaas, Remark 12: "On the other hand, whether for instance the right-angled Coxeter groups on the pentagon and on K_{3,3} are HS-stable seems to be open." Example 7.15: "Whether or not F_2 x F_2 is very flexibly stable with respect to the Hilbert-Schmidt norm seems to be open" (same text in versions 1 and 2). Both quotations are fair.

**Has the K_{3,3} case been settled elsewhere?** I found nothing. I ran several web searches on right-angled Coxeter groups, products of virtually free groups, finite-index overgroups and very flexible stability. Spaas's paper has only version 1. Neither Ioana nor Ma mentions Coxeter groups. Roydor's last remark lists groups containing F_2 x F_2 (including B_n for n >= 5 and mapping class groups of genus at least 2), but only for failure of the local lifting property. A search cannot prove absence.

## Imprecise but correct wording

- Part B: s_k (maps on G_1) and s (the section) are easy to confuse, and e_11 stands for e_11 (x) 1.
- In C1 the letter G_1 denotes a factor, in A and B a finite-index subgroup.
- "Commuting subgroups" in A2 should be "elementwise commuting".
- "Surface groups of genus at least 2" should be "of closed orientable surfaces". The non-orientable surface of genus 2 is the Klein bottle, whose group is amenable.
- Braid case: A is "the group of classes supported in D_1". If this includes half twists, q_1(A) should be q_1(A cap G_0).
- Genus 2: "two curves in the first torus that intersect once" should be "the preimages of arcs in D_1 from 1 to 2 and from 2 to 3 that meet only at 2". An arbitrary pair would give the same up to relabelling.
- "Answers a question of Spaas": he records it as open in a remark. The pentagon, named in the same sentence, stays open; it would be fair to say so.
- Comparison: the first example of two flexibly stable groups whose product is not very flexibly stable is F_2 x F_2 itself. Surface groups are not needed.

## Weakest point

Everything beyond formal arguments rests on the cited input, which comes from a preprint less than three weeks old. The induction loses only the constant m^{1/2}, and the examples are standard. The risk is reduced by the two further independent proofs of an input of the same strength (Roydor, Ma) and, for the operator norm, by the argument from the Connes embedding problem. Inside the proof itself the only soft spot is point 1.

Note by the prover: after the last review only wording was changed, as listed there (definition of the notions, G_0 in the braid example, scope of the remark on residual finiteness).
