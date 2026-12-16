VERDICT: correct
REVIEWER: referee-17
PROVER: ga-stability

Source read: arXiv 2107.10032, stamped "arXiv:2107.10032v2 [math.GR] 15 Feb 2022", 11 pages. I read the text version in full and compared pages 1-5, 9 and 10 with the PDF. The proof in the source was not refereed. The small steps around the citation were redone by hand.

**1. Statement and page.** Theorem 2 is on page 4, as cited: "The epimorphism [pi-bar_1(G,T) -> pi_1(G,T)] is stable with respect to a p-Schatten norm for all 1 <= p < infinity." The word "normalized" and the finiteness of the graph and of the vertex groups are not in this sentence. They come from Definition 8 (page 4, "stable with respect to the normalized p-Schatten norm"), from Theorem 1 (page 3, "a finite graph of groups G with finite vertex groups") and from the line before Theorem 2 ("In our case all vertex groups of a graph of groups are finite"). So the paraphrase in the route is right.
The statement actually used is Corollary 3, page 10: "Finitely generated virtually free groups are stable with respect to a normalized p-Schatten norm for 1 <= p < infinity." The route does not mention it. The sentence quoted in the claim from the abstract (page 1) is verbatim.

**2. Norm.** Definition 2 (page 2) is (tr(|A|^p / dim W))^(1/p), and the source says that its case p = 2 "is called the Hilbert-Schmidt norm". This is the norm of the claim.

**3. Definition of stability.** Definition 4 (page 2): "for any asymptotic homomorphism rho_n: F_S -> U(W_n) there exists a sequence of representations rho'_n: G -> U(W_n)" with ||rho_n(s) - rho'_n(s)|| -> 0 for s in S.
- Same dimension: yes. The space W_n is the same on both sides. The version with larger spaces W'_n is separate (Definition 5, "flexibly stable"). Definition 8 also has the same W on both sides. The proof agrees: the missing dimension is filled with copies of the trivial representation, lambda' = lambda'' + (||lambda|| - ||lambda''||)pi^# (pages 9-10).
- All sequences: yes. W_n is any "sequence of finite-dimensional Hilbert spaces" (Definition 3), with no condition on the dimensions.
- From Definition 4 to the claim: the source uses homomorphisms of F_S that almost kill finitely many relators, the claim uses maps f_i on V that are asymptotically multiplicative. V is finitely presented, being the fundamental group of a finite graph of finite groups. Put rho_i(s) = f_i(s). Then f_i(1) -> 1 and f_i(s^-1) - f_i(s)^* -> 0, so rho_i(w) - f_i(w) -> 0 for every word w. Hence the relators go to 1, and closeness on S gives closeness at every g in V. Correct; the route does not say it.

**4. Finitely generated virtually free groups are covered.** Theorem 1 (page 3): "Any finitely generated virtually free group can be constructed this way." Torsion is allowed. The source credits Stallings 1968, a paper on torsion-free groups. From memory, not checked here: the form with torsion is usually credited to Karrass, Pietrowski and Solitar (1973), building on Stallings. The fact itself is standard and true.

**5. From the free product to the group.** Three ingredients are needed, all in the source.
- Finite groups are stable in the same dimension: Corollary 1, page 3, "Any finite group is stable with respect to a normalized p-Schatten norm". Independent check for p = 2: C[F] is a finite direct sum of matrix algebras, and its matrix units lift from the tracial ultraproduct to M_{d_i}. The ranks can be chosen with total at most d_i, and the remainder has normalised rank tending to 0 and is filled with the trivial representation.
- Free products of stable groups are stable (page 1, "obviously"; page 4). True, because the factors can be corrected separately in the same dimension. For this step flexible stability of the factors would not be enough without a further argument.
- Remark 2, page 4: "If G-bar and an epimorphism phi: G-bar -> G are stable with respect to some norm then G is stable with respect to the same norm." Check: an asymptotic homomorphism of G is one of G-bar, so it is close on S to representations sigma_n of G-bar in the same dimension. These satisfy sigma_n(r) -> 1 for the finitely many r in R, so they are delta_n-almost G-representations with delta_n -> 0, and Definition 8 gives representations of G in the same dimension close to sigma_n on S. Correct.

**6. Reformulation with ultraproducts.** Correct in both directions, if "a tracial ultraproduct" is read as "every".
- Stable implies lifting. A unitary of the ultraproduct lifts to unitaries (polar decomposition: || |x|-1 ||_2 <= || |x|^2-1 ||_2). So a homomorphism gives maps f_i that are asymptotically multiplicative along the ultrafilter. This is weaker than convergence of the sequence, so Definition 4 does not apply word for word. One needs the form "for every e there is a delta, for all dimensions", which follows from Definition 4 by contradiction, since V is finitely presented. Then take for r_i a representation in U(d_i) nearest to f_i on S; the distance tends to 0 along the ultrafilter. This works for any index set and any d_i, bounded or not.
- Lifting implies stable. If the distance of f_i to the representations in U(d_i) stays >= e on an infinite set of indices, take a free ultrafilter containing that set; the lift contradicts this.
The application in `two-orbifold-groups-are-flexibly-hs-stable-proof`, step 2, uses the first direction, for finitely generated virtually free vertex groups, in the same dimension N_i and along the ultrafilter. This is covered.

**Inaccuracies, all harmless.**
1. The route should cite Corollary 3 (page 10), which is the claim itself. Theorem 2 alone is only the statement about the epimorphism.
2. The deduction "so it is stable" uses Corollary 1 (page 3) and the remark on free products, and the passage to the group uses Remark 2 (page 4). None of the three is named.
3. "Universal group" is not a term of the source, which writes pi-bar_1(G,T) and calls it "the free product". Elsewhere the term can mean the group in which the edge relations already hold. Better: "the free product of the vertex groups and the free group on the edges".
4. In the last paragraph one sentence is missing: finite presentation gives the uniform e-delta form, which is what passes from sequences to ultrafilters.

**Weakest point.** Item 4: the word "usual" covers the passage from convergence of sequences to convergence along an ultrafilter. It is true and short, but it is not in the source and not written in the route. On the side of the source, the weakest link is Corollary 1 for general p, which is only sketched there; for p = 2, the case used here, the direct argument in point 5 suffices.

**After this check** the citation was rewritten to follow the four remarks above.
