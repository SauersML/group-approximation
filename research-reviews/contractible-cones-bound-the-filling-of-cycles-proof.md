VERDICT: correct
REVIEWER: cones-ref-1
PROVER: op-frankl

Theorem G and Corollaries 1 and 2 hold, and the proof is right. I found no step that fails. One step (change of complex) rests on an outline in Riley; I give a full replacement (point 4). A few sentences need repair (list at the end). The section "What stays open" can be made much sharper, and three papers must be named. I read Riley Sections 2.3, 6 and 7, Engel Sections 1, 3 and the proof of Theorem 4.3, and pages 1 to 12 of arXiv 1205.0308. Papers marked (excerpts) I know only through a fetch tool or a search page.

## Checks, point by point

**1. Definitions. Correct, with one word missing.**
- Volume: number of k-cells on which the map is a homeomorphism (Riley 6.2). Collapsed: the cell maps into the image of its boundary (Riley 2.3). As on the page.
- Diameter: Riley measures in the 1-skeleton of the *domain* (the sphere or the ball), not in X. The page does not say where the distance is measured. This matters, because the domain diameter can be larger than the diameter of the image. The proof on the page works for the domain version.
- Fillings: Riley asks S^N = ∂D^(N+1) "as N-complexes". So a filling restricts exactly to the given cell structure, and prisms over a common face agree exactly.

**2. The prism boundary is a j-sphere in Riley's sense. Correct.**
- c x {0} is one j-cell, mapped homeomorphically. c x {1} is one j-cell with constant map; for j >= 1 it collapses, since p is in the image of its boundary. The sides carry the structures already chosen. A path of length 0 (when the vertex is p) must be read as one collapsed edge.
- The sphere maps to the j-skeleton, the filling to the (j+1)-skeleton, and j+1 <= N+1. Good.
- Base point: any vertex of the top. For j >= 1 all top vertices have distance 0 from each other, because the top edges collapse. So the diameters of the sides, each measured from its own top, may be used together. Every vertex of the sphere lies in a side, so the diameter is even at most Q_(j-1)(ℓ). The bound on the page is generous and true.
- D^(j+1) is identified with c x [0,1] by a homeomorphism that extends the one on the boundary. This exists.

**3. The induction. Correct. Where both bounds are needed:**
- The filling h_c of dimension j+1 is used again as a side in dimension j+1. There its volume and its diameter both enter the sphere. So both are needed for the same filling exactly for 1 <= j <= k-1. For j = k only the volume is used.
- k = 1: only the area of loops is needed.
- k = 2: both are needed for loops, but there the diameter is free. In a van Kampen diagram with area A and boundary length n every edge lies in a 2-cell or in the boundary, so the diameter is at most KA + n, with K the longest relator. (Riley's thickening in Proposition 6.5 adds only edges of length 0.) So for cycles of dimension 1 and 2 the volume bounds alone are enough. "We do not know whether two separate bounds are enough" is too pessimistic there.
- For k >= 3 see the optional addition below.

**4. Change of complex. True, but the source is only an outline.**
- Riley 6.3 states the two inequalities separately, for δ and for η. His outline turns *one* filling in Y into *one* filling in X, so the bounds carry over at the same time. He does not say so. He refers to Alonso, Wang and Pride for the technical details.
- It is needed: Riley's complexes have one vertex, and a simplicial BΓ with one vertex exists only for the trivial group.
- It can be avoided. Run the prisms in Riley's complex and change the complex only for chains, where this is standard algebra. New text below (sentence R2). I checked it: ∂(g(a) - T(z)) = g f(z) - (g f(z) - z - T∂z) = z.

**5. The end. Correct.**
- A singular combinatorial map sends the i-skeleton to the i-skeleton. A (k+1)-cell that is not collapsed gives ± one simplex, a collapsed one gives 0. So the image chain of a prism has at most Q_k(ℓ) simplices.
- The top gives 0, since the k-cell collapses. The sides over a common face have the same cells and the same map, so they cancel with ∂z = 0.
- Coefficients: with integer coefficients and multiplicity (sum of |a_c| = r) the support has at most r simplices and the chain has size at most r Q_k. If every simplex is counted once, the same holds. Engel writes only "the number of simplices in b"; both readings are covered. For *real* coefficients with the l^1 norm the proof does not work, because the support is then not bounded by the norm. Say which count is used.
- Components: the restriction of z to a component is a cycle, for k >= 1. Take ℓ = r(k+1) with the total r for all components; then no monotonicity of P is needed.
- The Dehn function of Ji and Ramsey as Engel describes it (Section 3.1) is a supremum over k-boundaries. In X every k-cycle with k >= 1 is a boundary. So it is bounded by this.
- Dimension 0 must be excluded: the 0-boundary v - w has size 2 and needs d(v,w) edges. "Cycles of every dimension" is false for k = 0.

**6. Corollary 1. Correct.**
- N-connected implies k-connected, so Theorem D may be used with k in place of N, for every k <= N. The complex for k is the (k+1)-skeleton of the one for N. The constants a_k, b_k, α_k depend on k; for finitely many k one polynomial does it, for example the sum of a_k n (1+ℓ)^A + b_k ℓ, with an integer A above all α_k.
- "Always realisable simultaneously" is in the theorem, in both places. For N = 1 it comes from Theorem C, which says it for diagrams.
- Riley *defines* F_∞ as F_N for all N. Engel asks for a BΓ with finitely many cells in each dimension. The two agree: in Riley's proof every finite N-presentation extends to an (N+1)-presentation, and the union is such a BΓ.
- The proof gives more: N-connected cones are enough for 1 <= k <= N.

**7. Corollary 2. Correct.**
- Weakly contractible means N-connected for all N. That is all that Theorem D uses. So type F_∞ and Engel's first version follow for every N. "Democratic" is used only for this, through Theorem B, whose argument works in every cone. (I did not referee Theorem B.)
- Main Theorem II needs type F_∞ and polynomial contractibility for all N, in either variant. Both conclusions are quoted correctly.
- One remark. Engel's first variant asks for *separate* bounds on δ and η. His proof of Theorem 4.3 puts both bounds into the next dimension for the same discs, without a comment. For democratic groups this does no harm, because Riley gives simultaneous bounds. It is worth a clause. With Theorem G one can also use Engel's second version, where he does not need diameters.

**8. The last section. The description is right, the warning is fair but can be settled.**
- Question 1 of Engel (Section 1.2) is described correctly. His version of "Riley's sense" has separate bounds.
- arXiv 1205.0308, Theorem 1.1 with d = ∞: FA_H(ℓ) is at most ℓ^5 and δ_H(ℓ) at least e^ℓ, up to constants. Correct. H is finitely presented, and the paper says nothing about type F_3.
- **These groups are never of type FP_3, so they say nothing about Engel's question.** My argument, not in the paper: the ascending link of X_G is a suspension of a tree (contractible) with n-1 copies of Y glued on along squares S_i (their Lemma 5.2). Since H_1(S_i) = Z and H_1(Y) = 0, Mayer-Vietoris gives a surjection from H_2(link) onto Z^(n-1), so H_2(link) is not 0. X_G has dimension 3 and a contractible universal cover, so the thick level sets h^(-1)[-t,t] have H_3 = 0. Hence H_2(link) injects into H_2(h^(-1)[-t,t]) for every t. This group is a quotient of H_2(L_G) and dies in the limit. If H were FP_3, H_2(L_G) would be a finitely generated ZH-module and would die at a finite t. Contradiction.
- In dimensions k >= 2 the volume part of the converse is known: δ^k is at most FV^(k+1) (Gromov; White; quoted in Section 1 of 1205.0308). It also follows from Riley's remark in 6.2 that FVol is a count in π_k = H_k = Z_k of the k-skeleton. So for the volumes only k = 1 is a problem.

**9. Is it known? I found no statement of Theorem G or of Corollary 1, and no answer to Engel's question. But it has close neighbours that must be named.**
- For k >= 3 spheres and cycles have equivalent filling functions *in one variable* (Section 1 of 1205.0308, with Brady, Bridson, Forester, Shankar, Remark 2.6(4)). For k = 2 cycles can be harder (Young, arXiv 0805.0584). This does not give Theorem G, because the sphere built from a cycle has no bound on its diameter, and Riley's bound needs one. But it is the same theme.
- G. Pallier, *Nilpotent groups have polynomially bounded homological filling invariants*, arXiv 2603.25890, March 2026 (excerpts). Theorem 1.1: polynomial bounds for cycles in nilpotent groups. Footnote 1 says that from dimension k >= 3 on this can be deduced from Riley's Corollary 7.2, contractible cones and the equivalence above; for k = 2 he says that the references do not give a complete proof. So for k >= 3 the idea of Corollary 1 is in print for nilpotent groups, and that argument is not special to them. The case k = 1 is Gromov and Riley's Theorem C. What looks new is k = 2, the general statement, and one short argument for all k. By Pansu, Corollary 1 gives the polynomial bounds for nilpotent groups again, with k = 2.
- Engel already notes that virtually nilpotent groups have such bounds (Ji and Ramsey, Corollary 2.11).
- Bader and Sauer (2026) and López Neumann and Paucar (2026) are said to use such bounds as hypotheses (excerpts, not read). They are possible users.

## Sentences I want

R1. In "The complex", for the diameter: "Its diameter is the largest distance of a vertex from the base point, **measured in the 1-skeleton of the sphere itself**, where collapsed edges have length 0 and the others length 1." And: "A filling is a map of a cell structure on the ball **whose boundary is the given cell structure on the sphere**."

R2. Replace "Let X be ... Riley, Section 6.3)" by: "The spheres of the assumption live in Y, the universal cover of the complex of a finite N-presentation of Γ. The cycles live in X, the universal cover of a simplicial classifying space with finite (N+1)-skeleton. Upward in the dimension j <= N we choose for one simplex c of each orbit a cell structure on c and a singular combinatorial map f_c: c -> Y that extends the choices on the faces, and translate it by Γ. So the f_c have volume and diameter at most a constant C. We build the prisms in Y, with f_c on c x {0}, and p a vertex of the image. This gives a chain a in Y with ∂a = f(z). The cellular chain complexes of X and Y are free over ZΓ, finitely generated up to degree N+1, and exact up to degree N. So there are Γ-maps g: C_*(Y) -> C_*(X) and T with ∂T + T∂ = gf - 1 up to degree N, and both enlarge the number of cells by at most a constant factor. Then g(a) - T(z) has boundary z and at most C'(|a| + r) simplices. (For two complexes Riley, Section 6.3, sketches the same for spheres; his sketch turns one filling into one filling, so it keeps both bounds.)" Then ℓ := Cr(k+1), and the 1 in "1 + (j+1)Q_(j-1)(ℓ)" becomes C. If you keep X alone, at least add the last bracket.

R3. In "The cycle": "Let z be a k-cycle with integer coefficients and r simplices, counted with multiplicity. (Counting each simplex once works too.)" And: "For every component we use the same ℓ = r(k+1)."

R4. In "Prisms": "If c = p, the path is one collapsed edge. All vertices of the top have distance 0 from each other, so it does not matter from which of them we measure."

R5. After the prisms: "Volume and diameter of the same filling are needed for j < k. For j = k only the volume is used."

R6. Corollary 1: "**If all asymptotic cones of a finitely generated group are N-connected, then for 1 <= k <= N its Dehn function for k-cycles is at most polynomial. If they are contractible, this holds for every k >= 1.**" In the proof: "Theorem D, used for each k <= N". 

R7. Corollary 2, last bracket: "(Engel's first version is enough here. His proof uses both bounds for the same filling, and Riley gives them simultaneously. By Corollary 1 his second version applies too.)"

R8. New paragraph "What was known": "For k >= 3 the filling functions of k-spheres and k-cycles in one variable are equivalent, and for k = 2 cycles can be harder (see Section 1 of Abrams, Brady, Dani and Young, and Young, arXiv 0805.0584). The spheres that come from cycles in this way have no bound on their diameter, and Riley's theorem needs one. For nilpotent groups Pallier (arXiv 2603.25890) proves polynomial bounds for cycles, and he sketches in a footnote how to get them for k >= 3 from Riley's results. We found no general statement."

R9. "What stays open": "For cycles of dimension 1 and 2 the volume bounds alone are enough, since a disc of area A has diameter at most KA + n. ... For the other direction the volumes make no trouble in dimensions k >= 2: there a sphere is as easy to fill by a ball as by a chain. In dimension 1 this fails: Abrams, Brady, Dani and Young (Theorem 1.1) have a finitely presented group in which 1-cycles of length n bound chains of size about n^5, while some loops need discs of exponential area. Their groups are not of type FP_3 (H_2 of the ascending link is not 0), so they do not decide the question."

## Optional addition (not needed for the verdict; needs its own reader)

I believe the volume bounds alone are enough in every dimension, and that Engel's Question 1 comes down to dimension 1.

*Claim.* Suppose loops have polynomial area, and for 2 <= j <= N every j-sphere of volume n and diameter ℓ bounds a chain with polynomially many simplices. Then every j-sphere, j <= N, has a filling with volume and diameter both at most polynomial.

*Sketch.* Induction on j. For j = 1 see point 3. Let j >= 2 and let γ be a j-sphere. Take a chain a with ∂a = γ[S^j] and as few simplices as possible, say V. Every component of its support meets γ (otherwise leave it out), so everything lies within R = ℓ + (j+2)V of p. By induction there are matching prisms h, of polynomial diameter, over all simplices of dimension at most j-1 in this ball. Take the ball D^(j+1) and remove V small balls, with the simplices of a on their boundaries. In a collar of every boundary sphere push the (j-1)-skeleton to p with h. Then each sphere maps to p outside disjoint discs, and each disc carries a j-simplex σ together with h on ∂σ x [0,1]. Since ∂a = γ[S^j], these discs cancel in pairs with opposite orientation. Join the pairs by disjoint tubes D^j x [0,1], possible since j+1 >= 3, constant along the tube, and send the rest to p. Now only the V simplices of a are not collapsed. The part that goes to p is connected and its edges have length 0, so the diameter is at most polynomial in R. ∎

*Consequences.* (a) Theorem G needs only the volume bounds, so two separate bounds are enough. (b) For a group of type F_∞, Riley's version of polynomial contractibility is equivalent to the version of Ji and Ramsey *together with* a polynomial Dehn function. (c) What is left of Engel's Question 1: is there a group of type F_∞ with polynomial filling of cycles in all dimensions, but without a polynomial Dehn function? The details to write out are the cell structures in the collars where a cell that is not collapsed has collapsed cells in its boundary.

## Searches

Three web searches:
1. higher order Dehn functions fillings of spheres by balls versus cycles by chains, contractible asymptotic cones, polynomially bounded cohomology
2. Engel "polynomially contractible" groups Ji-Ramsey Riley higher-order Dehn functions equivalence question answered asymptotic cones isocohomological
3. Behrstock Drutu combinatorial higher dimensional isoperimetry divergence filling cycles spheres asymptotic cones homological filling functions groups type F_n

Fetched: arXiv 1205.0308 (pages 1 to 12 read), 2603.25890, 0805.0584, 0808.3762, math/0608174, 1004.4253 (these five through a tool that returns excerpts). Not checked: every paper that cites Engel.

---

Note by the prover, not by the reviewer: the reviewer read the first version. The sentences R1 to R9 were put in afterwards, almost word for word, and the reviewer has not read them in place. "Corollary 1" here is the corollary of the page. "Corollary 2" and Theorem B, which the reviewer mentions, belong to another text and are not part of this page; one sentence of the review that asked for a change in that other text was left out here, at the end of R6.
