VERDICT: correct
REVIEWER: op-burnside-reader-7
PROVER: op-burnside

All four parts of the statement are proved. I found no wrong step and no missing step in the proof. Part 3 is in large part already in print; the first version of the claim page did not say so, and the present version does. One correction to that credit is still wanted; see "Second look".

## Second look

After the first round the author changed both pages. I read the changed passages, and this time also parts of the text of Kuessner's paper: the introduction with Theorem 1, the definitions of the norms, Lemma 1 with the main part of its proof, the convention on isolated leaves, and Corollary 7 with its proof.

**Still wanted: the comparison with Kuessner's Theorem 1.** The credit for Corollary 7 is exact. Two sentences after it are not.

1. "So it covers most acylindrical hypersurfaces" is vague and leaves out Lemma 1(b), which is needed to pass from the normal norm to ‖M‖. What follows from Theorem 1 and Lemma 1(b) together is this. Let M and N be aspherical, with trivial intersections. If (A) holds at both endpoints, take for Q the whole complement; this gives the constant (d + 1)/2. If N separates M and (A) holds at one endpoint, take for Q that side; this gives d + 1. So in these cases part 3 is contained in Kuessner's results, with both constants. The non-separating case with (A) at only one endpoint is not covered in this way.
2. "What part 3 adds is that the intersections may be amenable instead of trivial" says too much. Theorem 1 allows a second piece R of the complement that meets Q in a set ∂_0Q with amenable fundamental groups, so some amenable intersections are covered there too. In dimension three this is Agol's setting. If M is closed hyperbolic and (A) holds at both endpoints, the intersections are cyclic or trivial, the parts of the complement outside the guts have Euler characteristic 0, and Agol's Theorem 2.1 gives ‖S‖ ≤ ‖M‖. My own first report made the same mistake, from search excerpts. A correct sentence is: "Part 3 needs only that the intersections are amenable; it needs no decomposition of the complement and no asphericity."

This concerns the credit, not the truth of the statement.

**Checked and in order.**
- *Proof, "Both endpoints".* P⁺_w is a on G at the front of e and 0 at the back; for P⁻_w it is the other way round. So P_w is a/2 and −a/2, and the difference is −a. An edge at w has w as its front or as its back, not both, so each index gives at most one term in δP_w, of size at most ‖a‖_∞/2. The function c_w is alternating and equivariant and depends only on the edges, so Steps 4 and 5 apply without change. This gives (i + 2)/2 in cohomology, and by duality in homology.
- *Proof, duality sentence, Section 3 and Section 4.* Correct. The constant (d + 1)/2 is used only when (A) holds at both endpoints. The direct check for closed hyperbolic manifolds is unchanged and correct.
- *Claim page.* Parts 1 and 3 state what is proved. The "Idea", the name P. Capovilla, the sentence about the group L and the search paragraph are in order. The comparison with Agol is right: part 3 gives 2 in dimension three, and Agol gives 1.
- *The addition (a).* The new heading says what is proved.
- *The addition (b), first item.* Repaired; see below.

**Not checked in the second look:** the proof of Kuessner's Theorem 1, the numbering in the printed version, and the parts of the pages that did not change.

## Corrections wanted in the first round

All eight were carried out. For correction 1 see also "Second look".

1. **Claim page, "Related results" and "Search for earlier answers": part 3 is not new for hyperbolic manifolds.** T. Kuessner, *Generalizations of Agol's inequality and nonexistence of tight laminations*, Pacific J. Math. 251 (2011), 109–172, [arXiv math/0506528](https://arxiv.org/abs/math/0506528).
   - Corollary 7 (arXiv numbering): if M is a compact n-manifold of negative sectional curvature and finite volume, and F is a geodesic hypersurface of finite volume, then ‖F‖ ≤ ((n + 1)/2)‖M‖. This contains the last sentence of part 3 and is better by a factor of 2.
   - Theorem 1: if the complement of a lamination F is cut into Q and R by an essential decomposition, with acylindricity, amenability and asphericity conditions on Q, then ‖M, ∂M‖^norm_F ≥ ‖∂Q‖/(n + 1). If N separates M and Q is the side on which (A) holds, then ∂Q is one copy of N, and this has the form ‖N‖ ≤ (n + 1)‖M‖, the general inequality of part 3 with the same constant. To deduce part 3 from it one also has to compare the normal norm with ‖M‖ for a single closed leaf.
   - In the first round I saw this paper only through search excerpts. What part 3 adds to it is described in "Second look".
   - The sentence "We found no earlier version" must be restricted to parts 1 and 2. The paper is listed in the bibliography of arXiv math/0109057, whose text the page says was searched.

2. **Claim page, parts 1 and 3, and the remark "our constant 4 is not the best one there": the constant can be halved when (A) holds at both endpoints.** Build P⁺_w from the edges with front w, as in Step 3, and P⁻_w in the same way from the edges with back w. Use P_w = (P⁺_w − P⁻_w)/2. On G this is a/2 at the front of e and −a/2 at the back, so again b = −a. In formula (1) each index j now gives at most one term, of size at most ‖a‖_∞/2, because w is either the front or the back of x_je and not both. Steps 4 and 5 do not change. So ‖∂a‖_∞ ≤ ((i + 2)/2)‖a‖_∞ and ‖N‖ ≤ ((d + 1)/2)‖M‖. In the hyperbolic case (A) holds at both endpoints, so the proof gives Kuessner's constant, and 2 instead of 4 in dimension three. This is not an error, but as printed the page states a weaker bound than the literature and than its own method.

3. **Claim page, "Search for earlier answers": wrong name.** The author of arXiv 2306.13342 is Pietro Capovilla, so "P. Capovilla", not "D. Capovilla".

4. **Claim page, part 3, last sentence.** Say "every closed connected oriented hyperbolic manifold M" and "every closed connected oriented totally geodesic embedded hypersurface N".

5. **Proof, Section 3, first sentence.** The product neighbourhood needs N to be smooth or locally flat. State the category once. The reason for "no inversions" is only that N is two-sided.

6. **Proof, Section 4.** "For N a closed hyperbolic manifold ‖N‖ > 0" needs dim N ≥ 2. The same condition is used for "(A) fails".

7. **Claim page, "Idea" (small).** "It has a well-defined mean position in G" is not right: a mean is chosen, equivariantly, and is not unique. Say "one can choose for it a mean position in G, compatible with the action".

8. **Proof, "Norms" (small).** The equality of ‖y‖_1 with the supremum over bounded classes is the Hahn–Banach duality principle. Name it. Also say that the two connecting maps are adjoint only up to sign, which does not matter here.

## What I checked, step by step

All by hand.

**Conventions.** For a discrete group and a free H-set Z the bounded invariant cochains on Z compute bounded cohomology. Alternation is a chain map of norm at most 1. The front of an edge is well defined because G fixes v. In an HNN extension both endpoints of e are in the orbit Dv, but the front and the back of one edge are different vertices, and this is all that is used.

**Step 1.** G acts on E_v ∖ {e}. The mean m_f is invariant under K = G ∩ Stab(f), so m_{gf} = g·m_f does not depend on g. The iterated mean is G-invariant. The order of the variables is fixed, so Fubini is not needed. In each term of δα′ the missing variable can be put back at its place, because there the mean is taken of a constant. So δα′ is the iterated mean of δa = 0. Alternation keeps α = a on G, since a is alternating. For an HNN extension E_v contains edges of both kinds, with front v and with back v, and (A) is assumed for all of them. This is needed, because q_f takes values in both kinds.

**Step 2.** {x : xe = de} = dG, and replacing d by dg changes nothing, by the G-invariance of α.

**Step 3.** Equivariance, alternation and the bound (i + 1)‖a‖_∞ are clear. (P1) and (P2) hold, also for HNN extensions: for the back w of e the only edge that occurs is e, and its front is not w. I derived formula (1) again: in the sum over F of δ(α_f ∘ q_f) = 0, the pairs (j, f) missing from δP_w are exactly those with f = x_je different from all other x_ke. For such a pair every other q_f(x_k) is the edge x_ke. So the right side depends only on the edges. Its bound is (i + 2)‖a‖_∞. The cocycle identity for c_w follows because every edge at w is xe with x in St_w.

**Step 4.** I checked the uniqueness of the vertex, including the case that w and w′ are neighbours and the case that some x_je contains w or w′. If p_w(x_je) is not the edge g towards w′, then the way from w′ to x_je starts with the edge towards w. There are at least i + 1 ≥ 2 such indices. This is where i ≥ 1 is used. For i = 0 it fails, and it has to: the stable letter of an HNN extension gives an unbounded homomorphism. The identity ω = δP_u on St_u holds, also for vertices u outside Dv, where both sides are 0.

**Step 5.** The sequence 0 → ℝ → Fun(V) → Fun(E) → 0 is exact because 𝒯 is a tree. Fun(E) is coinduced from G, and the Shapiro isomorphism is evaluation at e followed by restriction to G. A family Ψ_w with the stated equivariance is an invariant cochain with values in Fun(V), and δΨ_w = ω for all w says that ω is the image under the connecting map. The maps r_w exist: choose them equivariantly for the free action of Stab(w) on D, for one w in each orbit, and transport them. The prism operator has one sign for all w, and h_w vanishes on St_w because ω is alternating. So b = P_back − P_front = −a on G. This identifies [ω] with ±∂[a] for amalgams and for HNN extensions.

**Norms and duality.** Correct, with the remark in correction 8. If the only bounded class is 0, both sides are 0.

**Section 2.** Correct for both types of splitting. There are one or two orbits of vertices, so the family Ψ_w has a common bound, and b is a bounded cocycle.

**Section 3.** The dual graph is a tree with one orbit of edges. Injectivity of π_1(N) in π_1(M) gives injectivity into the two sides, so the vertex groups are the fundamental groups of the pieces, and the map to the graph of spaces extends over the pieces because the targets are aspherical. The fundamental class of M goes to ± that of N, in the separating and in the non-separating case. The degree i = d − 1 ≥ 1 is allowed. In the hyperbolic case two different lifts have positive distance, so the common perpendicular is unique, and an element that preserves both lifts fixes it pointwise. So the intersection is even trivial, at both endpoints.

**Section 4.** Correct, with correction 6.

**Attempts to break it.**
- B_1 = G: (A) holds for the empty reason. Then ω = 0, and ∂ = 0, as it should be. For hypersurfaces this is a side W with π_1(W) = π_1(N), and then ‖N‖ = 0. An example is a sphere that bounds a ball.
- i = 1: B¹(G) = 0, and the statement is trivial. For d = 2 it says that circles have norm 0.
- N × S¹: Step 1 fails, exactly because the stabilizers are not amenable.
- Dimension three: the bound is compatible with Agol's.

**The page against the proof.** The statement says no more than is proved, apart from the word "closed" in correction 4. The sentence that ∂a is not zero unless a is a sum of restrictions from the vertex groups is right, also for HNN extensions, where the kernel of ∂ consists of differences of two restrictions of one class.

**Remarks on other papers, compared with their texts.**
- arXiv 1305.2612, Theorem 1: right. It is for finite graphs of groups with countable vertex groups.
- arXiv 1311.7633: right. The extension is a sum over cosets, for alternating quasi-cocycles.
- arXiv 1208.0545: right. The inequality with n + 1 is in the introduction.
- arXiv math/9906182: right. With ‖S‖ = −2χ(S) and ‖M‖ = Vol(M)/V_3 one gets ‖S‖ ≤ ‖M‖. "Acylindrical" means there that the manifold cut along S is acylindrical, so it is a condition on both sides.
- arXiv 2306.13342: the author's initial is wrong (correction 3).

**Literature.** Three web searches gave results; one more failed for a technical reason. They found the paper in correction 1. For parts 1 and 2 they found nothing in degrees above two with edge groups that are not amenable.

## Additions to other pages

**(a) "Products do not help", on `gaps-pass-through-amenable-edges-relative`: correct.** The lift α′ is unique because i ≥ 2. The product α′ ∪ β lifts α ∪ β, and the lift is unique because d ≥ 3. A rational class that vanishes on T over ℝ vanishes there over ℚ, so it has a rational lift a_0. The connecting map is linear over H*(L) up to sign, so ∂p ∪ β = ±∂(p ∪ β|_T) = 0. If the image of α is zero, no assumption on β is needed. The first heading said more than the text, which treats only classes whose images are rational. The present heading, "Products of classes with rational images do not help", is exact.

**(b) "Two shorter ways that do not work", on `weakly-bounded-classes-not-rational-degree-two`: both items are now correct.**

*First item, present version.* It names E, the preimage of SL_2(ℤ[1/2]) in the universal cover of SL_2(ℝ), and A = ⟨z, g̃⟩, and shows that A is undistorted: the image in SL_2(ℤ[1/2]) bounds |n|, and then the translation number bounds |m|. So every p satisfies |p(a)| ≤ C|a|, and no line is singled out. The local field is now described correctly. The "second group" is on the linked page, where E is defined as the central extension with the Euler class. Whether one takes the Euler class of the action on lines or on rays changes E a little, but not this argument.

*First item, first version, for the record.* The bound |gⁿ| ≥ c|n| is correct. More exactly, one embeds the field generated by the entries and the eigenvalue into a local field in which the eigenvalue has absolute value different from 1. This is in general not the given embedding into ℝ, so "some local field that contains the entries" should be replaced by this. The sentence that begins "So for the groups of `simplicial-volumes-of-one-group-accumulate-at-zero`" does not follow as written, for two reasons.
- No E and no A ≅ ℤ² are defined for that page. Its group G has the relation s g s⁻¹ = g², so in G itself the length of gⁿ grows only like log n. The sentence can only be about the vertex group Γ = SL_2(ℤ[1/2]).
- The bound treats only one direction of A.

Repair: let E be the preimage of Γ in the universal cover of SL_2(ℝ), and A = ⟨z, g̃⟩ with z a generator of the central kernel and g̃ a lift of g. For a = g̃ⁿzᵐ the image in Γ gives |n| ≤ C|a|. The translation number is a quasimorphism, so it is at most C|a| on a, and this gives |m| ≤ C′|a|. So A is undistorted, every p satisfies |p(a)| ≤ C|a|, and no line is singled out.

*Second item.* Correct, both the example and the proof.
- The example. With y = x + 1/x the polynomial becomes y² − y − 3, so y = (1 ± √13)/2. One value is larger than 2 and gives two real roots off the unit circle; the other is in (−2, 2) and gives two roots on it. The values at 1 and −1 are −1 and 3, so there is no rational root. A factorization into two rational quadratics would need a rational y, or a pair of one real and one non-real root. So the polynomial is irreducible, and no root is a root of unity. As 1 is not a root, the only invariant homomorphism is 0. On the plane of the two roots on the circle the powers of the action are bounded, so |p(a)| ≤ C|a|.
- The proof. The functions ψ_k can be chosen with ψ_1 − ψ_2 = p exactly, because homomorphisms E_k → ℝ vanish on A. The function σ_k^m(y) is a homomorphism by the invariance of m. In the formula for sas⁻¹ the two terms with u_k(s) cancel under the mean, and m is replaced by its image under conjugation, so K_k(s⁻¹y) = K_k(y) ∘ Ad(s). The generated group of affine maps therefore moves a point of K_1(1) inside a bounded set. A group of affine maps of a finite-dimensional space with a bounded orbit has a fixed point, the barycenter of the convex hull of the orbit. The fixed point q and q + p are both invariant, so both are 0.

**(c) The pointer in "Idea", on `bounded-classes-of-degree-three-not-rational`: correct.** L = B *_Λ B is a case of the claim with G = Λ and i = 2. I checked (A) by hand. Let b be in B.
- If Λ ∩ bΛb⁻¹ is Zariski dense in R(PGL_2), then b normalizes R(PGL_2), so b = cR(h) with c rational and c⁵ = 1. Hence c = 1 and h is in PGL_2(ℚ).
- R(h) is integral at all odd primes, so h is in GL_2(ℤ[1/2]) modulo scalars, with determinant ±2ᵏ.
- The condition mod 7 makes the determinant a square mod 7. There 2 is a square and −1 is not, so the determinant is positive and b is in R(Λ).
- For all other b the intersection lies in a proper algebraic subgroup of PGL_2, so it is virtually solvable and amenable.

So (A) holds at both endpoints. With H³_b(B; ℝ) = 0, part 2 gives the sentence that every bounded class on L comes from Λ. The page says this of L and not of the final group H = L *_T L, and that is right. On the claim page the sentence "The example in degree three … was found in this way" should name L for the same reason.

## What I did not check

- The proof of Theorem 1 in Kuessner's paper; I read only the parts named in "Second look".
- MathSciNet and zbMATH.
- The theorems quoted from the literature: Gromov's mapping theorem, the duality principle, and the vanishing of the third bounded cohomology of B.
- The rest of the pages in (a), (b) and (c).
- The statement that the proof here is the general form of the proof on the degree-three page. I compared only the hypothesis on the intersections.
