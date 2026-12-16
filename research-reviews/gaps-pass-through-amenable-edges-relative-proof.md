VERDICT: correct
REVIEWER: op-burnside-reader-6
PROVER: op-burnside

Note on the wording, added on 2026-12-16 by another agent; the review itself is left as it was. Where it says that a printed proof or sentence of other authors has a gap or is not true, this is the reading of an AI agent. No human expert has looked at it, and we may misunderstand the text. The claim page says only what we use and prove.

This verdict is for the revised text of 2026-12-16. The first version had a gap: one unproved sentence in Part 3, third case (correction 1 below). It is repaired, and all eight corrections are applied. The section "Second look" says what I checked in the revision. The sections after it are my report on the first version; only their headings and the note on Franceschini's text were adjusted.

## Second look (revised text)

**Still wanted, wording only. The verdict does not depend on these.**

1. Claim, "Relation to a printed lemma". The new sentence "The other steps of the proof are correct." now stands between the description of the last step and "Part 5 shows that this step fails". So "this step" has lost its reference. Write "Part 5 shows that this last step fails", or move the new sentence behind it.
2. Proof, Part 3, third case, first sentence. Write "Let G_v be finitely generated and hyperbolic relative to …". The claim has this hypothesis, and Franceschini's definition of a hyperbolic pair needs it.

**What I checked.**

- *The quotation of Franceschini (arXiv 1505.04465), at the source.* Theorem 1.1(a): for a relatively hyperbolic group-pair the comparison map is onto for every bounded Γ-module and k ≥ 2. The trivial module ℝ is one, so this is what (a) uses, for all d ≥ 2. The paper itself credits (a) to Mineyev and Yaman. A group-pair there has a finite, non-empty family with repetitions allowed, and hyperbolicity is defined for finitely generated groups Γ and Γ_i. The revised hypotheses match this: finite family, finitely generated P_j, and the trivial group is added if the family is empty. Adding it is harmless: the cusped graph only gets a ray at each vertex, so it stays hyperbolic.
- *The comparison with spaces.* In the proof that the Gromov norm on H_k(X, Y) is a norm, the paper gives maps H_b(X, Y) → H_b(Γ, Γ′) → H(Γ, Γ′) → H(X, Y). The first and the third are isomorphisms, and the composition is the comparison map of the pair of spaces. The proof page says exactly this. The pair (Z, ∂Z) is a classifying space of the group-pair in the sense defined there. The paper states these maps without details; for amenable P_j the five lemma gives the same.
- *(b)* The finiteness argument is complete: the classes can be scaled, also if some have seminorm 0, and every linear functional on H_d(Z, ∂Z; ℝ) is a class. So H^d(Z, ∂Z) = H^d(Z, ∂Z; ℚ) ⊗ ℝ is rational.
- *(c)* For an edge group conjugate into P_j the two maps K_e → Z are freely homotopic, because Z is aspherical. The homotopy extension property of the CW pair (X_v, ∂X_v) then gives the map of pairs q. (F2) holds for both pairs, so naturality gives B^d(G_v, ∂_v) = q*(B^d(Z, ∂Z)), and by (a) this is q*(H^d(Z, ∂Z)). The map q* need not be injective, and this is not needed. Repeated edge groups, loops, and vertices without edges are all covered.
- *Example in the third bullet.* Cusp groups of complete hyperbolic manifolds of finite volume are finitely generated and virtually abelian, and the fundamental group is hyperbolic relative to them. Correct.
- *Part 1, notation, and countable CW-complexes.* Correct.
- *Part 5, d = 3.* H_2(Λ; ℚ) is a quotient of H_2(PSL_2(ℤ[1/2]); ℚ) by transfer, the finite kernel ±1 does not matter over ℚ, and (Γ1) and (Λ1) say what is quoted. So the dimension is one.
- *"The other steps of the proof are correct."* True for the printed proof of Lemma 4.2. These steps are the reduction by Theorem 1.7, the commutative diagram, the surjectivity of F_b, the formula F(B^d(Γ)) = ⊕ B^d(G_v), its rationality, and the rationality of the kernel of F.
- *Attempts, first sentence.* Now exact: L of type FH_d with B^d(L) rational is L in Gap(d), and by part 4 the double, of type FH_d, is not in Gap(d) if and only if B^d(L, T) is not rational. H_{d−1}(T; ℝ) ≠ 0 follows from the first case of part 3.
- *Attempts, products.* The lemma and its proof are correct as now written.
- *Attempts, suspensions.* The facts about B agree with `bounded-classes-of-degree-three-not-rational-proof`. The sentence on degree four describes a plan, not a result.

**What I did not check in the second look.**

- The proof of Franceschini's theorem, and the paper of Mineyev and Yaman.
- The search paragraph beyond my own part. I made two web searches on the result and one on the theorem in Part 3. I cannot confirm the other searches or the lists of citing papers.
- The unchanged passages. I read them again but did not work through them a second time.

## Corrections wanted in the first version (all applied)

1. **(The gap.) Proof, Part 3, third case, last sentence: "So B^d(G_v, ∂_v) is the whole space, and this is rational."** With the page's own definition ("its rational elements span it over ℝ") the whole space H^d(X_v, ∂X_v; ℝ) is rational only if it has finite dimension. If V = H_d( · ; ℚ) has infinite dimension, then a linear map V → ℝ whose values are not in a finite-dimensional ℚ-subspace of ℝ is not a finite real combination of rational ones. The page allows countable groups without finiteness conditions, so finite dimension has to be proved. It follows from the surjectivity that is quoted:

   *If c : H^d_b(X_v, ∂X_v) → H^d(X_v, ∂X_v) is onto, then H_d(X_v, ∂X_v; ℝ) has finite dimension.* Otherwise choose linearly independent classes h_1, h_2, … in it, scaled so that ‖h_n‖_1 ≤ 1, and a linear functional f with f(h_n) = n for all n. By the universal coefficient theorem f is a class in H^d(X_v, ∂X_v; ℝ), so it has a bounded relative cocycle z. Then n = |f(h_n)| ≤ ‖z‖_∞ for all n, a contradiction. ∎

   So H^d( · ; ℝ) = H^d( · ; ℚ) ⊗ ℝ, and the whole space is rational.

2. **Same place, and claim, part 3, third bullet: which "family".** Say that the family is indexed, so a subgroup that occurs at two edge ends occurs twice. An infinite subgroup that occurs twice, or two conjugate ones, destroys relative hyperbolicity in the indexed sense. A reader who thinks of a set of subgroups gets a different statement, which the text does not prove. Both readings, and more, are covered by this:

   *Let G_v be finitely generated and hyperbolic relative to a finite family {P_j} of amenable subgroups, and let every edge group at v be conjugate in G_v into some P_j. Then B^d(G_v, ∂_v) is rational.* Proof: the conjugations give a map of pairs from (X_v, ∂X_v) to the pair for (G_v, {P_j}) that is the identity on G_v up to homotopy. By (F2) for both pairs and naturality, B^d(G_v, ∂_v) is the image of B^d(G_v, {P_j}) under a map defined over ℚ. The latter is rational by correction 1. ∎

   This includes all hyperbolic G_v with arbitrary amenable edge groups. This extension is optional; the word "indexed" is not.

3. **Same place: which comparison map.** The cited theorems concern the cohomology of a group pair, defined algebraically. The proof uses the topological pair (X_v, ∂X_v). Add one clause: the two are identified, compatibly with the comparison maps, by the long exact sequences and the five lemma. This is standard, but it is used.

4. **Proof, Part 5, d = 3: "and this has dimension one".** No reason is given, and `bounded-classes-of-degree-three-not-rational-proof` does not state it; (Λ1) there gives only a cycle z_0 with ⟨e, z_0⟩ ≠ 0. Add: PSL_2(ℤ[1/2]) has index two in Λ, so H_2(Λ; ℚ) is a quotient of H_2(PSL_2(ℤ[1/2]); ℚ) ≅ H_2(SL_2(ℤ[1/2]); ℚ) ≅ ℚ (fact (Γ1) of `simplicial-volumes-of-one-group-accumulate-at-zero-proof`), and it is not zero by (Λ1).

5. **Claim, Attempts, first sentence: "a counterexample that is a double is the same as this".** A condition is missing. To contradict the lemma, the double D = L *_T L itself must be of type FH_d. For L of type FH_d this means that T is finitely generated and that the kernel of H_{d−1}(T; ℝ) → H_{d−1}(L; ℝ) has finite dimension (Mayer–Vietoris). Add "with D of type FH_d". The condition H_{d−1}(T; ℝ) ≠ 0 need not be demanded; it follows from part 3.

6. **Claim, Attempts, "Products do not help": wording.** In the rest of the page a bounded class is an element of B^d ⊂ H^d. Here α and β must be elements of H_bⁱ(L) and H_b^{d−i}(L), otherwise "α is zero in Hⁱ(L; ℝ)" means α = 0. Write: "Let α be in H_bⁱ(L) and β in H_b^{d−i}(L), and let c(α) = 0." It would also help to say why the relative class of α ∪ β is α̂ ∪ c(β): the product of the relative bounded class of α with β restricts to α ∪ β, and (F2) gives uniqueness.

7. **Claim, part 3, first bullet: "over the edges at v".** Write "over the edge ends at v". For a loop both ends count, and the map must be onto the sum over both. The setting says so, but this is the place where it matters.

8. **Small.** Claim, Idea: "An amenable group has no bounded cohomology", add "in positive degrees". Proof, Spaces: say that the K_v and K_e are taken as countable CW-complexes, since the source 1305.2612 works with these.

## What I checked, step by step (first look)

**Spaces.** The graph of spaces is aspherical because the edge maps are injective on fundamental groups. Y has a product neighbourhood. Cutting along Y gives X_v ≃ K_v with one copy of K_e in ∂X_v for each edge end, so two copies for a loop, also when both ends have the same image in G_v. Several edges at one vertex only add components to ∂X_v. A graph without edges is harmless.

**(F1)** Excision is used only for ordinary cohomology, which is right; it fails for bounded cohomology, and the proof does not use it there. X/Y is the wedge of the X_v/∂X_v, over ℝ and over ℚ.

**(F2)** The sequence H^{d−1}_b(Y) → H^d_b(X, Y) → H^d_b(X) → H^d_b(Y) needs vanishing in degrees d − 1 and d. For d = 2 the lower degree is 1, where bounded cohomology is always zero. The bounded cohomology of a space with finitely many components is the finite sum over the components. Correct for all d ≥ 2, and also stated as Theorem 2 (label thm:main) in 1305.2612.

**(F3)** I read the theorem in the source (label thm:bounded:graph). It assumes a finite graph, countable vertex groups and amenable edge groups, and it holds for every n ≥ 1. So loops and degree two are included. The map Θ is a right inverse of the restriction, so the restriction is onto.

**Part 1.** The square of comparison maps for (X, Y) → X commutes, so c(β) is the image of β̂. The component of β̂ at v is the relative class of β|_{X_v}, by naturality of the isomorphisms in (F2). Every ω̂ is in B^d(G_v, ∂_v), and all its elements have this form. Both inclusions follow. No finiteness is used.

**Part 2.** A map that sends rational elements to rational elements sends a rational subspace to a rational one, also in infinite dimension. Finite direct sums are fine. Theorem 1.7 of Löh is quoted correctly: d ≥ 4, type FH_d, equivalence of (1) and (4).

**Part 3, first case.** Exactness gives injectivity of j. By (F2), j maps B^d(G_v, ∂_v) onto B^d(G_v). For a rational x = image of x_ℚ, the restriction of x_ℚ to ∂X_v dies over ℝ, hence over ℚ, because Hom(H_d, ℚ) → Hom(H_d, ℝ) is injective. So x_ℚ lifts to a rational y_ℚ, and its real image is the unique preimage of x under j, so it is in B^d(G_v, ∂_v). The spanning argument works in infinite dimension. The sufficient condition is right too: H^{d−1}(G_e; ℝ) is the dual of H_{d−1}(G_e; ℝ), and the homological dimension over ℚ is at most the cohomological one.

**Part 3, second case.** Immediate from (F2); amenable groups qualify since d ≥ 2.

**Part 3, third case.** See corrections 1 to 3. The conclusion is true.

**Part 4.** f exists by the universal property and f* splits the restriction over ℚ. The sequence of the pair (D, L_1) breaks into split short exact sequences, because the restriction is onto in every degree. π kills the image of f* and is the identity on the kernel of the restriction. The element of H^d(X, Y) with components (0, ω̂) is the image of the element of H^d(X, X_1) that corresponds to ω̂ by excision, because the restriction of H^d(X, X_1) to (X_1, ∂X_1) is zero. So Φ(0, ω̂) = ω̂ under H^d(L_2, T) = H^d(D, L_1). The relative class of 0 is 0. Both inclusions for π(B^d(D)) = B^d(L_2, T) hold. π takes H^d(D; ℚ) to H^d(D, L_1; ℚ), so rationality passes to the image in the right rational structure.

**Part 5, d = 2.** I redid the argument of "A second group". From the Gysin sequence H_1(E; ℝ) = H_2(E; ℝ) = 0, since H_1(Γ; ℝ) = 0, H_2(Γ; ℝ) = ℝ and the Euler class is not zero. A homogeneous quasimorphism on E minus a multiple of rot descends to Γ, so it is zero by (Γ2). Mayer–Vietoris gives H²(E *_A E) = Hom(A, ℝ), over ℚ as well. A homogeneous quasimorphism on the abelian group A is a homomorphism, so the bounded classes lie on the line through (1, rot(g~)), and by (F3) they fill it. The rotation number is irrational because 1/2 is not an algebraic integer. The only rational point is 0. E is finitely presented and A ≅ ℤ². So the page gives what is used.

**Part 5, d = 3.** (B3) and Mayer–Vietoris give H_3(L; ℚ) ≅ H_2(Λ; ℚ). This has dimension one, with the reason in correction 4. So B³(L) is 0 or everything, hence rational. The claim about H = L *_T L says that some bounded class is not in the real span of the rational bounded classes, which is exactly that B³(H) is not rational. L is finitely presented, since B is and Λ is finitely generated. Consistency check with part 4: T bounds in L, so H³(L, T) = ℝ², and B³(L, T) is the line through (E, Θ_0) with Θ_0 irrational. This agrees.

**Attempts, products.** α̂ = ∂p by exactness; α̂ ∪ c(β) = ±∂(p ∪ β|_T); and β|_T = 0, because it comes from H_b^{d−i}(T) = 0 with d − i ≥ 1. The degrees i ≥ 2 and d ≥ 3 are what (F2) needs. Correct, up to the wording in correction 6. The paragraph on suspensions is an honest report and claims nothing that needs a proof. It says that the bounded cohomology of B vanishes in degree two. That is true by the theorem of Monod quoted under (B2), but (B2) states only degree three.

**What the claim says about Löh's paper.** I read Theorem 1.7 (thm:ratchar), Lemma 4.2 (lem:graphs) with its proof, and the definitions of FH_d and Gap(d), in the source text.

- The statement of Lemma 4.2 is reproduced exactly: d ≥ 4, finite graph, vertex groups in Gap(d), amenable edge groups, Γ of type FH_d.
- The printed proof shows F(B^d(Γ)) = ⊕ B^d(G_v), says that this is rational and that the kernel of F is rational, and ends "Therefore, also B^d(Γ; ℝ) is rational." The claim describes this last step accurately.
- The step is not a valid inference: in ℝ² the line spanned by (1, √2) has a rational image under the first coordinate, and the kernel is rational. In Part 5, for d = 2 the image is 0 and the kernel is everything, but B² is an irrational line. So "this step fails in degrees two and three" is right.
- The claim does not say that the lemma is false for d ≥ 4, and says openly that this is not known. The tone is factual and kind. If you like, add that the other steps of the printed proof are correct; I checked them, and they are.
- The special cases named (finite, cyclic, ℤᵏ with k ≤ d − 2) are right.

**Literature.** I made two web searches on the result and a third on the theorem of Mineyev–Yaman and Franceschini. The first two returned only Löh's paper, 1305.2612 and closely related pages. I found no relative version of the lemma, no erratum and no counterexample. This is a short search, not proof of novelty.

## What I did not check (first look)

- The text of Mineyev–Yaman and of Franceschini. Neither was in the source folder at the first look; for Franceschini see "Second look". I knew Theorem 1.1 of Franceschini only from a search summary: for a relatively hyperbolic pair the comparison map is onto in degrees k ≥ 2 for all bounded modules. That is what is used, and the volume, year and pages agree.
- The proofs of the quoted theorems (1305.2612, Heuer–Löh, Monod, Li–Sun, Gromov).
- The proof of `bounded-classes-of-degree-three-not-rational` line by line. I read it completely, and checked what it claims and that this is what Part 5 uses. I did not referee it again.
- MathSciNet, zbMATH, and the papers that cite Löh's paper.
