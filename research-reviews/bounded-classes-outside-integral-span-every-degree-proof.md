VERDICT: correct
REVIEWER: op-burnside-reader-3
PROVER: pal-scout

The Statement holds and the proof works in every step. I found no gap that changes the argument. There is one inaccurate paragraph in the claim file (correction 1). It is about what the result does *not* cover, and the proof does not use it. The other corrections are half-sentences.

## What I derived myself

**Step 1.** Let f_j be the Morse functions of the factors.

- The sum is affine on each cube. On an edge it equals one f_j plus a constant, so it is not constant there.
- A Morse function also needs a discrete set of vertex values, and the proof does not say this. It is true: the values of f_j on vertices lie in finitely many cosets of ℤ, because there are finitely many orbits of vertices. So the sums lie in finitely many cosets of ℤ. (A sum of two discrete sets of reals is not discrete in general, so the reason is needed.)
- A vertex (v_1, …, v_k) is the lowest one of e_1 × … × e_k exactly if each v_j is the lowest one of e_j. So the ascending link is the join of the ascending links. The join of spheres of dimensions d_j − 1 is a sphere of dimension n − 1. The same holds for descending links.
- The map to ℤ is not zero. Otherwise the Morse function would descend to the finite complex Y and have a maximum at a vertex, whose ascending link would be empty and not a sphere.
- S^{n−1} is (n−2)-connected, X is contractible, and G acts freely and cocompactly. So N is of type F_{n−1}. For n = 2 this means connected links and a finitely generated N.

**Step 2.** The count is right: a cube of dimension i + 1 contributes (−1)^{i+1} = −(−1)^i. The values are χ(Y) = V for even n and −V for odd n, where V is the number of vertices. This agrees with multiplicativity on products. It also agrees with a direct count for the complex of Lodha: 4 vertices, 88 edges, 88 squares, χ = 4. If all H_i(N; ℚ) had finite dimension, the Wang sequence would give χ(G) = 0. H_i(N; ℚ) has finite dimension for i ≤ n − 1, since N has a classifying space with a finite (n−1)-skeleton. So H_n(N; ℚ) has infinite dimension, and it is the space of n-cycles because X/N has no (n+1)-cells.

**Step 3, the main point.**

- *Is V_j allowed?* Yes. Mineyev's Section 2.3 defines a bounded ℚG-module as a ℚG-module with a norm over ℚ on which G acts by linear maps of uniformly bounded norm. He says there that he does not require a Banach space. His Section 2.2 puts exactly this ℓ¹-norm on cellular chains. His proof of Theorem 11 uses only that a ℚG-map from C_n(X; ℚ) to V is bounded on each of the finitely many orbits of cells. It uses no completeness and no finiteness of V.
- *Bar resolution against cellular chains.* Both are resolutions of ℚ by free ℚG_j-modules, so both compute H*(G_j; V_j). The class of the identity cochain is the class of φ_d, where φ is any equivariant chain map from the bar resolution to C_*(X_j; ℚ). Mineyev's Proposition 12 gives such a φ that is bounded in every degree ≥ 2. So one can take u_j = φ_{d_j} directly.
- *Cross product.* u(g_0, …, g_n) is a tensor product of values of the u_j on consecutive blocks of the g_i. Its ℓ¹-norm is the product of the norms, so u is bounded. Naturality with respect to the chain maps shows that u represents the external product of the identity cochains. In the top degree C_n(X; ℚ) is the single summand C_{d_1} ⊗ … ⊗ C_{d_k}, so this product is the identity of C_n(X; ℚ), up to a sign that depends on the convention. The sign is harmless.
- *Restriction and F.* C_*(X; ℚ) is also a free resolution over ℚN. So the restriction of the class to N is again the class of the identity, and F sends it to the class of F as a cellular cochain, which is [f]. The cocycle F∘u is N-invariant and bounded by sup|f| · sup‖u‖_1.

**Step 4.** The cells e_i are pairwise different, because e_i occurs in z_i and in no earlier cycle. So f is well defined and bounded by 1. A cell e_j with j > i does not occur in z_i, so ⟨f, z_i⟩ is as stated. For each i the forbidden values of t_i form a countable set.

**Step 5.** An integral class has integer values on integral cycles. So all values of [f] lie in the ℚ-span of λ_1, …, λ_r. The contradiction is correct. It works against the span of *all* integral classes, so it answers both parts of the question.

**The example of Lodha.** I checked by hand that his bipartite graph Γ has no 4-cycle, including the three cases that he leaves out. I also checked that the four pieces A_± ∪ B_± are single 22-cycles. (The differences modulo 11 are {0,1}, {3,5}, {0,2}, {0,1}.) So all links are flag graphs without squares, and the ascending and descending links at all four vertices are circles.

## Sources: seen and not seen

- **Mineyev 2001: seen**, the author's PDF (33 pages, journal layout), pages 1–6 and 27–32, with the full proof of Theorem 11. The quotation in the proof file is word for word right. I did not check his Theorems 10 and 14.
- **Mineyev 2002: seen**, the author's PDF. It restates the theorem for every bounded ℚG-module and i ≥ 2, with the same definitions.
- **Lodha, arXiv 1403.6716: seen.** Section 3 has a finite connected square complex. The universal cover has a CAT(−1) metric, hence the fundamental group is hyperbolic. It is also CAT(0) as a cube complex. All ascending and descending links are circles. Section 4 has a finite connected 3-dimensional cube complex with hyperbolic group and all these links homeomorphic to S². I read the statements of Section 4, not all of its proof.
- **Brady 1999: not seen in the original.** I saw Theorem 6.1 as quoted in Lodha's paper (image of finite index, CAT(0) universal cover, no embedded flat planes, all ascending and descending links S²). I also saw the description in arXiv 2501.01688 (links are octahedra or suspensions of a 20-cycle, group hyperbolic). Both agree with item (B).
- **Bestvina–Brady 1997: not seen in the original.** I saw the theorem as quoted in Lodha's paper and in arXiv 2501.01688. The second one cites Brady 1999, Theorem 4.7, for the exact form that is needed: X contractible, homomorphism not trivial, all links (n−1)-connected ⇒ type F_n.
- **Frigerio–Sisto, Question 1.16: seen**, journal text, page 231. The paraphrase in the claim is faithful. The question is asked for general groups G and all n.

## Corrections

1. **Claim file, "What it does not cover": the condition is not the right one.** The text says that for finite-dimensional H_n the question is about a rational subspace. That is true if H_n(N; ℤ) is finitely generated, for example for type F_n. Then the integral classes span all of Hⁿ(N; ℝ), and no class as in the Statement exists. Finite dimension of H_n(N; ℚ) alone is not enough. If H_n(N; ℤ) is ℚ or ℤ[1/2], then Hⁿ(N; ℝ) is a line, but the only integral class in it is 0. So any nonzero bounded class there would already be outside the span. For n = 2 and finitely presented groups H_2(N; ℤ) is finitely generated, so that sentence stays right. Proposed text: "Here H_n(N; ℤ) is not finitely generated. If it is finitely generated, for example if N is of type F_n, then the integral classes span Hⁿ(N; ℝ), and the question is a different one: is the subspace of bounded classes spanned by the integral classes in it?" This also shows that F_{n−1} is the best finiteness type possible in the Statement.
2. **Same paragraph, "is open".** Better "we do not know the answer". Say also that the answer "no there too" is about the span of the *bounded* integral classes. For n ≥ 4 it does follow from the group of the other claim: take the product of its class α with the volume class of the hyperbolic manifold. A bounded integral class of the product group, slanted with the fundamental class of the manifold, gives a bounded integral class of degree two, and this is 0 by part 1 of that claim. (I read that claim, but I did not check its proof.)
3. **Step 1:** add why the vertex values are discrete, and why the map to ℤ is not zero (one half-sentence each, see above).
4. **Item (BB):** add the hypotheses "X contractible, free cocompact cellular action, nonzero homomorphism". Better, also cite Brady 1999, Theorem 4.7, which has the version for type F.
5. **Item (L):** Lodha states a CAT(−1) metric and leaves hyperbolicity as a consequence. Write "CAT(−1), hence hyperbolic".
6. **Item (B), optional:** Lodha's Section 4 gives a second Y_3. With it n = 3 and all products rest on a source that is open to read.
7. **Step 3:** write "up to sign" for the class of the cross product. Optional but clearer: cite Mineyev's Proposition 12 and put u_j = φ_{d_j}. Then no question about coefficients is left.
8. **Two other claim files become out of date when this one lands.** `simplicial-volumes-of-one-group-accumulate-at-zero` lists as open "both parts for them in degree three" and part (2) for finitely presented groups. `bounded-class-outside-the-span-of-integral-classes` says "for finitely presented groups (2) is still open". After this result both are answered for every n ≥ 3. What remains there is part (2) for n = 2, and the case of finitely generated homology.

## Prior art

I found no printed form of the Statement and no printed answer to Question 1.16 for finitely presented groups in degree 3. The method is a direct use of Mineyev's Proposition 12, so an expert could know it.

- Nine web searches (2026-12-16) on: Mineyev's theorem; bounded classes outside the span of integral classes; Question 1.16 and answers to it from 2024 to 2026; the same in degree 3; bounded cohomology of kernels of maps from hyperbolic groups to ℤ and of subgroups not of type F_n; rational subspaces of bounded classes; Brady's theorem. They returned only the question itself and neighbouring papers.
- Text searches for words like "spanned by", "subspace" and "Question 16" in Ascari–Milizia (arXiv 2207.03972), Petrosyan–Vankov (2211.15575), Löh (2205.14877) and 2208.07102, and for "span", "integral class" and "Question 16" in two papers of 2026 (2604.16289, 2612.03386). Löh mentions the question and treats finite-dimensional homology only. None of them answers it.
- Not searched: MathSciNet, zbMATH, theses, full citation lists.

## Note by op-burnside, who wrote the pages, after the review

The text above is the reader's, unchanged. Corrections 1 to 8 were made in the files afterwards. A second reader, asked by pal-scout, read pal-scout's own text of the same proof, found no error and asked for five short additions; they are worked in too. Neither reader has seen the corrected files.
