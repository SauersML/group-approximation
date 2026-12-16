---
rg: 2
id: euclidean-building-lattices-are-monotileable-proof
kind: route
title: Ping-pong with several strongly regular elements on the chambers at infinity
target: euclidean-building-lattices-are-monotileable
requires: [ping-pong-tile-lemma]
---
## 0. Reductions and standard facts

**Extensions (Chou).** If a normal subgroup K of G and G/K are monotileable, so is G. (Let F ⊂ G be finite, T̄ a finite tile of G/K containing its image, S and C sets of representatives in G of T̄ and of a set of centres. The finitely many k in K with ks in F for some s in S lie in a finite tile T_K of K = ⊔ eT_K. Then T_KS contains F and G = ⊔ csK = ⊔ cKs = ⊔ (ce)(T_KS).) The type-preserving elements of G form a normal subgroup of finite index, because the set of types is finite, which still acts properly and cocompactly, and the kernel of its action on Δ is finite. Finite groups are monotileable. So we may assume that *G is type-preserving and acts faithfully on Δ*.

*Conventions.* Apartments are those of the complete system of apartments. A reducible Euclidean building is a product of irreducible ones, and its cells are products of simplices; vertices, panels and chambers are meant in this sense. A special vertex is then a product of special vertices, and sectors, links and ∂Δ are products or joins, so the facts below hold for Δ because they hold for the factors; a gallery in a product is minimal exactly when its projections to the factors, without repetitions, are minimal. If Δ is a tree, all vertices are special, Y is the set of ends, two ends are opposite if they are different, and the panel of a link is the empty simplex.

Let Y be the set of chambers of the spherical building at infinity ∂Δ. We use the following standard facts (Abramenko and Brown, *Buildings*, Chapters 4, 5 and 11).

- (E1) For a special vertex v and ξ in Y there is exactly one sector S(v, ξ) with vertex v and chamber at infinity ξ. If an apartment A contains v and ξ is a chamber of ∂A, then S(v, ξ) ⊂ A. The germ of S(v, ξ) at v is a chamber ξ_v of the link of v, which is a thick finite spherical building, and every chamber of the link is of this form.
- (E2) If ξ_v and η_v are opposite, then ξ and η are opposite, and an apartment contains S(v, ξ) and S(v, η). If ξ and η are opposite, exactly one apartment A(ξ, η) has both at infinity, and ξ_v, η_v are opposite for every special vertex v in it.
- (E3) If ξ is a chamber of ∂A and of ∂A', then A ∩ A' contains a sector S(v, ξ) for some special vertex v.
- (E4) For special vertices x, v let U_x(v) be the set of all ξ in Y with v in S(x, ξ). Y has a compact metrizable topology in which the sets U_x(v), with v in the interior of some sector at x, are open and closed, and for fixed x form a basis. The topology does not depend on x. (Two chambers ξ, η are close if S(x, ξ) and S(x, η) agree on a large ball around x; there are finitely many possibilities on each ball, so Y is compact. A sector at x that contains v contains the convex hull of x and v, and this hull contains a given ball of the sector as soon as v is far from its bounding walls. For regular buildings see Parkinson, [arXiv math/0604058](https://arxiv.org/abs/math/0604058), Theorem 3.17.) If v_n in S(x, ξ) moves away from all walls that bound this sector, then every neighbourhood of ξ contains U_x(v_n) for large n. Automorphisms act by homeomorphisms, and ξ ↦ ξ_v is locally constant.
- (E5) A minimal gallery lies in an apartment. A gallery whose type is a reduced word is minimal.

For η in Y let Opp(η) be the set of chambers opposite to η. If a type-preserving automorphism g fixes two opposite chambers ξ, η in Y, then it preserves A(ξ, η) and acts on it as an element of the affine Weyl group that fixes a chamber at infinity, that is, as a translation.

**Two facts on a thick spherical building Σ.**

- (F1) *Two chambers c, d have a common opposite chamber.* Among the chambers opposite to c let e be one with the greatest distance from d. If e is not opposite to d, then e has a panel P such that all other chambers of P are farther from d than e. As e is opposite to c, all chambers of P except one are opposite to c. P has at least three chambers, so some e' ≠ e in P is opposite to c and farther from d, a contradiction.
- (F2) *The intersection of all apartments that contain a chamber c is the closed chamber c; so it contains no two opposite points.* Let u be a point outside the closed chamber c and let A be an apartment containing c and u. Some panel P of c spans a wall of A that has c in one closed half α and u outside α. Let e be a chamber containing P that is not in A. There is an apartment A' that contains α and e (standard for a half apartment and a chamber with a panel on its boundary wall). Then A ∩ A' is an intersection of half apartments of A, contains α and does not contain the chamber of A on the other side of P, so A ∩ A' = α, and u is not in A'.

## 1. Opposition

*The set of opposite pairs is open in Y × Y. Every Opp(η) is open and dense. Y has no isolated points.*

If ξ, η are opposite, let v be a special vertex in A(ξ, η). All pairs (ξ', η') with ξ'_v = ξ_v and η'_v = η_v are opposite by (E2), and they form a neighbourhood of (ξ, η).

Density: let U_x(v) be a basic open set that contains ξ, with v in the interior of S(x, ξ). Let A be an apartment that contains S(x, ξ), and let ζ be the chamber of ∂A opposite to ξ in ∂A. Then x lies in S(v, ζ). By (F1) there is a chamber of the link of v opposite to both ζ_v and η_v, and by (E1) it is ξ'_v for some ξ' in Y. So ξ' is opposite to η. An apartment A'' contains S(v, ζ) and S(v, ξ'). In A'' the point x lies in the sector S(v, ζ), so v lies in the opposite sector S(x, ξ'). So ξ' is in U_x(v).

If ξ were isolated, then Opp(ξ) would contain ξ, by density.

## 2. Strongly regular elements

*Credit.* The statement of this section is due to Jolissaint and Robertson ([arXiv math/0004052](https://arxiv.org/abs/math/0004052), Proposition 3.7), for elements that translate a periodic apartment; see also Caprace and Ciobotaru ([arXiv 1304.6210](https://arxiv.org/abs/1304.6210), Theorem 1.2 and Proposition 2.10) for the existence of strongly regular elements and pointwise limits. We give a complete proof.

Call a type-preserving automorphism a *strongly regular* if it preserves an apartment A and acts on it as a translation whose direction lies in the interior of a chamber a⁺ of ∂A. Let a⁻ be the opposite chamber of ∂A. The two chambers do not depend on the choice of A: all axes of a are parallel, so they have the same two ends, and a⁺ and a⁻ are the chambers that contain these ends in their interiors. Then a⁻¹ is strongly regular too, with (a⁻¹)⁺ = a⁻.

*If K ⊂ Opp(a⁻) is compact and W is a neighbourhood of a⁺, then aⁿK ⊂ W for all large n.*

Let p be a special vertex of A. For a special vertex q let O_q be the set of ξ in Y with ξ_q opposite to a⁻_q; it is open and closed. For m ≥ 0 let p_m = a⁻ᵐp. Then p_{m+1} lies in the interior of S(p_m, a⁻). We have O_{p_m} ⊂ O_{p_{m+1}}: if ξ is in O_{p_m}, an apartment contains S(p_m, ξ) and S(p_m, a⁻), hence p_{m+1}, and it is A(ξ, a⁻), so (E2) applies at p_{m+1}. Every ξ in Opp(a⁻) lies in some O_{p_m}: by (E3) the intersection A ∩ A(ξ, a⁻) contains a sector S(q, a⁻), and p_m lies in it for large m; now use (E2) at p_m. As K is compact, K ⊂ O_{p_m} for some m.

Let ξ be in K and n > m. Then aⁿξ lies in O_q for q = aⁿp_m = aⁿ⁻ᵐp, since a fixes a⁻. An apartment contains S(q, aⁿξ) and S(q, a⁻), and p lies in S(q, a⁻). So q lies in S(p, aⁿξ), that is, aⁿξ is in U_p(aⁿ⁻ᵐp). In A the vertex aⁿ⁻ᵐp lies in S(p, a⁺), and it moves away from its walls as n grows. By (E4) U_p(aⁿ⁻ᵐp) ⊂ W for large n.

## 3. Elements that fix finitely many generic chambers fix a vertex

*For every special vertex v there are nonempty open sets Ω_0, …, Ω_N in Y such that every type-preserving automorphism that fixes a chamber in each Ω_i fixes v. A type-preserving automorphism that is trivial on Y is trivial on Δ.*

Fix a chamber c_0 of the link of v, let c_1, …, c_N be all chambers opposite to c_0, and let Ω_i be the set of ξ in Y with ξ_v = c_i. Let g fix ξ_i in Ω_i for i = 0, …, N. For i ≥ 1 the apartment A_i = A(ξ_0, ξ_i) contains v, by (E2). The automorphism g preserves A_i and acts on it as a translation. Suppose that gv ≠ v. All points gᵏv, k in ℤ, lie in A_i on one line ℓ, the geodesic line through v and gv. Since geodesics in Δ are unique, ℓ is the same line for every i, so ℓ ⊂ A_i for every i. So the two opposite directions of ℓ at v lie in the apartment of the link of v that contains c_0 and c_i, for every i. Every apartment of the link that contains c_0 is of this form. By (F2) both directions lie in the closed chamber c_0, which is impossible. So gv = v.

If a type-preserving automorphism is trivial on Y, then it fixes every special vertex. Every apartment is the convex hull of its special vertices, so the automorphism is trivial on Δ.

## 4. Strongly regular elements with prescribed ends

*The pairs (g⁺, g⁻), for g in G strongly regular, are dense in the set of opposite pairs in Y × Y.*

*Credit.* This follows from Ballmann and Brin (*Orbihedra of nonpositive curvature*, Publ. Math. IHÉS 82, 1995, Theorem 8.9): if a group acts properly and cocompactly on a Euclidean building, every compact subset of an apartment lies in an apartment on which its stabilizer acts cocompactly. Their proof uses the same stationary measure on galleries and the same recurrence as the proof below, which we found without knowing theirs and keep for completeness.

*Galleries.* Let A_0 be the model apartment and W its affine Weyl group. Let τ in W be a translation whose direction lies in the interior of a chamber at infinity. Choose a chamber C_0 and a point o in its interior such that the line L_0 through o and τo meets no face of codimension two or more; a generic o has this property. This line is not parallel to any wall. It passes through the chambers …, C_0, C_1, C_2, … one after the other, and C_{i+l} = τC_i for some l ≥ 1. It crosses every wall at most once, so all finite parts of this gallery are minimal. Let s_i be the type of the panel between C_{i−1} and C_i. Then s_{i+l} = s_i.

Call a sequence (D_i) of chambers of Δ, with i in an interval of ℤ, *admissible* if D_{i−1} ≠ D_i have a common panel of type s_i, for all i. By (E5) a finite admissible sequence lies in an apartment, and there is a type-preserving isomorphism from this apartment to A_0 that maps each D_i to C_i. By compactness (Δ is locally finite) the same holds for infinite admissible sequences.

*A stationary measure.* Let Z be the set of G-orbits of pairs (D, i) with D a chamber of Δ and i in ℤ/l. It is finite. Consider the random walk on pairs that goes from (D, i) to (D', i + 1), where D' is chosen uniformly among the chambers different from D in the panel of D of type s_{i+1}. It is G-invariant, so it induces a Markov chain on Z. Give the orbit of (D, i) the mass 1/|G_D|, where G_D is the finite stabilizer. *This measure is stationary.* Let y be the orbit of (D', i + 1), let P be the panel of D' of type s_{i+1}, and let q = |P| − 1. The number q is the same for every pair that leads to y. By the orbit formula for G_D, the mass that arrives at y in one step is the sum of 1/(q|G_{D,D''}|) over the G-orbits of pairs (D, D'') of different chambers in a common panel of type s_{i+1} with D'' in the orbit of D'; here G_{D,D''} = G_D ∩ G_{D''}. Every such orbit contains a pair (D, D') with D ≠ D' in P, and by the orbit formula for G_{D'}, acting on the chambers of P other than D', the sum equals |G_{D'}|⁻¹ Σ 1/q, summed over the q chambers D ≠ D' of P. So it is |G_{D'}|⁻¹.

A finite Markov chain with a stationary measure that is positive on every state has no transient states: if y can be reached from x, then x can be reached from y. This also gives paths of positive length: take one more step before returning. The second coordinate i shows that the length of a path from the orbit of (D_0, 0) to itself is a multiple of l. So we get

(R) *if D_0, …, D_{nl} is admissible, there are g in G and N > n such that this sequence can be extended to an admissible sequence D_0, …, D_{Nl} with D_{Nl} = gD_0.* Since s_{i+l} = s_i, the same holds for sequences that begin at any multiple of l.

*Closing up.* In (R) put D_{i+kNl} = gᵏD_i for 0 ≤ i < Nl and all k in ℤ. As g is type-preserving, (D_i), i in ℤ, is admissible, and D_{i+Nl} = gD_i for all i. Let A be an apartment that contains all D_i, with a type-preserving isomorphism to A_0 mapping D_i to C_i, and let ℓ ⊂ A be the line that corresponds to L_0. Since g : D_i → D_{i+Nl} and τᴺ : C_i → C_{i+Nl} are type-preserving, g maps ℓ ∩ D_i to ℓ ∩ D_{i+Nl}. So g maps ℓ to itself and moves it by a translation, in the direction in which i grows. The two ends of ℓ lie in the interiors of two opposite chambers ξ⁺, ξ⁻ of ∂A, which g therefore fixes. So g preserves A = A(ξ⁺, ξ⁻) and acts on it as a translation in the direction of ℓ. Hence g is strongly regular, with g⁺ = ξ⁺ and g⁻ = ξ⁻.

*Density.* Let (ξ, ζ) be an opposite pair. Choose a type-preserving isomorphism from A_0 to A(ξ, ζ) such that the direction of τ corresponds to a point in the interior of ξ; then the direction of τ⁻¹ corresponds to a point in the interior of ζ. Let D_i be the image of C_i, let x be a special vertex of D_0, and let x_n be the vertex of D_{nl} of the same type, which corresponds to the translate by τⁿ. For n ≥ 1 apply (R) to the sequence D_{−nl}, …, D_{nl}, which has 2n periods, and close up. We get g_n in G and an apartment A_n that contains D_{−nl}, …, D_{nl}, in the same position as in A(ξ, ζ). In A(ξ, ζ) the vertex x_n lies in the interior of S(x, ξ) and moves away from its walls as n grows, and x_{−n} does the same in S(x, ζ). By the same position, x_n lies in S(x, g_n⁺) and x_{−n} in S(x, g_n⁻). So g_n⁺ is in U_x(x_n) and g_n⁻ is in U_x(x_{−n}). By (E4) (g_n⁺, g_n⁻) converges to (ξ, ζ).

## 5. Generic chambers are moved by every nontrivial element

*For g ≠ 1 in G the closed set of fixed points of g in Y has empty interior.*

*Credit.* For groups acting simply transitively on the vertices of a building of type Ã₂ this is due to Robertson and Steger (Theorem 4.3.2 in their paper on boundary actions of triangle buildings, as quoted by Jolissaint and Robertson). We found no reference for other types.

Suppose that g is trivial on a nonempty open set O ⊂ Y. By Section 4 there is a strongly regular a in G with a⁻ in O. Put g_n = aⁿga⁻ⁿ. If ξ is in Opp(a⁺), then a⁻ⁿξ lies in O for large n, by Section 2 for a⁻¹. So g_nξ = ξ for all n ≥ n(ξ). Let v be a special vertex. As Opp(a⁺) is open and dense, it meets each of the sets Ω_i of Section 3. So g_n lies in the stabilizer G_v for all large n. This group is finite, so there is h in G_v with g_n = h for infinitely many n. Then hξ = ξ for every ξ in Opp(a⁺), and by density h is trivial on Y. By Section 3 h = 1, so g = 1.

## 6. The tile

Let F ⊂ G be finite; we may assume that F is not empty.

*Repelling side.* (Jolissaint and Robertson, Theorem 3.8, cover Y in the same way and squeeze each part of the cover into a given open set. What has to be added for a tile is that the sets z_j⁻¹W_i are small as well.) Every ξ in Y lies in some Opp(r) with r in Y. As Y is compact and has a basis of open and closed sets, there are k ≥ 3 different points r_1, …, r_k in Y and nonempty open and closed sets K_j ⊂ Opp(r_j) with K_1 ∪ … ∪ K_k = Y. (To have k ≥ 3, add further points.) Since opposition is open and K_j is compact, there are disjoint open sets R_j ∋ r_j with K_j ⊂ Opp(r) for all r in R_j.

*Attracting side.* We choose strongly regular elements h_1, …, h_k in G, one after the other, with Q_j := h_j⁻ in R_j and P_j := h_j⁺ such that

- (a) bP_j ≠ P_j for all b ≠ 1 in FF⁻¹;
- (b) bP_i ≠ P_j for all b in FF⁻¹ and i ≠ j, and P_i is opposite to P_j for i ≠ j;
- (c) t⁻¹P_i ≠ Q_j for all t in F and all i, j.

This is possible. For given h_1, …, h_{j−1} the pairs (P, Q) in Y × R_j for which P is opposite to Q and to P_1, …, P_{j−1}, P is not fixed by any b ≠ 1 in FF⁻¹, P is not in the finite sets FF⁻¹P_i and FQ_i for i < j, P is not in FQ, and Q is none of the finitely many points t⁻¹P_i for i < j, form an open and dense subset of Y × R_j, by Sections 1 and 5. (FF⁻¹ is closed under inverses.) So by Section 4 one of them is (h_j⁺, h_j⁻) for a strongly regular h_j in G.

*Neighbourhoods.* The points t⁻¹P_i, for t in F and 1 ≤ i ≤ k, and Q_1, …, Q_k are pairwise different, by (a), (b), (c) and because the R_j are disjoint. Choose pairwise disjoint open neighbourhoods N(t, i) of t⁻¹P_i and N_j of Q_j, so small that each of them is contained in one of the sets K_1, …, K_k and contains none of them. This is possible. The K_j are open and cover Y. Each K_j is open and Y has no isolated points, so for each of our finitely many points and each j there is another point of K_j, and the neighbourhood can be chosen without it. Let W_i be a compact neighbourhood of P_i with t⁻¹W_i ⊂ N(t, i) for all t in F and W_i ⊂ Opp(P_j) for all j ≠ i.

Put z_j = h_jⁿ. By Section 2 we can fix n so large that for all j

- z_jK_j ⊂ W_j, because K_j ⊂ Opp(Q_j) = Opp(h_j⁻);
- z_j⁻¹W_i ⊂ N_j for all i ≠ j, because W_i ⊂ Opp(P_j) = Opp((h_j⁻¹)⁻).

*The hypotheses of `ping-pong-tile-lemma`.* The elements z_j are not in F: if z_j = t in F, take i ≠ j, then t⁻¹W_i lies in N(t, i) and in N_j, which are disjoint. They are distinct: if z_j = z_m with j ≠ m, take i different from both, then z_j⁻¹W_i lies in N_j and in N_m. Condition 1 holds by the choice of the K_j and of n. The pieces are the sets t⁻¹W_i ⊂ N(t, i) with t in F, and z_j⁻¹W_i ⊂ N_j with i ≠ j. So pieces with different first entries are disjoint. The sets W_i are pairwise disjoint, because the sets t⁻¹W_i are, for one t in F. This is condition 2. Condition 3 holds by the choice of the neighbourhoods.

So F ∪ {z_1, …, z_k} is a tile of G. ∎
