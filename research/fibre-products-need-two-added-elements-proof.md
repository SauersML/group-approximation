---
rg: 2
id: fibre-products-need-two-added-elements-proof
kind: route
title: The commuting normal subgroups reach every direction in every factor, so the long elements can be chosen there, with independent coordinates
target: fibre-products-need-two-added-elements
requires: [tile-cost-counts-the-factors, completing-finite-sets-counts-direct-factors]
---
We quote the proof of `tile-cost-counts-the-factors` (by ga-trees) as [T] and the proof of `completing-finite-sets-counts-direct-factors` as [C].

## 1. The theorem

**Setting.** Let X_1, …, X_n, n ≥ 1, be geodesic hyperbolic spaces, and S = {1, …, n}. Let Γ be a group that acts on the disjoint union of the X_s such that every g in Γ maps every X_s isometrically onto some X_{gs}. So Γ acts on S. Let Γ_s be the stabilizer of s in Γ. We assume that the action of Γ_s on X_s is of general type, and we write Λ_s for its limit set. Then gΛ_s = Λ_{gs} for g in Γ. We say that g in Γ is *trivial at* s if gs = s and g fixes every point of Λ_s. We assume:

- **(H1)** If gs = s and g fixes every point of a nonempty open subset of Λ_s, then g is trivial at s.
- **(H2)** For every s there is an element of Γ that is trivial at all t ≠ s, but not trivial at s.

Let Γ_0 be the group of all elements of Γ that are trivial at every s. It is a normal subgroup.

**Theorem.** Let G be a group with a finite normal subgroup K such that G/K is isomorphic to Γ/Γ_0. Then k(G) = |K| + n − 1. If H is a subgroup of finite index in G, then k(H) = |H ∩ K| + n − 1.

We write Ḡ = G/K = Γ/Γ_0. For an element x of Ḡ the number xs, the map x : Λ_s → Λ_{xs}, and the words "trivial at s" make sense. An element of Ḡ that is trivial at every s is 1.

## 2. The commuting normal subgroups

For s in S let N_s be the group of all elements of Γ that are trivial at all t ≠ s. By (H2) it is not contained in Γ_0. We have Γ_0 ⊂ N_s, and gN_sg^{−1} = N_{gs} for g in Γ. So N_s is normal in Γ_s. (Every element of N_s fixes all of S, since it fixes all t ≠ s.)

By (H1), the quotient of Γ_s by the elements that are trivial at s is in 𝓗, with limit set Λ_s. So (A) in Step 1 of [T] applies to Γ_s. After Lemma 1 it applies in the same way to N_s, and to every subgroup of Γ_s that acts on X_s with general type and limit set Λ_s.

**Lemma 1.** *The action of N_s on X_s is of general type, and its limit set is Λ_s.*

*Proof.* Let o be a point of X_s. Suppose that N_so is bounded, of diameter at most D. For h in Γ_s and g in N_s we have d(gho, ho) = d(h^{−1}gho, o) ≤ D, since h^{−1}gh ∈ N_s. So g moves every point of the orbit Γ_so by at most D, and it fixes every point of Λ_s. So all elements of N_s are trivial at s, and N_s ⊂ Γ_0, a contradiction. So N_s has unbounded orbits. By Gromov's classification the action of N_s is horocyclic, lineal, focal or of general type. In the first three cases N_s has a canonical set of one or two points at infinity: the unique fixed point in the horocyclic and the focal case, and the two limit points in the lineal case. As N_s is normal in Γ_s, this set is invariant under Γ_s. This is impossible for an action of general type. So N_s acts with general type. Its limit set is closed, not empty, contained in Λ_s and invariant under Γ_s. For every point ξ at infinity and every nonempty open subset U of Λ_s there is a loxodromic h in Γ_s with h^+ ∈ U and h^− ≠ ξ, by (A) in Step 1 of [T], and h^kξ → h^+. So every nonempty closed invariant set contains Λ_s. ∎

*The lower bound.* Let N̄_s be the image of N_s in Ḡ. For s ≠ t the groups N_s and N_t normalize each other, since both fix all of S, and their intersection is Γ_0. So N̄_s and N̄_t commute. An element of N̄_s that lies in the product of the other N̄_t is trivial at s and at all t ≠ s, so it is 1. So the product of the N̄_s is their direct sum. It is normal in Ḡ, and conjugation permutes the N̄_s. By Lemma 1 every N_s contains an element that is loxodromic on X_s. Its powers are not trivial at s, so its image in N̄_s has infinite order. By part 2 of `completing-finite-sets-counts-direct-factors`, k(G) ≥ |K| + n − 1.

## 3. Lengths

Choose base points o_s in X_s. Let O_s be the set of all points xo_t in X_s, with x in Γ and t in S (so xt = s).

**Lemma 2.** *There is C ≥ 0 such that every g in Γ that is trivial at s moves every point of O_s by at most C.*

*Proof.* For every t choose three different points ξ_1, ξ_2, ξ_3 of Λ_t. There is a number R such that their pairwise Gromov products at o_t are at most R, and we take the same R for all t. Let p = xo_t ∈ O_s. The points xξ_i of Λ_s have pairwise Gromov products at most R at p. As g fixes them, they also have pairwise Gromov products at most R at gp. In a hyperbolic space two points with this property for the same three points at infinity have distance at most C, where C depends only on R and the hyperbolicity constant. ∎

For p, q in O_s let d′(p, q) be the infimum of d(p, gq) over all g in Γ_0. By Lemma 2, |d′ − d| ≤ C on O_s. As Γ_0 is a normal subgroup that acts by isometries, d′ is a pseudometric, it is invariant under Γ, and d′(p, gq) = d′(p, q) for g in Γ_0. From now on we use only d′ and write d for it. As d′ and d differ by a bounded amount, there is δ ≥ 0 such that for all s and all p, q, u in O_s the Gromov products (p|q) = ½(d(o_s, p) + d(o_s, q) − d(p, q)) satisfy

(1) (p|q) ≥ min((p|u), (u|q)) − δ.

For x in Ḡ and s in S let [x]_s be the point xo_t with t = x^{−1}s. It lies in O_s. (It is defined up to the action of Γ_0, which does not change any distance. So Ḡ acts on the disjoint union of the quotients O_s/Γ_0, and d is defined there.) Let |x|_s = d(o_s, [x]_s), and let (x|y)_s be the Gromov product of [x]_s and [y]_s in X_s. Let

‖y‖_s = |y^{−1}|_s = d(o_s, y^{−1}o_{ys}) = d(yo_s, o_{ys}).

For b in Ḡ we have b[x]_s = [bx]_{bs} and bo_s = [b]_{bs}. So

(2) (bx|by)_{bs} differs from (x|y)_s by at most |b|_{bs}, and ‖yb‖_s differs from ‖y‖_{bs} by at most |b|_{bs}.

For the first part note that (x|y)_s is the Gromov product of [bx]_{bs} and [by]_{bs} with base point bo_s in place of o_{bs}. For the second part, ‖yb‖_s = d(ybo_s, o_{ybs}) and ‖y‖_{bs} = d(yo_{bs}, o_{ybs}).

If z in Ḡ fixes all of S and g = xz^{−1}, then for all s

(3) (x^{−1}|z^{−1})_s + (g^{−1}|z)_s = |z|_s, ‖g‖_s = ‖x‖_s + |z|_s − 2(x^{−1}|z^{−1})_s, ‖x‖_s = ‖g‖_s + |z|_s − 2(g^{−1}|z)_s.

Indeed, put q = o_{xs} = o_{gs}. The points are [x^{−1}]_s = x^{−1}q, [z^{−1}]_s = z^{−1}o_s, [g^{−1}]_s = zx^{−1}q and [z]_s = zo_s. We have |z^{−1}|_s = |z|_s, d(x^{−1}q, z^{−1}o_s) = d(zx^{−1}q, o_s) = ‖g‖_s and d(zx^{−1}q, zo_s) = ‖x‖_s. Now (3) follows from the definition of the Gromov product.

**Lemma 3.** *Let 𝓑 ⊂ Ḡ be finite with 1 ∈ 𝓑 = 𝓑^{−1}, and L ≥ 1. There is M ≥ 1 such that for every ℓ there are z̄_1, …, z̄_L in Ḡ, which fix all of S, with the following properties. For every s let Z_s be the list of the 2L points [z̄_1]_s, [z̄_1^{−1}]_s, …, [z̄_L]_s, [z̄_L^{−1}]_s in X_s. We call two members of Z_s and Z_t* of the same name *if they have the same index and the same sign.*

- (P1) (bz|z′) ≤ M in X_{bs} for all s, all b in 𝓑, all members z of Z_s and z′ of Z_{bs}, except if b is trivial at s and z, z′ have the same name;
- (P2) |b|_s ≤ M for all b in 𝓑 and all s;
- (P3) |z̄_i|_s ≥ ℓ for all i and s.

*Proof.* If b in 𝓑 fixes s and is not trivial at s, then the points of Λ_s that are fixed by b form a closed set with empty interior, by (H1). Λ_s is infinite without isolated points, by (A) in [T]. So we can choose points y_{s,1}, …, y_{s,2L} in Λ_s, for s = 1, …, n, one after the other, outside all these closed sets and different from all points by, where b is in 𝓑 and y was chosen before. As 𝓑 = 𝓑^{−1}, we get by_{s,i} ≠ y_{bs,j} for all b in 𝓑 and all s, i, j, except if b is trivial at s and i = j. This stays true if the points are moved a little. By Lemma 1 and (A) in [T] there are h_{i,s} in N_s, for i = 1, …, L, that are loxodromic on X_s, with h_{i,s}^+ close to y_{s,2i−1} and h_{i,s}^− close to y_{s,2i}, such that these points have the same property. For N ≥ 1 let z̄_i be the image of h_{i,1}^N h_{i,2}^N ⋯ h_{i,n}^N in Ḡ. For t ≠ s the elements h_{i,t}^N are trivial at s. So by Lemma 2 the points [z̄_i]_s and [z̄_i^{−1}]_s have distance at most nC from h_{i,s}^No_s and h_{i,s}^{−N}o_s, up to the bounded difference between d and d′. For N → ∞ these points converge to h_{i,s}^+ and h_{i,s}^−. Sequences that converge to different points at infinity have bounded Gromov products. So there is M such that (P1) and (P2) hold for all N ≥ 1. For large N we have (P3). ∎

## 4. The upper bound

Let L = |K| + n − 1, and let F ⊂ G be finite and not empty. As in [C] we may assume 1 ∈ F. Let F̄ be its image in Ḡ and 𝓑 = F̄F̄^{−1}. Take M from Lemma 3, let M′ = 3(M + δ) and ℓ > 20(M + δ), and take z̄_1, …, z̄_L from Lemma 3 for this ℓ. By (P1) for b = 1 and (P3) they are different, since (z̄_i|z̄_i)_s = |z̄_i|_s ≥ ℓ > M. By (P2) and (P3) they are not in 𝓑, which contains F̄ and F̄^{−1}. Choose z_i in G over z̄_i, and let T = F ∪ {z_1, …, z_L}. We check the assumptions of the proposition in Section 3 of [C].

**Bad indices.** The index i is *bad for* y ∈ Ḡ *in the coordinate* s if (y^{−1}|z̄_i^{−1})_s > M′. By (1) and (P1) with b = 1, at most one index is bad for y in the coordinate s. An index is *free for* y if it is bad for y in no coordinate. We call y *crowded* if n different indices are bad for y. Then in every coordinate exactly one index is bad, and |K| − 1 indices are free for y. If y is not crowded, at least |K| indices are free.

**(a)** *If y is crowded and b ≠ 1 is in 𝓑, then yb is not crowded.* Choose s such that b is not trivial at s. Then b^{−1} maps X_{bs} to X_s and is not trivial at bs (if b^{−1} fixed bs and all points of Λ_{bs}, then bs = s and b would be trivial at s). Let i be bad for y in the coordinate bs. By (2), (b^{−1}y^{−1}|b^{−1}z̄_i^{−1})_s > M′ − M. If j were bad for yb in the coordinate s, then (b^{−1}y^{−1}|z̄_j^{−1})_s > M′, and by (1) (b^{−1}z̄_i^{−1}|z̄_j^{−1})_s > M′ − M − δ > M. This contradicts (P1) for b^{−1} and bs. So no index is bad for yb in the coordinate s.

**Centres.** Let γ = yρ^{−1} be the centre for y and a role ρ. For every s let e_s = [z̄_i]_s if ρ = z̄_i, and e_s = [z̄_j^{−1}]_s if ρ = 1 and j is the bad index for y in the coordinate s. It is a member of Z_s. Then

(4) ([γ^{−1}]_s | e_s) > M′ for all s.

For ρ = 1 this is the definition of a bad index. For ρ = z̄_i we have (γ^{−1}|z̄_i)_s = |z̄_i|_s − (y^{−1}|z̄_i^{−1})_s ≥ ℓ − M′ > M′ by (3). Now let z̄_j ≠ ρ and v = γz̄_j. Then [z̄_j]_s and e_s are different members of Z_s. By (P1), (1) and (4), (γ^{−1}|z̄_j)_s ≤ M + δ. With (3) for x = v and g = γ we get

(5) ‖v‖_s ≥ ‖γ‖_s + ℓ − 2M − 2δ and (v^{−1}|z̄_j^{−1})_s ≥ ℓ − M − δ, for all s.

**(b)** *Let γ and γ′ be the centres for y, ρ and y′, ρ′. If γt = γ′t′ with t, t′ in T̄, t ≠ ρ and t′ ≠ ρ′, then γ = γ′.* Let v = γt, and let e_s, e′_s belong to y, ρ and y′, ρ′. Suppose γ ≠ γ′.

- *t and t′ in F̄.* Then b = γ′^{−1}γ = t′t^{−1} ≠ 1 is in 𝓑. Choose s such that b is not trivial at s. As γ′^{−1} = bγ^{−1}, (4) and (2) give ([γ′^{−1}]_{bs}|be_s) > M′ − M. Also ([γ′^{−1}]_{bs}|e′_{bs}) > M′. So (be_s|e′_{bs}) > M′ − M − δ > M, against (P1).
- *One of them in F̄*, say t in F̄ and t′ = z̄_j (the other case is the same with the roles exchanged). Let b = t^{−1} ∈ 𝓑. By (5) for γ′ and z̄_j ≠ ρ′ (note v = γ′z̄_j), (v^{−1}|z̄_j^{−1})_{bs} ≥ ℓ − M − δ > M′ for all s. As v^{−1} = bγ^{−1}, (4) and (2) give ([v^{−1}]_{bs}|be_s) > M′ − M. So (be_s|[z̄_j^{−1}]_{bs}) > M′ − M − δ > M for all s. If ρ = z̄_i, then e_s = [z̄_i]_s and [z̄_j^{−1}]_{bs} do not have the same name, against (P1). If ρ = 1, then t ≠ 1, so there is an s such that b is not trivial at s, against (P1).
- *t = z̄_i and t′ = z̄_j.* By (5) for γ and for γ′, and by (1), (z̄_i^{−1}|z̄_j^{−1})_s ≥ ℓ − M − 2δ > M. So i = j by (P1), and γ = vz̄_i^{−1} = γ′.

**(c)** For y in Ḡ let N(y) = Σ_s ‖y‖_s ≥ 0. For b in 𝓑, |N(yb) − N(y)| ≤ nM by (2) and (P2), since s ↦ bs is a permutation of S. Let h(y) = N(y) if y is not crowded, and h(y) = N(y) − nM − 2 if y is crowded. So h ≥ −nM − 2 is bounded from below. *If γ is the centre for y, ρ, and y′ = γt with t in T̄, t ≠ ρ, then h(y′) > h(y) + 1.*

- *ρ = z̄_i.* The index i is bad for y in no coordinate. So by (3) ‖γ‖_s ≥ ‖y‖_s + ℓ − 2M′ for all s, and N(γ) ≥ N(y) + n(ℓ − 2M′). If t is in F̄, then N(y′) ≥ N(γ) − nM; if t = z̄_j, then N(y′) ≥ N(γ) by (5). So h(y′) ≥ N(y) + n(ℓ − 2M′ − 2M) − 2 ≥ N(y) + 12n − 2 > N(y) + 1 ≥ h(y) + 1.
- *ρ = 1.* Then y is crowded and γ = y. If t is in F̄, then t ≠ 1, so y′ = yt is not crowded by (a), and h(y′) = N(y′) ≥ N(y) − nM = h(y) + 2. If t = z̄_j, then by (5) h(y′) ≥ N(y) + n(ℓ − 2M − 2δ) − nM − 2 > h(y) + 1.

So by the proposition T is a tile with |F| + |K| + n − 1 elements. With Section 2, k(G) = |K| + n − 1.

*Finite index.* Let H be a subgroup of finite index in G. The image H̄ of H in Ḡ has finite index and is isomorphic to H/(H ∩ K). Let Γ′ be the preimage of H̄ in Γ. It has finite index in Γ, contains Γ_0, and Γ′/Γ_0 = H̄. We check the setting for Γ′ and the same spaces. The stabilizer of s in Γ′ has finite index in Γ_s, so its action on X_s is of general type with the same limit set. So the words "trivial at s" have the same meaning, and (H1) holds. For (H2) take an element of N_s that is loxodromic on X_s, by Lemma 1. A power of it lies in Γ′, is trivial at all t ≠ s and is not trivial at s. So the first part of the Theorem applies to H with the finite normal subgroup H ∩ K. ∎

## 5. The statement

*Full subdirect products.* Let P be a full subdirect subgroup of H_1 × … × H_n with H_s in 𝓗. So H_s = Γ^s/K^s, where Γ^s acts on a geodesic hyperbolic space X_s with general type, K^s is the group of all elements that fix the limit set Λ_s pointwise, and no nontrivial element of H_s fixes every point of a nonempty open subset of Λ_s. Let Γ be the preimage of P in Γ^1 × … × Γ^n. It acts on every X_s through its projection to Γ^s. This projection is onto: for g in Γ^s there is p in P whose s-th coordinate is the image of g, and p has a preimage in Γ with s-th coordinate g. So Γ is as in the setting, with trivial action on S and with the limit sets Λ_s. (H1) holds by the definition of 𝓗. (H2) holds because P is full: a preimage of a nontrivial element of P ∩ H_s is trivial at all t ≠ s and not at s. An element of Γ is trivial at every s exactly if its image in P is 1. So Γ/Γ_0 = P. The Theorem with K = 1 gives part 1, and with a finite K it gives part 3. Part 4 is the Theorem.

*Part 2.* P is subdirect, since π_1 and π_2 are onto. P ∩ H_1 = ker π_1 and P ∩ H_2 = ker π_2 are not trivial. So k(P) = 2 by part 1.

Suppose that a subgroup P′ of finite index in P is the direct product of two infinite subgroups A and B. For s = 1, 2 let p_s be the projection to H_s. The group p_s(P′) has finite index in H_s, so the group Γ′_s of its preimages in Γ^s acts on X_s with general type and limit set Λ_s. We claim that p_s(A) = 1 or p_s(B) = 1. Suppose not. The group p_s(A) is normal in p_s(P′), since A is normal in P′. The proof of Lemma 1 uses only that N_s is a normal subgroup of Γ_s with an element that is not trivial at s. So it applies to Γ′_s and the preimage of p_s(A), and this preimage acts with general type and limit set Λ_s. So the points a^+ of its loxodromic elements a are dense in Λ_s. An element of p_s(B) commutes with p_s(A). So a preimage b of it satisfies bab^{−1} = ag with g in K^s. The element bab^{−1} is loxodromic with the attracting point ba^+. And (ag)^k = a^kg_k with g_k in K^s for all k, and g_k moves the points of an orbit by a bounded distance (Lemma 2). So ag has the attracting point a^+. Hence ba^+ = a^+ for all these a, and b fixes Λ_s pointwise. So p_s(B) = 1, a contradiction. This proves the claim.

As A ≠ 1, there is an s with p_s(A) ≠ 1, say s = 1, after exchanging the factors if necessary. Then p_1(B) = 1. As B ≠ 1, p_2(B) ≠ 1, so p_2(A) = 1. So A ⊂ P ∩ H_1 and B ⊂ P ∩ H_2, and P′ ⊂ ker π_1 × ker π_2. This is the kernel of the homomorphism P → Q, (x, y) ↦ π_1(x), which is onto. As Q is infinite, P′ has infinite index in P, a contradiction.

If H_1 and H_2 are free, H_1 × H_2 is torsion-free. Now let H_1 = H_2 = H be generated by a finite set E, π_1 = π_2 = π, and Q finitely presented. Then ker π is generated, as a normal subgroup of H, by a finite set R. The group P is generated by the pairs (e, e), e ∈ E, and (r, 1), r ∈ R: if (x, y) is in P, then (x, y) = (xy^{−1}, 1)(y, y) with xy^{−1} in ker π, and ker π × 1 is generated by the elements (grg^{−1}, 1) = (g, g)(r, 1)(g, g)^{−1} with g in H and r in R. In the example ker π is the normal closure of ab^{−1}. ∎
