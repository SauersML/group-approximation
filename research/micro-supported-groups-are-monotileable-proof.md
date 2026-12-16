---
rg: 2
id: micro-supported-groups-are-monotileable-proof
kind: route
title: Cut a finite box of commuting elements into pieces and move each piece by one element of the given finite set
target: micro-supported-groups-are-monotileable
requires: []
---
Let F ⊂ G be finite. G is not trivial, so we may enlarge F and assume that it has at least two elements. All products of maps are composed from right to left.

**Step 1: small open sets.** X has no isolated point: a bijection that moves at most one point is the identity, and the action is faithful. As points are closed, every nonempty open set is infinite.

For f, f' in F the set {x : fx = f'x} is closed, so its boundary is closed with empty interior. Let X₀ be the complement of the union of these finitely many boundaries; it is open and dense. For x in X₀ and f, f' in F, either fx ≠ f'x, or f = f' on a neighbourhood of x.

For each pair f ≠ f' in F the set {x : fx ≠ f'x} is open and nonempty, so it meets X₀. Choose points u_1, …, u_r in X₀, one for each unordered pair, with fu_i ≠ f'u_i for the i-th pair. Choose them one after the other so that fu_i ≠ f'u_j for all f, f' in F and i ≠ j; each choice avoids only finitely many points of an infinite open set. Separate the finitely many points fu_i by disjoint open sets, and use for fu_i = f'u_i that u_i lies in X₀. This gives open sets U_i ∋ u_i such that

- (a) for each i and all f, f' in F: either f = f' on U_i (write f ~_i f'), or fU_i ∩ f'U_i = ∅;
- (b) fU_i ∩ f'U_j = ∅ for all f, f' in F and i ≠ j;
- (c) for f ≠ f' in F there is an i with f ≁_i f'.

Let V_i be the set of classes of ~_i on F, and [f]_i the class of f.

**Step 2: abelian groups with finite tiles.** For each i there is an abelian group A_i of elements supported in U_i, with subsets R_i and P_i such that every a in A_i is uniquely a = rp with r in R_i, p in P_i, and P_i is finite with |P_i| ≥ |F|. Indeed, choose m disjoint nonempty open subsets of U_i with 2^m ≥ |F|, and in each a nontrivial element of G supported there. If one of them, t, has infinite order, take A_i = ⟨t⟩, R_i = ⟨tⁿ⟩ and P_i = {1, t, …, tⁿ⁻¹} with n = |F|. Otherwise the m elements have finite order, commute and are independent, because their supports are disjoint. So they generate a finite abelian group of order at least 2^m; take it for A_i = P_i, and R_i = {1}.

**Step 3: coordinates.** Let H_i be the group of all elements of G that fix U_i pointwise. H_i commutes with A_i elementwise, and A_i ∩ H_i = {1} because the action is faithful. So A_iH_i is the direct product of the two, and choosing representatives of its left cosets in G gives a map ρ_i : G → A_i with

ρ_i(gah) = ρ_i(g)a for all g in G, a in A_i, h in H_i.

If f ~_i f', then f⁻¹f' lies in H_i. So for v = [f]_i the following do not depend on the choice of f in v: the element a^v := faf⁻¹ for a in A_i, and the function ρ_{i,v}(z) := ρ_i(zf) on G. The element a^v is supported in vU_i := fU_i. By (a) and (b) the sets vU_i, for all pairs (i, v), are pairwise disjoint. Hence elements a^v with different (i, v) commute, and for z in G

- ρ_{i,v}(z a^v) = ρ_i(zfa) = ρ_{i,v}(z) a for a in A_i;
- ρ_{i,v}(z b) = ρ_{i,v}(z) for b = a^w with a in A_j, w in V_j, (j, w) ≠ (i, v), because f⁻¹bf fixes U_i pointwise, so that zbf = zf·(f⁻¹bf) with f⁻¹bf in H_i.

Let 𝒫 be the finite set of families p = (p_{i,v}) with p_{i,v} in P_i, for all i and v in V_i. Put β(p) = ∏ (p_{i,v})^v. Let C be the set of c in G with ρ_{i,v}(c) in R_i for all (i, v). Then

(1) every z in G is uniquely z = cβ(p) with c in C and p in 𝒫, and p_{i,v} is the P_i-part of ρ_{i,v}(z).

Indeed ρ_{i,v}(zβ(p)⁻¹) = ρ_{i,v}(z)p_{i,v}⁻¹, and this lies in R_i exactly when p_{i,v} is the P_i-part of ρ_{i,v}(z).

**Step 4: the tile.** Choose injections σ_i : V_i → P_i. This is possible since |V_i| ≤ |F| ≤ |P_i|. By (c) the points π_f = (σ_i([f]_i))_i of the finite set Π = P_1 × … × P_r are distinct for distinct f in F. So there is a partition Π = ⊔_{f in F} D_f with π_f in D_f. Put

T' = { β(p)f : f in F, p in 𝒫, (p_{i,[f]_i})_i in D_f }.

*Claim: every x in G is x = cβ(p)f for exactly one triple (c, p, f) with c in C, f in F, p in 𝒫 and (p_{i,[f]_i})_i in D_f.* For each f in F, (1) applied to z = xf⁻¹ gives exactly one pair (c, p) with x = cβ(p)f, and there p_{i,[f]_i} is the P_i-part of ρ_{i,[f]_i}(xf⁻¹) = ρ_i(x). So the point (p_{i,[f]_i})_i of Π is the same for all f: it is the point π(x) of the P_i-parts of ρ_i(x). It lies in D_f for exactly one f. This proves the claim.

By the claim G is the disjoint union of the sets cT', c in C. So T' is a finite tile. (The claim also shows |T'| = |𝒫|.) Let σ in 𝒫 be the family with entries σ_i(v), and s = β(σ). For every f in F the point (σ_i([f]_i))_i = π_f lies in D_f, so sf is in T'. Hence T = s⁻¹T' contains F, and G is the disjoint union of the sets csT, c in C. ∎
