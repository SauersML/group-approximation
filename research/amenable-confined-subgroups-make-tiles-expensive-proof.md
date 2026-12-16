---
rg: 2
id: amenable-confined-subgroups-make-tiles-expensive-proof
kind: route
title: One set with many differences for each of finitely many subgroups; every element of the tile meets one of them inside the amenable subgroup
target: amenable-confined-subgroups-make-tiles-expensive
requires:
  - groups-with-hyperbolic-quotients-have-cheap-tiles
  - cstar-simple-iff-amenable-subgroups-not-confined
  - groups-containing-v-have-linear-tile-cost
---

A tile is a finite set `T ⊂ G` such that `G` is a disjoint union of left translates `cT`, `c ∈ C`. For an infinite group `G` the function `f_G` is nondecreasing. If a finite set `F` with at most `m` elements lies only in tiles with at least `N` elements, then `f_G(m) ≥ N`: enlarge `F` to a set with `m` elements.

## Step 1. The main lemma

**Lemma 1.** *Let `A` be an amenable subgroup of `G`. For `j = 1, …, M` let `F_j, E_j` be finite nonempty subsets of `G` with `E_jE_j⁻¹ ⊆ F_jF_j⁻¹`. Suppose that for every `g ∈ G` there is `j` with `g⁻¹E_jg ⊆ A`. Then every tile that contains `F_1 ∪ … ∪ F_M` has at least `min_j |E_j|` elements.*

*Proof.* Let `T` be such a tile, `G = ⊔_{c ∈ C} cT`. For `t ∈ T` let `S_t = A ∩ Ct`. Every element of `G` is `ct` for some `c ∈ C`, `t ∈ T`. So `A` is the union of the sets `S_t`, `t ∈ T`.

Fix `t`, and choose `j` with `t⁻¹E_jt ⊆ A`. For `e ∈ E_j` put `u_e = t⁻¹et ∈ A`. The sets `S_tu_e`, `e ∈ E_j`, are subsets of `A`. They are pairwise disjoint. Indeed, let `ct·u_e = c't·u_{e'}` with `c, c' ∈ C` and `e, e' ∈ E_j`. Then `cet = c'e't`, so `c⁻¹c' = ee'⁻¹ = ff'⁻¹` for some `f, f' ∈ F_j`. So `c'f' = cf`. As `F_j ⊆ T` and the translates `cT`, `c'T` are disjoint for `c ≠ c'`, it follows that `c = c'`, and then `e = e'`.

Let `ν` be a mean on `A` that is invariant under right translations: a finitely additive probability measure on all subsets of `A` with `ν(Su) = ν(S)` for `u ∈ A`. Then `|E_j|·ν(S_t) ≤ 1`. So

    1 = ν(A) ≤ Σ_{t ∈ T} ν(S_t) ≤ |T| / min_j |E_j|. ∎

## Step 2. Part 1

*Elements of infinite order.* For `n ≥ 1` let `R_n = {0, 1, …, n−1} ∪ {2n−1, 3n−1, …, n²−1}`. This set has `2n − 1` elements. Every integer `e` with `0 ≤ e ≤ n² − 1` is a difference of two of them: let `k = ⌈(e+1)/n⌉` and `i = kn − 1 − e`. Then `1 ≤ k ≤ n` and `0 ≤ i ≤ n − 1`, so `kn − 1` and `i` are in `R_n`, and `e = (kn − 1) − i`.

Let `B_j = ⟨a_j⟩` with `a_j` of infinite order. Given `m ≥ 1`, let `n = ⌊(m−1)/(2M)⌋ + 1`, so `n ≥ m/(2M)`. Put `F_j = {a_j^i : i ∈ R_n}` and `E_j = {a_j^e : 0 ≤ e ≤ n² − 1}`. Then `E_jE_j⁻¹ ⊆ F_jF_j⁻¹` and `|E_j| = n²`. All `F_j` contain 1, so their union has at most `M(2n − 2) + 1 ≤ m` elements. By Lemma 1, `f_G(m) ≥ n² ≥ m²/(4M²)`. Here only `g⁻¹a_jg ∈ A` is needed.

*The general case.* In every `B_j` there are, for every `r ≥ 1`, finite sets `F_j, E_j` that lie in one abelian subgroup of `B_j`, with `|F_j| ≤ r`, `|E_j| ≥ κ_jr²` and `E_jE_j⁻¹ ⊆ F_jF_j⁻¹`, where `κ_j > 0` does not depend on `r`. This is Lemma 3 in the proof of `groups-with-hyperbolic-quotients-have-cheap-tiles`; if `B_j` has elements of infinite or of arbitrarily large finite order, use the first half of its proof in a cyclic group of order at least `r²`. For `m ≥ M` let `r = ⌊m/M⌋ ≥ m/(2M)`. By Lemma 1, `f_G(m) ≥ min_jκ_j · m²/(4M²)`. For `m < M` use `f_G(m) ≥ m ≥ m²/M`. ∎

## Step 3. Part 2, the tree

Let `𝒯` be the tree in which every vertex has three neighbours, drawn in the plane. An automorphism `g` *flips* the vertex `v` if it reverses the cyclic order of the three edges at `v`. The product `gh` flips `v` exactly if one of the following two holds and not the other: `h` flips `v`; `g` flips `h(v)`. So the automorphisms that flip only finitely many vertices form a group `G`. If the image of one vertex, the images of the edges at it, and the set of flipped vertices are known, then `g` is known.

*Vertex stabilizers are amenable.* Let `v` be a vertex and `A` its stabilizer in `G`. For `n ≥ 0` the elements of `A` that flip only vertices at distance at most `n` from `v` form a finite subgroup of `A`. The group `A` is the union of these subgroups, which increase with `n`. So `A` is locally finite and amenable.

*Many commuting flips.* Let `w` be a vertex and `ε` an edge at `w`. There is exactly one automorphism `φ_{w,ε}` that fixes `w` and `ε`, exchanges the two other edges at `w`, and flips only `w`. It fixes every vertex that is connected to `w` through `ε`, and exchanges the other two branches at `w`. Its square flips nothing and fixes the edges at `w`, so it is trivial. A *half-tree* is one of the two components that remain if the interior of an edge is removed. Let `h_1, h_2` be disjoint half-trees. In `h_j` choose infinitely many vertices `w` such that the two branches at `w` that lead away from the complement of `h_j` are disjoint for different `w`: take a ray in `h_j` that starts at the end of the removed edge that lies in `h_j`. Every vertex of this ray has exactly one neighbour in `h_j` that is not on the ray. Take these neighbours. Let `ε` be the edge at `w` that leads towards the complement of `h_j`. The elements `φ_{w,ε}` for these `w` have order 2, commute, and generate an infinite elementary abelian 2-group `B_j`. All elements of `B_j` fix every vertex outside `h_j`.

*Every conjugate.* Let `g ∈ G`. The half-trees `g⁻¹h_1` and `g⁻¹h_2` are disjoint, so `v` is outside `g⁻¹h_j` for some `j`. The elements of `g⁻¹B_jg` fix every vertex outside `g⁻¹h_j`. So `g⁻¹B_jg ⊆ A`. In particular, one flip from `B_1` and one from `B_2` form a set that meets every conjugate of `A`, and `G` is not C*-simple by Kennedy's theorem.

*The bound.* Let `k ≥ 0` be the largest number with `2^{k+2} − 3 ≤ m`. Choose subgroups `U_j, W_j` of `B_j` of order `2^k` with `U_j ∩ W_j = 1`, and put `F_j = U_j ∪ W_j`, `E_j = U_jW_j`. Then `E_jE_j⁻¹ = U_jW_j ⊆ F_jF_j⁻¹` and `|E_j| = 4^k`. The set `F_1 ∪ F_2` has at most `2(2^{k+1} − 2) + 1 = 2^{k+2} − 3 ≤ m` elements. By Lemma 1, `f_G(m) ≥ 4^k`. As `m < 2^{k+3} − 3`, we have `2^k > m/8`, and `f_G(m) ≥ m²/64`.

*Amenable normal subgroups.* This is a case of Theorem C of Le Boudec, [arXiv 1507.03452](https://arxiv.org/abs/1507.03452): `G` is his group `G(Alt(3), Sym(3))`, if the three edges at every vertex are labelled 1, 2, 3 in the cyclic order, such that every edge has the same label at both ends. Here is a direct argument. Let `Γ` be the subgroup of the elements that flip nothing. It acts simply transitively on the directed edges, and it is isomorphic to `PSL_2(Z)`. Let `N` be an amenable normal subgroup of `G`.

- The set of vertices fixed by `N` is invariant under `G`. So it is empty or contains all vertices, and in the second case `N = 1`. In the same way, if `N` preserves an edge, then it preserves all edges, and `N = 1`, since a vertex is determined by its edges.
- Otherwise `N` has no finite orbit on the vertices, since the centre of the finite subtree spanned by such an orbit is a vertex or an edge. An amenable group that acts on a tree without a fixed vertex and without a preserved edge preserves a set of one or two ends; this is well known, see for example Pays and Valette, *Sous-groupes libres dans les groupes d'automorphismes d'arbres* (1991). Let `Q` be the union of all sets of one or two ends that are preserved by `N`. If `Q` had three different elements, a subgroup of finite index in `N` would fix three ends, and so the vertex where the three lines between them meet. Then `N` would have a finite orbit of vertices. So `Q` has one or two elements. As `N` is normal, `Q` is invariant under `G`. So a subgroup `Γ'` of index at most 2 in `Γ` fixes an end `ξ`. The elements of `Γ'` that fix some vertex form a subgroup, the kernel of the homomorphism to `Z` that says how far an element moves the vertices near `ξ` towards `ξ`: each of them fixes a ray to `ξ` from some point on. In this kernel every element fixes the edges of a ray and flips nothing, so it is trivial. So `Γ'` is cyclic. But `Γ` contains a nonabelian free group, a contradiction. ∎

*Generators.* Let `g ∈ G` flip `w`, and let `φ = φ_{w,ε}`. As `φ` fixes `w`, `gφ` does not flip `w`, and it flips exactly the vertices `φ⁻¹(u)` for the other vertices `u` that `g` flips. By induction `G` is generated by `Γ` and all `φ_{w,ε}`. These are conjugate under `Γ`. So `G` is generated by `Γ ≅ PSL_2(Z)` and one flip of order 2.

## Step 4. Part 3, Thompson's groups

`𝐓` acts on the circle `ℝ/ℤ`, and `𝐅` is the stabilizer of the point 0 in `𝐓`. There are `a, b ∈ 𝐓` of infinite order that are trivial outside `(0, 1/2)` and outside `(1/2, 1)`, respectively. Let `g ∈ 𝐓`. The elements `g⁻¹ag` and `g⁻¹bg` are trivial outside the images of these intervals under `g⁻¹`. These images are disjoint, so 0 lies outside one of them. So `g⁻¹ag` or `g⁻¹bg` is in `𝐅`. If `𝐅` is amenable, part 1 with `A = 𝐅`, `M = 2`, `a_1 = a` and `a_2 = b` gives `f_𝐓(m) ≥ m²/16`.

Let `H` be a subgroup of `𝐓` that contains `a, b` of infinite order with disjoint supports. For `g ∈ H` the point `g(0)` is fixed by `a` or by `b`. So 0 is fixed by `g⁻¹ag` or by `g⁻¹bg`, and this element is in `A = H ∩ 𝐅`. If `𝐅` is amenable, so is `A`, and part 1 gives `f_H(m) ≥ m²/16`.

*The remark on one finite tile.* Let `a, b` have infinite order and disjoint supports. As before, for every `g` the point 0 is fixed by `g⁻¹ag` or by `g⁻¹bg`. By Lemma 1 with the sets `F_j, E_j` of Step 2, if `𝐅` is amenable, every tile that contains the elements `a^i, b^i`, `i ∈ R_n`, has at least `n²` elements. These are `2(2n − 1) − 1 = 4n − 3` elements, since no nontrivial power of `a` is a power of `b`. In `V` they lie in a tile with at most `3(4n − 3) − 2 = 12n − 11` elements (`groups-containing-v-have-linear-tile-cost`), and `12n − 11 < n²` for `n ≥ 12`.

## Step 5. Part 4, C*-simple groups

Let `G` be countable and torsion-free, and not C*-simple. By Kennedy's theorem (`cstar-simple-iff-amenable-subgroups-not-confined`) there are an amenable subgroup `A` and a finite set `P ⊂ G ∖ {1}` such that `P ∩ gAg⁻¹ ≠ ∅` for every `g ∈ G`. So for every `g` there is `p ∈ P` with `g⁻¹pg ∈ A`. All `p ∈ P` have infinite order. By part 1, `f_G(m) ≥ m²/(4|P|²)`. ∎
