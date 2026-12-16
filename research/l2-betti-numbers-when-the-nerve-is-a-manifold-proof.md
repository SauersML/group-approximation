---
rg: 2
id: l2-betti-numbers-when-the-nerve-is-a-manifold-proof
kind: route
title: "Remove the vertices from the reflected cube complex; by duality and by the vanishing of Tor over a division ring the cohomology with coefficients in D ⊗ D vanishes below degree 2m-1, so squares kill the cohomology below degree m; the rest is the exact sequence of the pair and a count"
target: l2-betti-numbers-when-the-nerve-is-a-manifold
requires: []
---

Notation as in the claim. `k` is the field with two elements, `L` has `n` vertices, and `Σ` without further words is over all simplices of `L` and the empty one.

## 0. The method

Everything in this section except (C) is taken from A. Gupta (*Tate squares, Singer vanishing and Gal's conjecture*, Zenodo 10.5281/zenodo.25208164, Sections 2 and 3). The note is new and not refereed, so we write out what we use. Two days earlier S. Choi (*Singer vanishing and Gal's conjecture*, arXiv:2612.19833, 12 December 2026, not refereed) gave the same two steps in another form: no Tor over the division ring for subgroups of right-angled Artin groups (Theorem 3.5), and squares that kill the cohomology below the middle (Proposition 4.4).

### 0.1 Squares

Let `C` be a bounded cochain complex of vector spaces over `k`, with differential `d` and an involution `T` that commutes with `d`. The spaces may have infinite dimension. Put `N = 1 + T` and `δ = d + N`. Since `2 = 0`, we have `δ² = d² + 2dN + N² = 0` on `⊕ C^i`. Let `Ĥ(C)` be the cohomology of `δ`, and `F_s Ĥ(C)` the set of classes of `δ`-cocycles with components in degrees `≤ s` only.

**(a)** *If `H^i(C) = 0` for all `i ≤ s`, then `F_s Ĥ(C) = 0`. The cocycle is even `δv` with `v` in degrees `≤ s - 1`.* Let `u` be a `δ`-cocycle in degrees `≤ s`, with highest component `u_r`. The component of `δu` in degree `r + 1` is `du_r`. So `du_r = 0`, and `u_r = dv` with `v` in degree `r - 1`. Then `u + δv` has degrees `≤ r - 1`. We go on downwards; `C` is bounded.

**(b)** *Let `f: C → C'` commute with `d` and `T` and induce an isomorphism on the usual cohomology. Then `f` induces an isomorphism `Ĥ(C) → Ĥ(C')`, and every class in `F_s Ĥ(C')` is the image of a class in `F_s Ĥ(C)`.* The cone of `f`, with `C'^i ⊕ C^{i+1}` in degree `i`, has no cohomology. By (a) its `Ĥ` is 0, and this gives the isomorphism. Let `a` be a `δ`-cocycle of `C'` in degrees `≤ s`. By (a) the cocycle `(a, 0)` of the cone is `δ(h, b)` with `(h, b)` in degrees `≤ s - 1`. So `a = δh + f(b)` and `δb = 0`, and `b` has degrees `≤ s` in `C`.

**(c)** *If every `C^i` is free over the group ring of the group `{1, T}`, then `Ĥ(C) = 0`.* Let `u_r` be the lowest component of a `δ`-cocycle `u`. Then `Nu_r = 0`, so `u_r = Nv`, since the module is free. Then `u + δv` has degrees `≥ r + 1`. We go on upwards.

**(d)** *Let `A` be a bounded cochain complex over `k`, and let `T` interchange the factors of `A ⊗ A`. If `z` is a cocycle of degree `p` and not a coboundary, then `z ⊗ z` is a `δ`-cocycle in degree `2p`, and its class in `Ĥ(A ⊗ A)` is not 0.* The first part is clear. There is a map of complexes from `A` to `H = H*(A)`, with differential 0 on `H`, that is the identity on cohomology. It gives a map `A ⊗ A → H ⊗ H` that commutes with `T`. On `H ⊗ H` we have `δ = N`. In a basis of `H` that contains `h = [z]`, the image of `N` is spanned by the elements `x ⊗ y + y ⊗ x` with `x ≠ y`. So `h ⊗ h` is not in it.

**(A)** *Let `P` be a finite simplicial complex and `𝓜` a local system of vector spaces over `k`, maybe of infinite dimension. If `H^q(P; 𝓜 ⊗_k 𝓜) = 0` for all `q ≤ 2p`, then `H^p(P; 𝓜) = 0`.*

*Proof.* Let `A = C*(P; 𝓜)`. Since `P` is finite, `A ⊗ A` is the complex of cellular cochains of `P × P`, for the cells `σ × τ`, with coefficients in the local system with fibre `𝓜_x ⊗ 𝓜_y` at `(x, y)`. Let `T` interchange the two copies of `P` and the two factors of the coefficients. Let `C` be the complex of simplicial cochains of the barycentric subdivision of `P × P`, with the same coefficients. We get a map `C → A ⊗ A` if we add the values on all simplices of full dimension in a cell `σ × τ`, moved to one point of the cell. This is a map of complexes modulo 2, it commutes with `T`, and it is an isomorphism on cohomology.

A simplex of the subdivision is a chain of cells `σ_0 × τ_0 < σ_1 × τ_1 < ...` with different dimensions. If `T` maps the simplex to itself, it fixes each of these cells. So `σ_i = τ_i`, and the simplex lies on the diagonal. Hence the diagonal is a subcomplex, a copy `P'` of the barycentric subdivision of `P`, and on it the coefficients are `𝓜 ⊗ 𝓜`. All other simplices come in pairs that `T` interchanges. So the kernel of the restriction `C → C' = C*(P'; 𝓜 ⊗ 𝓜)` is free as in (c), and by (c) and the exact sequence the restriction is an isomorphism `Ĥ(C) → Ĥ(C')`.

Now let `z` be a cocycle of degree `p` in `A` that is not a coboundary. By (d) the class of `z ⊗ z` in `F_{2p} Ĥ(A ⊗ A)` is not 0. By (b) it comes from a class in `F_{2p} Ĥ(C)`. Its restriction is a class in `F_{2p} Ĥ(C')`, and it is not 0. But `H^q(C') = 0` for `q ≤ 2p`, so `F_{2p} Ĥ(C') = 0` by (a). This is a contradiction. ∎

### 0.2 Division rings

**(B)** *Let `G` be a subgroup of a right-angled Artin group with finitely many generators. Then there is a division ring `D` that contains `kG`, with an anti-automorphism `*` with `g* = g⁻¹` for `g ∈ G`, such that `Tor_i^{kG}(D, D) = 0` for `i ≥ 1`.*

*The groups.* A right-angled Artin group `A` is residually torsion-free nilpotent (Duchamp and Krob; Droms). So it has an order that is invariant under multiplication from both sides. It also has a finite series of subgroups, each normal in the next one, such that all quotients are free, perhaps of infinite rank. To see this, take away one generator `t`. Then `A` is an HNN extension of the group `A_0` of the other generators, and the kernel of `A → A_0`, `t ↦ 1`, meets each conjugate of `A_0` only in 1. So it acts freely on the tree of the extension, and it is free. Both properties go over to `G`.

*The division ring.* Fix such an order on `G`. The formal series over `k` with well-ordered support in `G` form a division ring (Malcev, Neumann). For a subgroup `H` let `D_H` be the smallest division subring that contains `kH`, and let `D = D_G`. The elements of `D_H` have support in `H`. So elements of `G` in different cosets of `H` are linearly independent over `D_H`, on both sides.

*Facts that we quote.* Let `E` be a division ring, `F` a group, and `E*F` a crossed product, that is, a ring with a basis over `E` of units `u_f`, `f ∈ F`, that normalize `E` and multiply like `F` up to units of `E`. A division ring that contains `E*F` and is generated by it is called *Hughes-free* if for all finitely generated subgroups `1 ≠ H ⊂ F`, all normal `J ⊂ H` with `H/J` infinite cyclic, and `f ∈ H` that generates `H/J`, the powers of `u_f` are linearly independent over the division ring generated by `E*J`.

- (i) If every nontrivial finitely generated subgroup of `F` maps onto the integers, then two Hughes-free division rings for `E*F` are isomorphic over `E*F` (Hughes, Comm. Pure Appl. Math. 23 (1970)).
- (ii) If `F` is free, of any rank, then submodules of free modules over `S = E*F` are free, on both sides (Cohn, *Free Ideal Rings and Localization in General Rings*).
- (iii) If `F` is free, the universal localization of `S`, which makes all full square matrices invertible, is a division ring, and it is Hughes-free (Cohn; Henneke and López-Álvarez, arXiv:2006.08454, Theorem 4.2, which is about extensions of the integers by a free group; a nontrivial free group is of this kind).

*The anti-automorphism.* Every nontrivial subgroup of `G` maps onto the integers: take the first term of the series that contains it. By the independence of cosets, `D` is Hughes-free for `kG`. So is the opposite ring of `D`, with `g` placed at `g⁻¹`. By (i) they are isomorphic, and this is `*`.

*The case of a free quotient.* Let `F` be free, `S = E*F`, and `D` its Hughes-free division ring. We show

**(e)** `D ⊗_S D = D` by multiplication, and `Tor_i^S(D, D) = 0` for `i ≥ 1`.

The set of all `a ∈ D` with `a ⊗ 1 = 1 ⊗ a` in `D ⊗_S D` contains `S`, and it is closed under sums and products. It is closed under inverses, since `1 ⊗ a⁻¹ = a⁻¹(a ⊗ 1)a⁻¹ = a⁻¹(1 ⊗ a)a⁻¹ = a⁻¹ ⊗ 1`. So it is `D`, and the first claim follows. For `i ≥ 2` the Tor group is 0 by (ii). For `i = 1` let `U` and `U'` be left vector spaces over `D`, and `0 → U → X → U' → 0` an exact sequence of `S`-modules. A full matrix over `S` acts as a bijection on columns over `U` and over `U'`, so also over `X`. By (i) and (iii) the ring `D` is the universal localization, so `X` is a vector space over `D`, and the sequence splits. Hence `Ext^1_S(U', U) = 0`. With `U' = D` and `U = Hom_k(D, k)` this group is the dual space of `Tor_1^S(D, D)`. So `Tor_1^S(D, D) = 0`.

*Induction.* We show for all groups `G` with a series as above that `D_G ⊗_{kG} D_G = D_G` and `Tor_i^{kG}(D_G, D_G) = 0` for `i ≥ 1`. We write this as `D_G ⊗^L_{kG} D_G = D_G`. Let `N` be the last proper term of the series, `F = G/N`, and `E = D_N`. Conjugation with elements of `G` maps `kN` to itself, so it maps `E` to itself. By the independence of cosets the elements of `G` and `E` generate a crossed product `S = E*F` inside `D = D_G`, and `D` is Hughes-free for `S`. By (e), `D ⊗^L_S D = D`. Moreover `S = kG ⊗_{kN} E`, and `kG` is a free `kN`-module, so

`S ⊗^L_{kG} S = S ⊗^L_{kG} kG ⊗^L_{kN} E = S ⊗^L_{kN} E = S ⊗_E (E ⊗^L_{kN} E) = S`,

the last step by induction for `N`. Hence `D ⊗^L_{kG} D = D ⊗^L_S (S ⊗^L_{kG} S) ⊗^L_S D = D ⊗^L_S D = D`. ∎

**(B')** *Let `X` be a finite aspherical complex with fundamental group `G`, and `D` as in (B). We also write `D` for the local system of the right module `D`. Then `H_i(X; D ⊗_k D) = Tor_i^{kG}(D, D)`, where `G` acts on both factors of `D ⊗_k D`.* Let `C` be the chain complex over `k` of the universal cover. The complex `C ⊗_k D`, with `G` acting on both factors, is a free resolution of the left module `D`, because `kG ⊗_k D` is free on the elements `1 ⊗ b`, `b` in a basis of `D`. The map `(x ⊗ y) ⊗ c ↦ x ⊗ (c ⊗ y*)` identifies the chains of `X` with coefficients in `D ⊗_k D` with `D ⊗_{kG} (C ⊗_k D)`. ∎

### 0.3 Comparison

**(C)** (Avramidi, Okun and Schreve, arXiv:2301.06112, Theorem 3.6, Corollaries 4.1 and 4.2.) *Let `G` be residually torsion-free nilpotent, and `Z` a free `G`-complex with finite quotient. Let `F` be `k` or the field of rational numbers, and `D_F` the division ring of `FG` as above. Then the dimension over `D_F` of `H_i(Z/G; D_F)` is the infimum of `b_i(Z/H; F)/[G:H]` over the subgroups `H` of finite index. For the rational numbers it is the usual L2-Betti number.* The source states this for universal covers of finite complexes. It holds for all `Z`, because both sides depend only on the ranks of matrices over `ZG`, and for finitely presented `G` every such matrix is a boundary map in the universal cover of a finite complex: attach 4-cells to a finite 2-complex with group `G` and a bouquet of 3-spheres. A rational Betti number is at most the Betti number over `k`. So the L2-Betti number of `Z` is at most the dimension over `D = D_k`.

By `β_i(W_L; k)` we mean `2^{-n} dim_D H_i(P_L; D)` for the complex `P_L` below.

## 1. The cube complex and the manifold inside

Let `P = P_L` be the subcomplex of the cube `[0,1]^n` that consists of all faces whose set of moving coordinates is a simplex of `L` (or empty). It has `2^n` vertices, and `2^{n-i}` cubes of dimension `i` for each simplex with `i` vertices. So

**(1)** `χ(P) = 2^n κ(L)`.

The following facts are well known (Davis). The link of each vertex of `P` is `L`. Since `L` is flag, `P` is nonpositively curved, so it is aspherical. Its fundamental group `G` is the commutator subgroup of `W_L`, with index `2^n`, and it embeds in the right-angled Artin group of the graph of `L`. So `β_i(W_L; F)` is the L2-Betti number of `G` divided by `2^n`. The link of a cube that belongs to the simplex `σ ≠ ∅` is the link of `σ` in `L`, a `k`-homology sphere of dimension `2m - 1 - |σ|`. So `P` without its vertices is a `k`-homology manifold of dimension `2m`.

Let `Y` be `P` without small open cones around the vertices. It is a compact `k`-homology manifold of dimension `2m`, and its boundary consists of `2^n` copies of `L`. Every local system on `P` is trivial on these copies, because they lie in cones. A closed `k`-homology manifold of odd dimension has Euler characteristic 0. So

**(2)** `χ(Y) = χ(P) - 2^n = 2^n(κ(L) - 1)`.

For every local system `𝓜` of `k`-vector spaces on `P` there is duality `H^q(Y; 𝓜) = H_{2m-q}(Y, ∂Y; 𝓜)`, and by excision `H_j(Y, ∂Y; 𝓜) = H_j(P, P^0; 𝓜)`, where `P^0` is the set of vertices. For `j ≥ 2` this is `H_j(P; 𝓜)`.

## 2. The vanishing

Let `D` be the division ring of (B) for `G`.

**(3)** *`H_i(Y; D) = 0` for `i ≤ m - 1`, and `H_i(Y, ∂Y; D) = 0` for `i ≥ m + 1`.*

*Proof.* For `q ≤ 2m - 2` we have `H^q(Y; D ⊗ D) = H_{2m-q}(P; D ⊗ D) = Tor_{2m-q}^{kG}(D, D) = 0` by Section 1, (B') and (B). Let `p ≤ m - 1`. Then `2p ≤ 2m - 2`, and (A) gives `H^p(Y; D) = 0`. By duality `H_{2m-p}(Y, ∂Y; D) = 0`. And `H_p(Y; D) = 0`, because with the anti-automorphism the cochain complex of `Y` with coefficients in `D` is the `D`-dual of the chain complex. ∎

**(3')** *The same holds for the usual L2-Betti numbers of `Y` and `(Y, ∂Y)`, taken over `P`, that is, for the cover of `Y` that is induced by the universal cover of `P`.*

*Proof.* Let `Ŷ` be this cover of `Y`. It is a free `G`-complex with finite quotient. By (C) and (3) its L2-Betti number in degree `i ≤ m - 1` is at most `dim_D H_i(Y; D) = 0`. Let `i ≥ m + 1`. Then `i ≥ 2`, the L2-Betti number of `(Y, ∂Y)` is that of `P`, and by (C) it is at most `dim_D H_i(P; D) = 0`. We use no duality over the rational numbers, so `L` need not be orientable. ∎

From now on `h_i(·)` is the dimension over `D`, or the L2-Betti number over `P`; the argument is the same. All of them are finite. The boundary has `h_i(∂Y) = 2^n b_i(L; F)`.

## 3. Theorems 1 and 2

By (3), in the exact sequence

`... → H_{i+1}(Y, ∂Y) → H_i(∂Y) → H_i(Y) → H_i(Y, ∂Y) → H_{i-1}(∂Y) → H_{i-1}(Y) → ...`

the following holds.

- For `i ≥ m + 1`: `h_i(Y) = h_i(∂Y) = 2^n b_i(L; F)`.
- For `i = m`: the map `H_m(∂Y) → H_m(Y)` is injective, so `h_m(Y) ≥ 2^n b_m(L; F)`.
- For `i ≤ m - 1`: `h_i(Y, ∂Y) = h_{i-1}(∂Y) = 2^n b_{i-1}(L; F)`.
- For `i = m`: the map `H_m(Y, ∂Y) → H_{m-1}(∂Y)` is onto, so `h_m(Y, ∂Y) ≥ 2^n b_{m-1}(L; F)`.

*Theorem 2.* By (2) and the first two points

`(-1)^m 2^n (κ(L) - 1) = (-1)^m χ(Y) = h_m(Y) + Σ_{i>m} (-1)^{i-m} h_i(Y) ≥ 2^n Σ_{i≥m} (-1)^{i-m} b_i(L; F)`.

Now let `L` be connected with residually finite fundamental group `π`. Let `L'` be a finite cover of degree `d`. It is again a flag triangulation of a closed homology manifold: vertices of `L'` that are joined two by two lie in one closed star, and stars are lifted isomorphically. Each nonempty simplex has `d` lifts, so `κ(L') - 1 = d(κ(L) - 1)`. We apply the inequality with rational coefficients to `L'`, divide by `d`, and go through a chain of normal subgroups of finite index with trivial intersection. By Lück's theorem `b_i(L')/d` tends to `b_i^{(2)}(L; π)`.

*Theorem 1.* For `i ≥ 2` we have `H_i(P) = H_i(Y, ∂Y)`. So the third and fourth point and (3) give the claim for `i ≥ 2`. In low degrees we use the exact sequence of `(P, P^0)`,

`0 → H_1(P) → H_1(P, P^0) → H_0(P^0) → H_0(P) → 0`.

`G` is infinite, because `L` is not a simplex. So `h_0(P) = 0`, as claimed (`b̃_{-1}(L) = 0`), and `h_1(P) = h_1(Y, ∂Y) - 2^n`. If `1 < m`, this is `2^n(b_0(L) - 1) = 2^n b̃_0(L)`. If `m = 1`, it is at least this number. The alternating sum of the `h_i(P)` is `χ(P) = 2^n κ(L)`. ∎

## 4. Theorem 3

Let `L` be the flag triangulation of `∂N`, with `n` vertices. The manifold `M` consists of `2^n` copies of `N`; the copies are glued along the blocks of the dual cell decomposition of `∂N`, and a point in the interior of the block of the simplex `σ` lies in `2^{|σ|}` copies. The open block of `σ` is an open cell of dimension `2m - |σ|`. With Euler characteristics with compact support, which are additive, and since `χ_c` of the interior of `N` is `χ(N, ∂N) = χ(N)`, we get

**(4)** `χ(M) = 2^n(χ(N) + Σ_{σ≠∅} (-1)^{2m-|σ|} 2^{-|σ|}) = 2^n(χ(N) + κ(L) - 1)`.

`M` is aspherical by Davis' theorem. It is a manifold for every triangulation of `∂N`, also if the blocks are not cells: let `B` be the open block of `σ`. Near a point of `B` the boundary `∂N` looks like `B × R^{|σ|-1}`, and `M` looks like `B × R^{|σ|}`, which is this times a line. In general the open block of `σ` is an open cone over the barycentric subdivision of the link of `σ`. The link has the `k`-homology of a sphere of dimension `2m - 1 - |σ|`, so `χ_c` of the block is `1 - χ(link) = (-1)^{2m-|σ|}`, as for a cell, and (4) holds in general.

**(5)** *Let `b_i = b_i(N; k)`, and let `ρ` be the rank of `H_m(N; k) → H_m(N, ∂N; k)`. Then*

`(-1)^m χ(M)/2^n ≥ 2b_m - ρ - 2b_{m+1} + 2b_{m+2} - ...`

*Proof.* By (4) and Theorem 2 the left side is at least `(-1)^m χ(N) + Σ_{i≥m} (-1)^{i-m} b_i(∂N; k)`. By duality on `∂N` the sum is `(-1)^{m-1} τ` with `τ = Σ_{i<m} (-1)^i b_i(∂N; k)`. So the left side is at least `(-1)^m(χ(N) - τ)`. The part of the exact sequence of `(N, ∂N)` that begins with the image of `H_m(N) → H_m(N, ∂N)` and goes down to degree 0 gives

`τ = Σ_{i<m} (-1)^i b_i - Σ_{i≤m} (-1)^i b_i(N, ∂N; k) + (-1)^m ρ`.

By duality `b_i(N, ∂N) = b_{2m-i}`, so the middle sum is `Σ_{i≥m} (-1)^i b_i`. Hence `χ(N) - τ = 2Σ_{i≥m} (-1)^i b_i - (-1)^m ρ`. ∎

If `b_i = 0` for `i > m`, the right side is `2b_m - ρ ≥ b_m ≥ 0`. This proves the theorem.

*The example.* A finite complex of dimension at most `m`, `m ≥ 3`, is homotopy equivalent to a compact manifold of dimension `2m` with boundary (attach handles; the attaching maps can be moved into the boundary, and the attaching spheres have dimension at most `m - 1` in a boundary of dimension `2m - 1`, so general position makes them disjoint and embedded; choose the framings such that the manifold stays parallelizable, then all normal bundles are trivial). ∎
