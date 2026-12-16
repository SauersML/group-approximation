---
rg: 2
id: lef-monsters-covered-by-conjugates-of-one-subgroup-proof
kind: route
title: "Keep one malnormal elementary subgroup B that contains all torsion up to conjugation; enlarge it by a graph of groups with two edges, which also puts a given element into B, and absorb the new generators by Ol'shanskii's quotient theorem"
target: lef-monsters-covered-by-conjugates-of-one-subgroup
requires: [virtually-special-olshanskii-quotients, power-quotients-of-virtually-special-groups, virtually-special-groups-residually-finite-simple]
---

**Sources.** [O] is `virtually-special-olshanskii-quotients`, part (a) with `k = 1`. [P] is `power-quotients-of-virtually-special-groups`, with its proof. [S] is `virtually-special-groups-residually-finite-simple`. [C] is R. Coulon, *Infinite periodic groups of even exponents*, https://arxiv.org/abs/1810.08372 (version 5), Section 4. "Virtually special" is meant for hyperbolic groups, as in [O]; it is equivalent to the existence of a proper cocompact action on a CAT(0) cube complex. `E(h)` is the maximal virtually cyclic subgroup that contains the element `h` of infinite order; it is also the stabiliser of the set `{h^+,h^-}` of its limit points. For a non-elementary subgroup `H` of `G` let `E_G(H)` be the largest finite subgroup normalised by `H`.

## 1. The class 𝒦

Let `𝒦` be the class of pairs `(G,B)`, where `G` is a non-elementary virtually special hyperbolic group without elements of order 2, and `B ≤ G` is a finite or an infinite cyclic subgroup, such that

- (K1) `B` is malnormal in `G`;
- (K2) if `B` is finite, every finite subgroup of `G` is conjugate to a subgroup of `B`; if `B` is infinite, `G` is torsion-free.

`B = 1` is allowed; then `G` is torsion-free.

**Lemma 1.** Let `(G,B) ∈ 𝒦`. (a) `E_G(H) = 1` for every non-elementary `H ≤ G`. (b) Every infinite virtually cyclic subgroup of `G` is infinite cyclic. (c) If `x ∈ G` has infinite order, then `E(x) = ⟨h⟩` for some `h`, and `⟨h⟩` is malnormal.

*Proof.* Let `F ≠ 1` be a finite subgroup that is normalised by an infinite subgroup `H`. Then `B` is finite, and we may assume `F ≤ B`. For `a ∈ H` we have `F = aFa^{-1} ≤ B ∩ aBa^{-1}`, so `a ∈ B`. So `H ≤ B` is finite, a contradiction. This proves (a). An infinite virtually cyclic group without nontrivial finite normal subgroups is infinite cyclic or infinite dihedral, and `G` has no elements of order 2. This proves (b) and the first part of (c). If `gh^kg^{-1} = h^l ≠ 1`, then `g` preserves `{h^+,h^-}`, so `g ∈ E(h) = E(x) = ⟨h⟩`. ∎

**Lemma 2.** Let `D_1,...,D_r` be malnormal subgroups of a group `G` such that for `i ≠ j` no nontrivial element of `D_i` is conjugate to an element of `D_j`. Let `F ≤ G` be a finite subgroup in which every element is conjugate in `G` to an element of `D_1 ∪ ... ∪ D_r`. Then `F` is conjugate to a subgroup of some `D_i`.

*Proof.* Let `F ≠ 1`, and let `ℱ` be the set of the nontrivial groups `F ∩ gD_ig^{-1}`. By assumption two different conjugates of the groups `D_i` have trivial intersection. So the members of `ℱ` cover `F`, two different ones have trivial intersection, and `F` permutes them by conjugation. If `f ∈ F` normalises `F_1 = F ∩ gD_ig^{-1} ∈ ℱ`, then `1 ≠ F_1 ≤ gD_ig^{-1} ∩ fgD_ig^{-1}f^{-1}`, so `f ∈ gD_ig^{-1}` and `f ∈ F_1`. So `F_1` has `|F:F_1|` conjugates in `F`, and they contain together `|F| − |F:F_1|` nontrivial elements. Suppose `F ∉ ℱ`. Then this number is smaller than `|F| − 1`, so there is `F_2 ∈ ℱ` that is not conjugate to `F_1` in `F`. The conjugates of `F_1` and `F_2` contain at least `|F|/2 + |F|/2 = |F|` nontrivial elements, a contradiction. ∎

**Lemma 3.** Let `(G,B) ∈ 𝒦`, `H ≤ G` non-elementary, `M ⊂ G` finite. There is an epimorphism `φ: G -> Ḡ` that is injective on `M` and on `B`, with `φ(H) = Ḡ` and `(Ḡ,φ(B)) ∈ 𝒦`.

*Proof.* If `B` is infinite, let `z` be a generator of `B`. We apply [O] to `H` and to the finite set `M ∪ B`, respectively `M ∪ {1,z}`; this is possible by Lemma 1 (a). By part 4 there, `ker φ` is torsion-free and every element of finite order of `Ḡ` is conjugate to `φ(a)` for some `a ∈ G` of finite order. So `Ḡ` has no elements of order 2.

Let `B` be infinite. Then `G` is torsion-free, and so is `Ḡ`; and `φ(z) ≠ 1`, so `φ` is injective on `B`. By (K1) `C_G(z) = B`, so `C_Ḡ(φ(z)) = φ(B)` by part 3. The group `E(φ(z))` is infinite cyclic, so it centralises `φ(z)`, and `E(φ(z)) = φ(B)`. It is malnormal as in Lemma 1 (c).

Let `B` be finite, and let `b, b' ∈ B − 1`, `g ∈ Ḡ`, `gφ(b)g^{-1} = φ(b')`. By part 4 there is `c ∈ G` with `cbc^{-1} = b'`, and `c ∈ B` by (K1). So `φ(c)^{-1}g ∈ C_Ḡ(φ(b)) = φ(C_G(b)) ≤ φ(B)`, by part 3 and (K1). Hence `g ∈ φ(B)`, and `φ(B)` is malnormal. Every element of finite order of `Ḡ` is conjugate to an element of `φ(B)`, by part 4 and (K2) for `G`. So (K2) for `Ḡ` follows from Lemma 2 with `r = 1`. ∎

## 2. Killing a power

**Lemma 4.** Let `(G,B) ∈ 𝒦` with `B` finite, let `h ∈ G` have infinite order with `E(h) = ⟨h⟩`, and let `M ⊂ G` be finite. For all sufficiently large `n` the group `G_1 = G/⟨⟨h^n⟩⟩`, the image `B_1` of `B` and the image `D` of `⟨h⟩` have the following properties.

- (a) `G_1` is non-elementary, hyperbolic and virtually special; `G -> G_1` is injective on `M` and on `B`; and `|D| = n`.
- (b) Every element of finite order of `G_1` is conjugate to an element of `B_1` or of `D`.
- (c) No nontrivial element of `B_1` is conjugate to an element of `D`.
- (d) `B_1` and `D` are malnormal in `G_1`.

*Proof.* (a) is [P], for the finite set `M ∪ B`. For the rest we use the notation of Section 1 of the proof of [P], with `r = 1`, `h_1 = h`: `G` acts on `X_1`, a rescaled Cayley graph, `G_1` acts on `X̄`, and `𝒱̄` is the set of apices. The apices form one orbit. The stabiliser of the apex `v̄` over the cylinder of `⟨h⟩` is `D` ((1.1) there). The stabiliser of this cylinder in `G` is `⟨h⟩`, which has no nontrivial elliptic elements and is mapped isomorphically to the group `Z` of [C]. So `D` acts at `v̄` faithfully by rotations, in the terms of [C]: all nontrivial elements of `D` are strict rotations at `v̄`, and no element of `D` is a reflection. The elliptic subgroups of `G` for the action on `X_1` are the finite subgroups.

By [C], Proposition 4.33, an elliptic subgroup of `G_1` either is the isomorphic image of a finite subgroup of `G`, or contains a strict rotation; the two cases exclude each other, and in the second case it fixes exactly one apex.

(b) Let `ḡ ≠ 1` have finite order. If `⟨ḡ⟩` contains a strict rotation, `ḡ` fixes an apex, so it is conjugate into `D`. Otherwise `⟨ḡ⟩` is the image of a finite subgroup of `G`, which is conjugate into `B` by (K2).

(c) Let `1 ≠ b ∈ B` with image `b̄`. `⟨b̄⟩` is the isomorphic image of `⟨b⟩`, so it contains no strict rotation. But all nontrivial elements of conjugates of `D` are strict rotations.

(d) Let `1 ≠ d ∈ D ∩ gDg^{-1}`. Then `d` fixes `v̄` and `gv̄`. As `⟨d⟩` contains a strict rotation, it fixes only one apex. So `gv̄ = v̄` and `g ∈ D`.

Let `b, b' ∈ B − 1` with images `b̄, b̄'`, and `c̄ ∈ G_1` with `c̄b̄c̄^{-1} = b̄'`. We apply [C], Proposition 4.30, to `E = ⟨b⟩`, `S_1 = {b}`, `S_2 = {b'}` and `c̄`. Its hypothesis, that `b` and `b'` move some point of `X_1` by at most `ρ/100`, is satisfied, because an element of finite order of `G` moves some point of `X_1` by at most `10δ_0`, and `δ_0` is much smaller than `ρ`. We get `c ∈ G` with `cbc^{-1} = b'`. In the proof there, `c = c_0u^{-1}`, where `c_0` is any preimage of `c̄`, and `u` comes from Proposition 4.23: the image `ū` is trivial unless `b̄` fixes an apex. By (c) `b̄` fixes no apex. So `ū = 1`, and `c` is a preimage of `c̄`. As `B` is malnormal, `c ∈ B`, so `c̄ ∈ B_1`. ∎

## 3. Enlarging B

**Lemma 5.** Let `G_1` be a non-elementary virtually special hyperbolic group, and let `B_1, D ≤ G_1` be subgroups with (b), (c), (d) of Lemma 4. Let `B'` be a group with injective homomorphisms `B_1 -> B'` and `D -> B'`. Suppose that

- (1) `B_1`, `D` and `B'` are finite, and `|B'|` is odd; or
- (2) `B_1`, `D` and `B'` are infinite cyclic, and `G_1` is torsion-free.

Let `G'` be the fundamental group of the graph of groups with two vertices, with the groups `G_1` and `B'`, and two edges between them, with the groups `B_1` and `D`. Then `(G',B') ∈ 𝒦`. The same is true for the graph of groups without the second edge, if `B_1` is malnormal in `G_1` and every element of finite order of `G_1` is conjugate to an element of `B_1`; then the conditions on `D` are dropped.

*Proof.* Let `S` be the Bass–Serre tree. Its vertices are of type `G_1` or of type `B'`, and every edge joins vertices of different type.

(5.1) *Let `1 ≠ c ∈ B'`, and let `v` be the vertex with stabiliser `B'`. Then `v` is the only vertex of type `B'` that is fixed by `c`.* Let `w` be a vertex of type `G_1`; we may assume that its stabiliser is `G_1`. The edges at `w` correspond to the cosets `gB_1` and `gD` in `G_1`, with stabilisers `gB_1g^{-1}`, `gDg^{-1}`. By (c), (d) the stabilisers of two different edges at `w` have trivial intersection. So `c` fixes at most one edge at every vertex of type `G_1`. If `c` fixed a vertex `v' ≠ v` of type `B'`, it would fix the path from `v` to `v'`, and so two edges at a vertex of type `G_1`.

(K1): if `1 ≠ c ∈ B' ∩ gB'g^{-1}`, then `c` fixes `v` and `gv`, so `gv = v` and `g ∈ B'`.

(K2): a finite subgroup of `G'` fixes a vertex of `S`. In case (2) it is trivial. In case (1) it is conjugate to a subgroup of `B'` or of `G_1`, and in the second case by (b) and Lemma 2 to a subgroup of `B_1` or `D`, which is conjugate in `G'` to a subgroup of `B'`. So all elements of finite order have odd order. `G'` is non-elementary because it contains `G_1`.

*`G'` is hyperbolic and virtually special, case (1).* Let `G_1` act properly and cocompactly on the CAT(0) cube complex `Z_1`. The finite groups `B_1` and `D` have fixed points in `Z_1`, so after a cubical subdivision they fix vertices `p` and `q`. Replace in `S` every vertex `gw` by the copy `gZ_1`, and attach the edge that corresponds to a coset `gB_1` or `gD` at `gp` or `gq`. The result is a simply connected cube complex; its links are disjoint unions of links of `Z_1` and points, or are discrete. So it is CAT(0). `G'` acts on it with finite stabilisers and finitely many orbits of cells, so properly and cocompactly. It is a tree of copies of the hyperbolic space `Z_1` and of points, joined by edges, so it is hyperbolic.

*Case (2).* If a nontrivial element fixes an edge, it is conjugate to an element of `B'`, and by (5.1) the set of its fixed points has diameter at most 2. So the action on `S` is acylindrical. The edge groups are infinite cyclic, so they are quasiconvex in the vertex groups. By the combination theorem of Bestvina–Feighn (*A combination theorem for negatively curved groups*, J. Differential Geom. 35 (1992), with a correction in 43 (1996); for acylindrical graphs of groups with quasiconvex edge groups see I. Kapovich, *The combination theorem and quasiconvexity*, IJAC 11 (2001)) `G'` is hyperbolic. The same is true for the group `G'' = G_1 *_{B_1} B'` of the graph with one edge. By Wise's theorem on quasiconvex hierarchies (Agol–Groves–Manning, *An alternate proof of Wise's malnormal special quotient theorem*, https://arxiv.org/abs/1405.0726, Definition 10.1 and Theorem 10.2), the class of virtually special hyperbolic groups contains every hyperbolic group that is an amalgam or an HNN extension of groups of this class over a finitely generated quasi-isometrically embedded subgroup. Infinite cyclic subgroups of hyperbolic groups are quasi-isometrically embedded. So `G''` and `G' = G''*_D` are virtually special. ∎

**Proposition 6.** Let `(G,B) ∈ 𝒦`, `M ⊂ G` finite and `x ∈ G`.

(i) Let `B` be infinite and `m ≥ 1`. There are an epimorphism `φ: G -> G^+` and `B^+ ≤ G^+` with `(G^+,B^+) ∈ 𝒦` such that `φ` is injective on `M` and on `B`, `φ(B)` is the subgroup of index `m` in the infinite cyclic group `B^+`, and `φ(x)` is conjugate to an element of `B^+`.

(ii) Let `B` be finite. There is `n_0` such that the following holds for every `n ≥ n_0`. Let `B'` be a finite group of odd order that contains `B` and an element of order `n`. There are an epimorphism `φ: G -> G^+` and an injective homomorphism `θ: B' -> G^+` with `(G^+,θ(B')) ∈ 𝒦` such that `φ` is injective on `M`, `φ = θ` on `B`, and `φ(x)` is conjugate to an element of `θ(B')`.

*Proof.* If `x` has infinite order let `E(x) = ⟨h⟩`; otherwise let `h` be any element of infinite order with `E(h) = ⟨h⟩` (Lemma 1).

(i) Let `G_1 = G`, `B_1 = B`, `D = ⟨h⟩`, and `B' = ⟨z'⟩` infinite cyclic. Map a generator of `B` to `z'^m` and `h` to `z'`. If a nontrivial element of `B` is conjugate to an element of `⟨h⟩`, then a conjugate of `⟨h⟩` is equal to `B`, since both are maximal virtually cyclic subgroups (malnormal cyclic subgroups are maximal); in this case we omit the second edge. Otherwise (c) holds, (d) holds by Lemma 1 (c), and (b) is trivial, as `G` is torsion-free. By Lemma 5 `(G',B') ∈ 𝒦`, and in `G'` the element `x` is conjugate into `B'`. The subgroup `G ≤ G'` is non-elementary. By Lemma 3, for `H = G` and the finite set `M`, there is an epimorphism `ψ: G' -> G^+`, injective on `M` and on `B'`, with `ψ(G) = G^+` and `(G^+,ψ(B')) ∈ 𝒦`. Let `φ` be the restriction of `ψ` to `G`, and `B^+ = ψ(B')`.

(ii) Let `n_0` be the bound of Lemma 4 for `h` and `M`. Let `G -> G_1`, `B_1`, `D` be as in that lemma, for `n`. Let `B_1 ≅ B -> B'` be the inclusion, and map `D` isomorphically to a cyclic subgroup of order `n` of `B'`. By Lemma 5 `(G',B') ∈ 𝒦`; choose the maximal tree of the graph such that `B_1 ≤ B'` in `G'`. In `G'` the image of `x` is conjugate into `B'`: if `x` has infinite order, it is mapped into `D`; otherwise `x` is conjugate into `B`. Now apply Lemma 3 to `G'`, `H = G_1` and the image of `M`, as in (i). ∎

## 4. The construction

Let `G`, `Q`, `A` be as in the theorem. We may assume that `Q` contains 1 and a commutator `[x,y] ≠ 1`. Let `g_1, g_2,...` enumerate `G`, and `F_1, F_2,...` the finite subsets of `G`. We construct epimorphisms

    G = G_0 -> G_1 -> G_2 -> ...,

subgroups `A_0 ≤ A_1 ≤ ...` with union `A`, and isomorphisms `α_i: A_i -> B_i ≤ G_i`, such that `(G_i,B_i) ∈ 𝒦`, and the map `G_{i−1} -> G_i` is injective on `B_{i−1}` and restricts to `α_iα_{i−1}^{-1}` there.

*Start.* In case (i) `A` is the union of infinite cyclic groups `A_0 ≤ A_1 ≤ ...`; let `B_0 = ⟨z⟩` be a maximal cyclic subgroup of `G`. In case (ii) let `A_0 = B_0 = 1`. Then `(G,B_0) ∈ 𝒦`.

*Step `i ≥ 1`.* Let `M ⊂ G_{i−1}` be the image of `Q ∪ {g_1,...,g_i}`, and `x` the image of `g_i`. We apply Proposition 6 to `(G_{i−1},B_{i−1})`. In case (i) let `m = |A_i : A_{i−1}|`. In case (ii) let `n_0` be the bound of the proposition, choose `a ∈ A` of order `n ≥ n_0`, and let `A_i` be the subgroup generated by `A_{i−1}`, `a` and the first `i` elements of an enumeration of `A`. It is finite, since `A` is locally finite, and it has odd order. Use `B' = A_i`, where `B_{i−1}` is identified with `A_{i−1}` by `α_{i−1}`. This gives `G_{i−1} -> G_i^*` with a subgroup `B_i^* ≅ A_i`. Let `H` be the image of `⟨F_i⟩` in `G_i^*`. If `H` is non-elementary, let `G_i^* -> G_i` be as in Lemma 3 for `H` and the image of `M`, and `B_i` the image of `B_i^*`. Otherwise let
`G_i = G_i^*`, `B_i = B_i^*`.

Let `T` be the direct limit, `π_i: G_i -> T` the natural epimorphisms. `G -> T` is injective on `Q`, and `π_i` is injective on `B_i`. The `α_i` give an injective homomorphism `A -> T`; let `Â = ∪π_i(B_i)` be its image. If finitely many words in elements of `G` are trivial in `T`, they are trivial in all `G_i` with large `i`.

**`T` is the union of the conjugates of `Â`**, because the image of `g_i` in `G_i` is conjugate into `B_i`.

**`Â` is malnormal.** Let `1 ≠ a' = tat^{-1}` with `a, a' ∈ Â`, `t ∈ T`. For large `i` there are `b, b' ∈ B_i − 1` with images `a, a'`, and `g ∈ G_i` with image `t`, such that `gbg^{-1} = b'`. So `g ∈ B_i` and `t ∈ Â`.

**Finitely generated subgroups.** Let `P ≠ 1` be a finitely generated subgroup of `T`, `P ≠ T`. It is generated by the image of some `F_i`. The group `H` in step `i` is elementary, since otherwise it is mapped onto `G_i` and `P = T`. If `H` is finite, it is conjugate into `B_i^*` by (K2), so `P` is conjugate into `Â`. If `H` is infinite, it is infinite cyclic by Lemma 1 (b), so `P` is generated by one element, and it is conjugate into `Â` because this element is.

**`Â ≠ T`.** In case (i) `Â` is abelian, and `T` is not, because `[x,y] ∈ Q`. In case (ii) `Â` is infinite and locally finite, so it is not finitely generated, but `T` is.

**Proper subgroups.** Let `P ≠ 1` be a proper subgroup of `T`. It is the union of finitely generated subgroups `1 ≠ P_1 ≤ P_2 ≤ ...`, none of which is `T`. So `P_k ≤ t_kÂt_k^{-1}` for suitable `t_k`. All these conjugates contain `P_1 ≠ 1`, so they are equal by malnormality. Hence `P ≤ t_1Ât_1^{-1}`. This proves 3: a proper subgroup that contains `tÂt^{-1}` is contained in a conjugate of `Â`, which is then equal to `tÂt^{-1}`.

**`T` is infinite and simple.** It contains `A`, which is infinite. Let `N ≠ 1` be a proper normal subgroup. By 3 it is contained in a conjugate of `Â`, so in all conjugates, since it is normal. As `Â` is malnormal, `Â = T`, a contradiction.

**`T` is a limit of non-abelian finite simple groups.** Use the images of a finite generating set of `G` as generators everywhere. Let `R ∈ N`. The ball of radius `2R+1` in `G` is finite, so for large `i` two of its elements have the same image in `T` if and only if they have the same image in `G_i`. By Lemma 1 (a) `E_{G_i}(G_i) = 1`. So by [S] there is an epimorphism from `G_i` to a finite simple group that contains a copy of `Alt(5)`, and it is injective on the ball of radius `2R+1` of `G_i`. So this finite simple group and `T` have the same balls of radius `R`. ∎

## 5. The other statements

**The condition on elements of order 2.** Let `T` be infinite and simple, `Â < T` malnormal with 3, and `s ∈ Â` of order 2. Let `t ∈ T`. The elements `s` and `tst^{-1}` generate a finite or an infinite dihedral group, or a group of order at most 4; so they do not generate `T`. By 3 both are contained in a conjugate `C` of `Â`. As `s ∈ Â ∩ C`, `C = Â`. So `1 ≠ tst^{-1} ∈ Â ∩ tÂt^{-1}`, and `t ∈ Â`. Hence `T = Â`, a contradiction.

**Examples.** Every element of `T` is in a conjugate of `Â`. So if `A` is divisible, `T` is divisible. `Q` and `Z(p^∞)` are divisible. If `A` is torsion-free and `x^n = y^n = g ≠ 1`, the conjugates of `Â` that contain `x` and `y` both contain `g`, so they are equal, and `x = y`, since roots in `A` are unique. For `g = 1` the only solution is `x = 1`. If `A` is a `p`-group, so is `T`. The direct sum of all finite groups of odd order is locally finite, its elements have odd orders, and these are unbounded. `T` determines `A`, since all maximal subgroups are isomorphic to `A`. The subgroups of `Q` have `2^aleph_0` isomorphism types (Baer, Duke Math. J. 3 (1937)).

**Fixed points.** `t ∈ T` fixes `gÂ` if and only if `t ∈ gÂg^{-1}`. For `t ≠ 1` this holds for exactly one coset, by 2.

`T` is not residually finite, since it is infinite and simple. It is not finitely presented: otherwise `T = G_i` for some `i`, and `G_i` is residually finite.

**What such limits cannot have.** Let `T` be the direct limit of epimorphisms of hyperbolic groups `G_0 -> G_1 -> ...`.

(a) Suppose that `t ∈ T` has infinite order and `st^as^{-1} = t^b` with `1 ≤ a`, `1 ≤ |b|`, `a ≠ |b|`. For large `i` this relation holds in `G_i` for suitable preimages `g`, `r` of `t`, `s`, and `g` has infinite order. The stable translation length `τ(g)` in the Cayley graph of the hyperbolic group `G_i` is positive, invariant under conjugation, and `τ(g^k) = |k|τ(g)`. So `a = |b|`, a contradiction. So the elements `t, t^2, t^3,...` belong to different conjugacy classes. If `T` has finitely many conjugacy classes, all elements have finite order, and these orders are bounded.

The monsters of the theorem have infinitely many conjugacy classes: the orders of elements are unbounded in case (ii), and in case (i) there are elements of infinite order.

(b) Let `P ≤ T` be finitely presented. Choose preimages in `G_0` of finitely many generators. For large `i` the finitely many defining relations hold for their images in `G_i`. So there is a homomorphism `P -> G_i` whose composition with `G_i -> T` is the inclusion. It is injective. ∎
