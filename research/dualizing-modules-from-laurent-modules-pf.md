---
rg: 2
id: dualizing-modules-from-laurent-modules-pf
kind: route
title: Put a divisible group into the compactly supported cohomology of an infinite cyclic cover, double the vertices, and carry it into a group with Davis' reflection groups
target: dualizing-modules-from-laurent-modules
requires: []
---

`Λ = Z[t, 1/t]`. `H_c^*` is cohomology with compact supports, with integer coefficients. All complexes are locally finite. For a set `T` of vertices of a complex `Y`, `Y - T` is the full subcomplex on the other vertices.

Let `A ≠ 0` be a torsion-free abelian group of finite rank with an automorphism `t` that makes it a finitely generated `Λ`-module. The example to keep in mind is `A = Z[1/2]`, with `t` = multiplication by 2.

## 1. The complex L_0

**Lemma 1.** There is an exact sequence `0 → Λ^r → Λ^r → A → 0` of `Λ`-modules with `r ≥ 1`.

*Proof.* Let `P` be the kernel of a surjection `Λ^s → A`. Let `m` be a maximal ideal of `Λ`. It contains a prime number `p`, and `p` is not a zero divisor on `A`. So `A_m = 0`, or `A_m` has depth at least 1; since `Λ_m` is regular of dimension 2, `A_m`
has projective dimension at most 1 (Auslander and Buchsbaum). So `P` is locally free, that is projective, and therefore free (Quillen and Suslin; for Laurent polynomials Swan). `A` has finite rank, so a nonzero polynomial in `t` kills it. So `A` is a torsion module, and `P` has rank `s`. ∎

Let `M` be the matrix of the first map. Let `F` be the free group on `g, y_1, ..., y_r`, let `φ: F → <t>` send `g` to `t` and all `y_j` to 1, and let `N` be the kernel. For a word `w` in `N` the Fox derivative `∂w/∂g` goes to 0 in `Λ`. The derivatives `∂w/∂y_j` can be prescribed in `Λ`, by a
product of conjugates `g^k y_j^(±1) g^(-k)`. They do not change if one multiplies `w` with a commutator `[u, v]`, `u, v` in `N`. Choose words `w_1, ..., w_r` in `N` whose derivatives are the entries of `M`, or of its transpose with `t` and `1/t` exchanged, so that (1) below holds.
Multiply `w_1` with a commutator such that the cyclically reduced form of the result contains every reduced word of length 2.

For example, let `K` be larger than the length of `w_1`. Take reduced words `z = g^K ...` and `z' = y_1^K ...` that both end in `g`, such that `z` contains all reduced words of length 2. Let `u = z y_1 z^(-1)` and `v = z' y_1 z'^(-1)`. Then `[u, v] = u v u^(-1) v^(-1)` is reduced as written. In the product `w_1 [u, v]` at most as many letters cancel at each end as `w_1` has, also cyclically. So the middle piece `z^(-1) z'` survives. `z^(-1)` contains all reduced words of length 2, because `z` does.

Now replace every `w_j` by its cyclically reduced form. If `w` is replaced by `h w h^(-1)`, its derivatives are multiplied by the unit `φ(h)`, so the cokernel does not change. No `w_j` is trivial, because `M` is injective.

Let `L_0` be the 2-complex with one vertex, the loops `g, y_1, ..., y_r` and 2-cells along `w_1, ..., w_r`, subdivided to a flag simplicial complex. `φ` gives a map `L_0 → S^1`. Let `Y_0` be the infinite cyclic cover and `q: Y_0 → R` the lift. `q` is proper. No vertex of `Y_0` is
adjacent to one of its translates, since `L_0` has no loops.

*Links.* The link of every vertex of `L_0` is a connected graph with an edge. In the interior of a 2-cell it is a circle. At an interior point of a loop it is the suspension of `k ≥ 1` points. At the old vertex it is a subdivision of the Whitehead graph; it contains an edge between
any two different ones of the `2(r+1)` directions, by the choice of `w_1`. The link of every edge is not empty.

For `A = Z[1/2]` one can also take a circle and an annulus whose two ends are glued to the circle with degrees 1 and 2.

**Lemma 2.** `H_c^0(Y_0) = 0`, `q` induces an isomorphism `Z = H_c^1(R) → H_c^1(Y_0)`, and `H_c^2(Y_0) ≅ A`.

*Proof.* The cellular cochains with compact support are, up to units,

`Λ → Λ ⊕ Λ^r → Λ^r`, with the maps `(t - 1, 0)` and `(0, M)`. (1)

`M` is injective with cokernel `A`. The kernel of the second map is `Λ`, and modulo `t - 1` this is `Z`, which comes from the circle. ∎

## 2. Doubling the vertices

Let `L` have the vertices `(v, 1)`, `(v, 2)` for all vertices `v` of `L_0`. A set of vertices is a simplex if its first coordinates are different and form a simplex of `L_0`. `L` is flag. *Twins* `(v, 1)`, `(v, 2)` are not adjacent and have the same link. Let `Y` be the infinite
cyclic cover of `L`, pulled back from `L_0`; it is the doubling of `Y_0`. Let `K` be the mapping cylinder of `L → L_0 → S^1` and `X` its universal cover, the mapping cylinder of `Y → R`. `K` is compact of dimension 3. `X` is contractible and properly homotopy equivalent to `R`,
so `H_c^*(X)` is `Z` in degree 1.

**Lemma 3.** Let `T` be empty or the vertex set of a simplex of `Y`. Then `H_c^k(X, Y - T) = 0` for `k ≠ 3`, and `H_c^3(X, Y - T) ≅ A ⊕ F_T` with a free abelian group `F_T`. For `T = ∅` it has infinite rank.

*Proof.* Choose for every vertex `v` of `Y_0` a copy `s(v)` in `Y` that is not in `T`. This is possible because `T` contains no twins. The copies span a complex `Y_s ≅ Y_0` in `Y - T`.

(a) *The pair `(X, Y_s)`.* By Lemma 2 and the sequence of the pair, `H_c^k(X, Y_s)` is 0 for `k ≠ 3` and `A` for `k = 3`.

(b) *`T = ∅`.* Add the other copies to `Y_s`, for one orbit of vertices of `Y_0` under `<t>` after the other: `B_0 = Y_s, ..., B_m = Y`. The new vertices of one step are not adjacent to each other. So `B_(j+1)` minus `B_j` is a disjoint union of open cones on the links of the new
vertices in `B_(j+1)`. Such a link is a link of `Y_0` in which some vertices are doubled. A doubled vertex keeps its neighbours, so the link is still a connected graph with an edge. So `H_c^k(B_(j+1), B_j)` is the direct sum of the reduced groups `H^(k-1)` of the links. It is 0 for
`k ≠ 2` and free for `k = 2`. The sequence of the triple `(X, B_(j+1), B_j)` gives by induction `H_c^k(X, B_(j+1)) = 0` for `k ≠ 3` and

`0 → H_c^2(B_(j+1), B_j) → H_c^3(X, B_(j+1)) → H_c^3(X, B_j) → 0`.

So the restriction `H_c^3(X, Y) → H_c^3(X, Y_s) = A` is onto with a free kernel `F_s`. The kernel has infinite rank: in the first step there are infinitely many links, and the vertices can be ordered so that these are graphs with a cycle. (Some link has a cycle; otherwise all links
are trees. But interior points of 2-cells have circles as links.)

(c) *Splitting.* Let `B` be a full subcomplex of `Y` that contains `t_1` and its twin `t_1'`. The map `B → B - t_1` that sends `t_1` to `t_1'` and fixes the other vertices is simplicial and proper, and it is compatible with the maps to `R`. So it extends to the mapping cylinders
over `R`. For full subcomplexes `B` of `Y` the group `H_c^*(X, B)` is that of the pair (cylinder of `B` over `R`, `B`), because both cylinders are properly homotopy equivalent to `R`. So `H_c^*(X, B) → H_c^*(X, B - t_1)` is onto and split. Remove the vertices of `T` one
after the other; the twin is always there. So `H_c^*(X, Y - T)` is a direct summand of `H_c^*(X, Y)`. In particular it is 0 in degrees other than 3. In the same way the retraction onto `Y_s` shows that `H_c^3(X, Y - T) → A` is onto and split. All these maps are compatible with
the restriction to `Y_s`. So the kernel `F_T` of `H_c^3(X, Y - T) → A` is a direct summand of `F_s`, and it is free. ∎

*The doubling is needed* (this remark is due to the reader op-knots). For `A = Z[1/2]` take `Y_0` itself and remove one vertex in the interior of the annulus. Then `H_c^3(X, Y_0 - T)` is `Z[1/2]/Z`, which is a torsion group.

## 3. The group

Let `W` be the right-angled Coxeter group whose generators are the vertices of `Y`; two of them commute if they are adjacent. `<t>` acts on `Y` and so on `W`. Let `G = W ⋊ <t>`.

*Mirrors.* For a vertex `v` of `Y` let `X_v ⊂ Y ⊂ X` be the closed star of `v` in the barycentric subdivision of `Y`. Mirrors `X_v`, `v ∈ T`, have a common point only if `T` is a simplex, and then their intersection is a cone. For `x` in `X` let `S(x)` be the set of all `v` with `x` in `X_v`. It
is empty or a simplex. Let

`U = (W × X)/~`, `(w, x) ~ (w', x)` if `w^(-1) w'` lies in the subgroup `W_(S(x))` generated by `S(x)`.

This is the construction of M. W. Davis. `W_(S(x))` is finite, so `U` is locally finite. `G` acts on `U` with quotient `K`. As `<t>` acts freely on `X`, the stabilizers are the conjugates of the groups `W_(S(x))`.

Send the generator `v` of `W` to the basis vector of its image in `L`, in the finite group `(Z/2)^(V(L))`. The kernel `W'` is normalized by `<t>`. Let `Γ = W' ⋊ <t>`. It has finite index in `G`. The vertices of a simplex of `Y` have different images in `L`, so `Γ` meets the stabilizers only in 1. So `Γ` acts freely on
`U`, with compact quotient.

*The order on `W`.* For `w` in `W` let `In(w)` be the set of generators `v` with `wv` shorter than `w`. It is empty for `w = 1` and otherwise a simplex, and `w` is the longest element of `w W_(In(w))`. Order `W` as `w_1 = 1, w_2, w_3, ...` such that `wv` comes before `w` whenever `v` is in `In(w)`. This is possible because every element has
only finitely many predecessors.

*`U` is contractible.* Let `w = w_n`, `n ≥ 2`, and let `x` be in `X` such that `wx` also lies in an earlier chamber `w_j X`. Then `w^(-1) w_j` is in `W_(S(x))`. If no element of `S(x)` were in `In(w)`, then `w` would be the shortest element of `w W_(S(x))`, and all others would come later. So the chamber `wX` meets the union of
the earlier ones exactly in the union of its mirrors `X_v`, `v ∈ In(w)`. All intersections of these mirrors are contractible, and they have a common point; so the union is contractible. `X` is contractible. So the union of the first `n` chambers is contractible for all `n`, and so is `U`.

So `U/Γ` is a finite classifying space of dimension 3, `Γ` is of type F, and `H^k(Γ; ZΓ) = H_c^k(U)` (Brown, *Cohomology of groups*, VIII.7).

## 4. The cohomology of U

**Lemma 4.** `H_c^k(U) ≅ ⊕_(w ∈ W) H_c^k(X, Y - In(w))` for all `k`.

This is Theorem 6.5 of M. W. Davis, *The cohomology of a Coxeter group with group ring coefficients*, Duke Math. J. 91 (1998). It also covers groups like `W` with infinitely many generators. We give a proof so that the page is complete in itself.

*Proof.* Let `Q_n` be the union of the chambers `w_i X` with `i > n`. So `Q_0 = U`. Let `w = w_n` and `T = In(w)`.

*The chamber `wX` meets `Q_n` exactly in its mirrors `X_v` with `v` not in `T`.* If `v` is not in `T`, then `wv` comes later than `w`, and it contains the mirror `wX_v`. Conversely let `wx` lie in `w_j X`, `j > n`. Then `w^(-1) w_j` is in `W_(S(x))`. If `S(x)` were contained in `T`, then `w` would be the longest element of
`w W_(S(x))`, and `w_j` would come earlier.

So `H_c^k(Q_(n-1), Q_n)` is `H_c^k` of `X` relative to the union of the `X_v`, `v` not in `T`. This union consists of the chains of simplices of `Y` whose members are not contained in `T`. The map `σ ↦ σ - T` retracts it properly onto `Y - T`. So

`H_c^k(Q_(n-1), Q_n) ≅ H_c^k(X, Y - In(w_n))`.

*The restriction `C_c^*(U, Q_n) → C_c^*(Q_(n-1), Q_n)` has a section that commutes with the coboundary.* A cochain `f` on `wX` that vanishes on the mirrors outside of `T` is extended by `f(wux) = f(wx)` for `u` in the finite group `W_T`, and by 0 on all other chambers. This is well defined: two chambers `wuX`, `wu'X` meet in mirrors in
`T`, where the values agree. If a cell `wux` lies in a chamber that is not in `wW_T X`, then `S(x)` is not contained in `T`, and `f` is 0 there. All chambers `wuX` with `u ≠ 1` come earlier than `w`, so the extended cochain vanishes on `Q_n`.

So the sequences of the triples `(U, Q_(n-1), Q_n)` split: `H_c^k(U, Q_n) ≅ H_c^k(U, Q_(n-1)) ⊕ H_c^k(Q_(n-1), Q_n)`. A cochain with compact support vanishes on `Q_n` for large `n`, since a compact set meets only finitely many chambers. So `H_c^k(U)` is the union of the `H_c^k(U, Q_n)`. ∎

**End of the proof.** By Lemmas 3 and 4, `H^k(Γ; ZΓ) = 0` for `k ≠ 3`, and `D = H^3(Γ; ZΓ)` is the direct sum of the groups `A ⊕ F_(In(w))`, `w ∈ W`. `W` is infinite and countable, and `F_∅` has infinite rank. So `D` is a direct sum of countably many copies of `A` and countably many copies of `Z`. It is torsion-free. So `Γ` is a duality
group of dimension 3 (Brown, VIII.10.1). For `m ≥ 1` the group `Γ × Z^m` is a duality group of dimension `3 + m`, and its dualizing module is `D` as an abelian group.

If `A` is not free, then `D` is not free, because subgroups of free abelian groups are free. ∎
