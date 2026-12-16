---
rg: 2
id: duality-group-with-non-free-dualizing-module-pf
kind: route
title: Unroll a circle that is glued to itself by an annulus of degrees 1 and 2, double the vertices, and apply Davis' reflection groups
target: duality-group-with-non-free-dualizing-module
requires: []
---

`H_c^*` is cohomology with compact supports, with integer coefficients. For a set `T` of vertices of a complex `Y`, `Y - T` is the full subcomplex on the other vertices.

## 1. The complex L_0

Take a circle `C` and an annulus `S^1 × [0,1]`. Glue `S^1 × 0` to `C` with degree 1 and `S^1 × 1` to `C` with degree 2. Call the result `L_0`. The height gives a map `p: L_0 → S^1`. Its infinite cyclic cover `Y_0` is a line of circles `C_n` and annuli `A_n`. The lower end of `A_n` lies on `C_n` (degree 1), its upper end on `C_(n+1)` (degree 2). The map `q: Y_0 → R` is proper.

Triangulate `L_0` as a flag simplicial complex. Every vertex link is a circle or a theta graph (three arcs with common ends). So it is a connected graph with an edge.

**Lemma 1.** `H_c^0(Y_0) = 0`, `q` induces an isomorphism `Z = H_c^1(R) → H_c^1(Y_0)`, and `H_c^2(Y_0) = Z[1/2]`.

*Proof.* `Y_0` minus the circles is a union of open annuli, with `H_c^1 = Z a_n` and `H_c^2 = Z b_n`. The exact sequence is

`0 → H_c^0(Y_0) → ⊕ Z e_n → ⊕ Z a_n → H_c^1(Y_0) → ⊕ Z c_n → ⊕ Z b_n → H_c^2(Y_0) → 0`

with `e_n ↦ a_(n-1) - a_n` and, up to sign, `c_n ↦ 2 b_(n-1) - b_n`. Both maps are injective. The first cokernel is `Z`, and it comes from `R`. In the second cokernel `b_n = 2 b_(n-1)`, so it is `Z[1/2]`. ∎

## 2. Doubling the vertices

Let `L` have the vertices `(v, 1)`, `(v, 2)` for all vertices `v` of `L_0`. A set of vertices is a simplex if its first coordinates are different and form a simplex of `L_0`. `L` is flag. *Twins* `(v, 1)`, `(v, 2)` are not adjacent and have the same link. Let `Y` be the infinite cyclic cover of `L`, pulled back from `L_0`. So `Y` is the doubling of `Y_0`.

Let `K` be the mapping cylinder of `L → L_0 → S^1`, and let `X` be its universal cover, the mapping cylinder of `Y → R`. `K` is compact of dimension 3. `X` is contractible and properly homotopy equivalent to `R`, so `H_c^*(X)` is `Z` in degree 1.

**Lemma 2.** Let `T` be empty or the vertex set of a simplex of `Y`. Then `H_c^k(X, Y - T) = 0` for `k ≤ 2`, and `H_c^3(X, Y - T)` is torsion-free. Also `H_c^3(X, Y)` contains `Z[1/2]` as a direct summand.

*Proof.* (a) Identify `Y_0` with the full subcomplex on the vertices `(v, 1)`. By Lemma 1 and the sequence of the pair, `H_c^k(X, Y_0) = 0` for `k ≤ 2` and `H_c^3(X, Y_0) = Z[1/2]`.

(b) *`T = ∅`.* Add the vertices `(v, 2)`, one orbit of `Z` after the other: `B_0 = Y_0, ..., B_m = Y`. A vertex and its translates are not adjacent, because `L_0` has no loops. So `B_(j+1)` minus `B_j` is a disjoint union of open cones on the links of the new vertices in `B_(j+1)`. Such a link is a link of `Y_0` in which some vertices are doubled. A doubled vertex keeps its neighbours, so the link is still a connected graph with an edge. So `H_c^k(B_(j+1), B_j)`, the direct sum of the reduced groups `H^(k-1)` of these links, is 0 for `k ≠ 2` and free abelian for `k = 2`. The sequence of the triple `(X, B_(j+1), B_j)` gives 0 for `k ≤ 2`, and

`0 → H_c^2(B_(j+1), B_j) → H_c^3(X, B_(j+1)) → H_c^3(X, B_j) → 0`.

So `H_c^3` stays torsion-free.

(c) *Removing the vertices of `T`.* For a full subcomplex `E` of `Y` let `Cyl(E)` be the mapping cylinder of `E → R`. Then `H_c^*(X, E) = H_c^*(Cyl(E), E)` by the five lemma, because `X` and `Cyl(E)` both retract properly onto `R`. Let `E` contain `t` and its twin `t'`. The map `E → E - t` that sends `t` to `t'` and fixes the other vertices is a proper simplicial retraction over `R`. It extends to the mapping cylinders. So `H_c^*(X, E - t)` is a direct summand of `H_c^*(X, E)`. Remove the vertices of `T` one after the other. The twin is always there, since `T` contains no twins. So `H_c^*(X, Y - T)` is a direct summand of `H_c^*(X, Y)`.

(d) The retraction `Y → Y_0`, `(v, i) ↦ (v, 1)`, gives the summand `Z[1/2] = H_c^3(X, Y_0)` of `H_c^3(X, Y)` in the same way. ∎

*The doubling is needed* (remark of the reader op-knots). Take `Y_0` in the place of `Y`, and let `T` be one vertex in the interior of the annulus `A_n`. Its link is a circle. `H_c^3(X, Y_0 - T)` is `Z[1/2]/Z b_n`, a torsion group.

## 3. The group

Let `W` be the right-angled Coxeter group whose generators are the vertices of `Y`; two of them commute if they are adjacent. `Z` acts on `Y`, and so on `W`. Let `G = W ⋊ Z`.

For a vertex `v` of `Y` let the *mirror* `X_v ⊂ Y ⊂ X` be the closed star of `v` in the barycentric subdivision of `Y`. The mirrors of a set `T` of vertices have a common point only if `T` is a simplex, and then their intersection is a cone. For `x` in `X` let `S(x)` be the set of all `v` with `x` in `X_v`. For a set `S` of generators let `W_S` be the subgroup that it generates. Let

`U = (W × X)/~`, where `(w, x) ~ (wv, x)` for `x` in `X_v`.

This is the construction of M. W. Davis. The groups `W_(S(x))` are finite, so `U` is locally finite. `G` acts on `U` with finite stabilizers and quotient `K`.

Send the generator `v` to the basis vector of its image in `L`, in the finite group `(Z/2)^(V(L))`. `Z` acts trivially on `V(L)`. Let `W'` be the kernel and `Γ = W' ⋊ Z`. A stabilizer is conjugate to some `W_T` with `T` a simplex or empty. The vertices of `T` have different images in `L`, so the stabilizer meets `Γ` only in 1. So `Γ` acts freely on `U`, with compact quotient.

**`U` is contractible.** For `w` in `W` let `In(w)` be the set of generators `v` with `wv` shorter than `w`. It is empty or a simplex. Order `W` as `w_1 = 1, w_2, ...` so that `wv` comes before `w` whenever `v` is in `In(w)`. This is possible because every `w` has only finitely many predecessors. The chamber `w_(n+1) X` meets the union of the earlier chambers in the union of its mirrors in `In(w_(n+1))`. All intersections of these mirrors are contractible, so their union is contractible. `X` is contractible. So `U` is contractible.

So `U/Γ` is a finite classifying space of dimension 3, and `H^k(Γ; ZΓ) = H_c^k(U)`.

## 4. The cohomology

Let `Q_n` be the union of the chambers `w_i X` with `i > n`. Then `w_n X ∩ Q_n` is the union of the mirrors of `w_n X` that are not in `In(w_n)`. Indeed, if `v` is not in `In(w_n)`, then `w_n v` comes later. Conversely let `w_n x` lie in `w_j X` with `j > n`. Then `w_n^(-1) w_j` is in `W_(S(x))`. If `S(x)` were contained in `In(w_n)`, then `w_n` would be the longest element of `w_n W_(S(x))`, and all others would come earlier.

So `H_c^k(Q_(n-1), Q_n)` is `H_c^k` of `X` relative to the union of the mirrors `X_v` with `v` not in `T = In(w_n)`. This union consists of the chains of simplices of `Y` that are not contained in `T`. The map `σ ↦ σ - T` retracts it properly onto `Y - T`. So

`H_c^k(Q_(n-1), Q_n) = H_c^k(X, Y - In(w_n))`.

By Lemma 2 this is 0 for `k ≤ 2` and torsion-free for `k = 3`.

A cochain with compact support vanishes on `Q_n` for large `n`. So `H_c^*(U)` is the limit of the groups `H_c^*(U, Q_n)`. The triples `(U, Q_(n-1), Q_n)` give `H_c^k(U, Q_n) = 0` for `k ≤ 2`, and

`0 → H_c^3(U, Q_(n-1)) → H_c^3(U, Q_n) → H_c^3(Q_(n-1), Q_n) → 0`.

So `H_c^k(U) = 0` for `k ≤ 2`, and `H_c^3(U)` is torsion-free. It contains `H_c^3(U, Q_1) = H_c^3(X, Y)`, and so it contains `Z[1/2]`.

So `Γ` is a duality group of dimension 3 (Brown, *Cohomology of groups*, VIII.10.1). `D` is not free, because subgroups of free abelian groups are free.

## 5. The summand, by a second argument

This argument uses neither the doubling nor the order on `W`. It gives the summand `Z[1/2]`, but not the vanishing in degrees 1 and 2, and not that `D` is torsion-free.

For a cochain `f` on `U` with compact support let `alt(f)` be the sum over all `w` in `W` of `(-1)^(length of w) w*f`, restricted to the first chamber `X`. On each compact set only finitely many terms are not 0, and `alt(f)` has compact support. On a mirror the terms of `w` and of its partner across this mirror cancel. So `alt(f)` vanishes on all mirrors. `alt` commutes with the coboundary. If `f` comes from a cochain on `X` that vanishes on `Y`, extended by 0, then `alt(f)` is that cochain. So `H_c^*(X, Y)` is a direct summand of `H_c^*(U)`, and `Z[1/2]` is a direct summand of `D`. ∎
