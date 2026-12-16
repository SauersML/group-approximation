---
rg: 2
id: cubulated-quotients-generated-by-a-subgroup-proof
kind: route
title: "Ol'shanskii's relators with long powers of elements that avoid all hyperplane stabilisers satisfy the cubical C'(1/20) criterion of Futer and Wise"
target: cubulated-quotients-generated-by-a-subgroup
requires: [cubulations-avoiding-cyclic-subgroups]
---

## 1. Quoted: Ol'shanskii's relators

Source: A. Minasyan, *On residualizing homomorphisms preserving quasiconvexity*, https://arxiv.org/abs/math/0406126, Sections 6–8 (after A. Yu. Ol'shanskii, IJAC 3 (1993), Theorem 2), in the case of one subgroup `H_1 = A`, a torsion-free group `G`, and a finite set `Q`.

Let `𝒜 = {a_1,...,a_s}` be a finite symmetric generating set of `G`, `|.|` the word length. *`(λ,c)`-quasigeodesic*, for a path in the Cayley graph, means `λ·length(p') − c ≤ d(p'_-,p'_+)` for all subpaths `p'`. Let `ℛ` be a finite set of words closed under inverses and cyclic shifts.
A subword `U` of `R ∈ ℛ` is an *`ε`-piece* if `R ≡ UV` and there is `R' ∈ ℛ`, `R' ≡ U'V'`, with `U' = YUZ` in `G`, `|Y|,|Z| ≤ ε` and `YRY^{-1} ≠ R'` in `G`. Condition `C(ε,μ,λ,c,ρ)` requires: all words in `ℛ` are `(λ,c)`-quasigeodesic and have length at least `ρ`, and every `ε`-piece `U` of `R ∈ ℛ` has length less than `μ|R|`. Condition `C_1(ε,μ,λ,c,ρ)` is a stronger variant (it also restricts overlaps of `R` with itself, and is used for annular diagrams); see Ol'shanskii's paper.

**(O1)** There are `λ ∈ (0,1]`, `c ≥ 0`, elements `w_1,...,w_s ∈ A` of infinite order and elements `x_{i0} ∈ a_iA`, with shortest words `W_i`, `X_{i0}`, such that for every `μ > 0` there are `l ∈ N` and words `X_{ij}` (`1 ≤ i ≤ s`, `1 ≤ j ≤ l`) that represent elements of `A`, with the following property. Put

`R_i = R_i^{(m)} ≡ X_{i0}W_i^mX_{i1}W_i^m...X_{il}W_i^m`,

and let `ℛ_m` be the set of cyclic shifts of the `R_i^{±1}`. Then for all `ε ≥ 0`, `ρ > 0` there is `m_0` such that for `m ≥ m_0` the set `ℛ_m` satisfies `C(ε,μ,λ,c,ρ)` and `C_1(ε,μ,λ,c,ρ)`, and every path labelled by a power of some `R_i^{±1}` is `(λ,c)`-quasigeodesic.

**(O2)** There is `μ_0 > 0` such that, if in (O1) `μ ≤ μ_0`, then for all sufficiently large `m` the group `Ḡ_m = G/⟨⟨R_1^{(m)},...,R_s^{(m)}⟩⟩`, with the quotient map `φ`, is non-elementary hyperbolic and torsion-free, `φ` is injective on `Q`, and 4 holds.

*Where this is in the source.* The `w_i`, `x_{i0}`, `λ`, `c` are chosen in Section 7 ("Main construction") before `μ`; (O1) is Lemmas 7.1 and 7.2 there. (For torsion-free `G` one can take `b_i = 1`, so `x_{i0} = a_ic_i'` with `c_i' ∈ A`.) (O2) is the proof of Theorem 1, parts 1), 2), 5), 6), 7), in Section 8: there `μ` is taken small, then `ε`, `ρ` are given by the small cancellation lemmas of Section 6, and then every
sufficiently large `m` is admitted; for 5)–7) that text refers to the proofs of Ol'shanskii's Theorems 2 and 3, which use the same relators in the same way. Larger `ε`, `ρ` and smaller `μ` make the condition `C(ε,μ,λ,c,ρ)` stronger, so extra requirements of this kind do no harm. (`Ḡ_m` is torsion-free by 6) and 7).)

*About 4.* For the convenience of the reader, here is why 4 holds for large `m`. Let `1 ≠ a ∈ Q` and let `b ∈ G` be such that `φ(b)` commutes with `φ(a)`. Consider all annular diagrams over `Ḡ_m` whose two boundary contours have the same label, a geodesic word for `a`, and in which the label of a path that joins the base points represents `φ(a^kb)` for some `k` (another such path changes only `k`). There is one, because `φ(b)` commutes with `φ(a)`; take one with the least number of faces with label in `ℛ_m`. It is reduced (Section 6 of the source), since the elementary
transformations replace a disc subdiagram by another one with the same boundary label; the connecting path can be pushed to the boundary of the disc, so its class in `Ḡ_m` does not change. If the reduced diagram had a face with label in `ℛ_m`, then by the annular form of Greendlinger's lemma (Lemma 6.3 there, for `C_1`; it is Lemma 8.1 of Ol'shanskii's paper) the boundary of some such face would be, up to a fraction `23μ < 1/2` (we take `μ_0 < 1/46`), in `ε`-contiguity with the two contours. But each of the contiguity arcs has length at most `(|a| + 2ε + c)/λ`, which is small compared with `|R_i^{(m)}|`. So there is no such face, the diagram is a diagram over `G`, and there is `b' ∈ C_G(a)` with
`φ(b') = φ(a^kb)`. Hence `φ(b) ∈ φ(C_G(a))`.

*Property 2.* `R_i = 1` in `Ḡ_m` and `x_{i0} ∈ a_iA`, all other factors being in `A`, so `φ(a_i) ∈ φ(A)` for all `i`. Hence `φ(A) = Ḡ_m`.

So it remains to show that, for a suitable choice of `μ` and all large `m`, `Ḡ_m` acts properly and cocompactly on a CAT(0) cube complex.

## 2. Quoted: a cubical small cancellation criterion

Source: D. Futer, D. T. Wise, *Cubulating random quotients of hyperbolic cubulated groups*, https://arxiv.org/abs/2106.04497, Section 3 (after Wise, *The structure of groups with a quasiconvex hierarchy*). In this section distances in a cube complex are combinatorial: a path is an edge path. A *cubical presentation* `X^* = ⟨X̄ | Y_1,...,Y_n⟩` consists of
nonpositively curved cube complexes and local isometries `Y_i -> X̄`; `π_1X^*` is `π_1X̄` modulo the normal closure of the images of the `π_1Y_i`. Let `X`, `Ỹ_i` be the universal covers. A *cone-piece* in `Y_i` is a component of `Ỹ_i ∩ gỸ_j`, `g ∈ π_1X̄`, for lifts with `Ỹ_i ≠ gỸ_j`. A *wall-piece* in `Y_i` is a nonempty intersection
`Ỹ_i ∩ N(U)`, where `U` is a hyperplane of `X` disjoint from `Ỹ_i` and `N(U)` is its carrier. The *systole* `sys(Y_i)` is the least length of an essential closed edge path.

**(FW)** (Theorem 3.5 there: "Let `X^* = ⟨X | Y_1,...,Y_k⟩` be a `C'(1/20)` cubical presentation ...") Suppose `X̄` is compact, each `Y_i` is compact and deformation retracts to a closed geodesic (a closed edge path whose lift to `Ỹ_i` is a geodesic), all cone-pieces and wall-pieces in `Y_i` have diameter less than `sys(Y_i)/20`, and for each hyperplane `E` of `Y_i` the carrier `N(E)` is
embedded, `Y_i − E` is contractible and `diam N(E) < sys(Y_i)/20`. Then `π_1X^*` acts properly and cocompactly on a CAT(0) cube complex. (Cocompactness, which Futer and Wise deduce from the compactness of `X̄`, can also be seen as follows: `π_1X^*` is hyperbolic, the stabilisers of the walls are quasiconvex, and Sageev's theorem applies.)

We also use: (H) after one cubical subdivision every nontrivial element of a group acting freely and cocompactly on a CAT(0) cube complex has a combinatorial geodesic axis (Haglund, *Isometries of CAT(0) cube complexes are semi-simple*, https://arxiv.org/abs/0705.3386, Theorem 1.4, Lemma 4.2, Corollary 6.2); (Hull) if `X` is `δ`-hyperbolic of finite dimension, the convex hull of a bi-infinite combinatorial geodesic `w̃` is in the
`K_h`-neighbourhood of `w̃`, `K_h = K_h(X)` (Lemma 4.2 of Futer–Wise).

## 3. The complexes

Take `λ, c, w_i, x_{i0}` from (O1). By `cubulations-avoiding-cyclic-subgroups`, applied to `w_1,...,w_s`, the group `G` acts properly and cocompactly on a CAT(0) cube complex `X` such that

- (3.1) no hyperplane stabiliser of `X` contains `gw_i^kg^{-1}` with `k ≠ 0`, `g ∈ G`.

Subdivide `X` once; (3.1) remains true, since a hyperplane of the subdivision is parallel to one of `X` and its stabiliser is contained in the stabiliser of that one. As `G` is torsion-free the action is free. Let `X̄ = G\X`, a compact nonpositively curved cube complex with `π_1X̄ = G`. Fix a vertex `x_0` of `X`. The map `g ↦ gx_0` is a quasi-isometry `G -> X`.

*Constants.* In what follows `D_1, D_2, ...` and `Λ_1, Λ_2, ...` denote constants that depend only on `G, 𝒜, X, x_0, λ, c` and the lengths `|W_i|`. They do not depend on `μ, l, X_{ij}, ε, ρ, m`. "For large `m`" means: for all `m` larger than a bound that may depend on everything else.

Let `μ, l, X_{ij}` be as in (O1), `μ` to be fixed later. If some `R_i` is conjugate in `G` to some `R_j^{±1}`, `i ≠ j`, for a given `m`, omit one of them; this changes neither the normal closure nor `C(ε,μ,λ,c,ρ)` for the remaining set. Let `I = I(m)` be the set of remaining indices.

`R_i` has infinite order, since its powers are quasigeodesic. Let `r_i` generate the maximal elementary subgroup `E(R_i)`, which is infinite cyclic, and let `w̃_i` be a combinatorial geodesic axis of `r_i` in `X` (H). It is also an axis of `R_i`, a power of `r_i`. Let `Ỹ_i` be the convex hull of `w̃_i` and `Y_i = ⟨R_i⟩\Ỹ_i`. By (Hull), `Y_i` is compact. The inclusion `Ỹ_i ⊂ X` induces a local
isometry `Y_i -> X̄`, and `π_1X^* = Ḡ_m` for `X^* = ⟨X̄ | Y_i, i ∈ I⟩`. The closed geodesic `⟨R_i⟩\w̃_i -> Y_i` is a homotopy equivalence and an embedded circle, so `Y_i` deformation retracts to it. Let `τ_i` be the translation length of `R_i` on `w̃_i`. As `w̃_i` is a geodesic axis, every `R_i^k` moves every vertex by at least `|k|τ_i`, so `sys(Y_i) = τ_i`.

(3.2) *`τ_i ≥ |R_i|/Λ_1`.* Since powers of `R_i` are `(λ,c)`-quasigeodesic, `|R_i^n| ≥ λn|R_i| − c`; divide by `n` and use the quasi-isometry.

Let `ρ_i` be the bi-infinite path in the Cayley graph through `1` labelled by the powers of `R_i`; `R_i` acts on it as a translation. It is `(λ,c)`-quasigeodesic, so its image under `g ↦ gx_0` has Hausdorff distance at most `D_1` from `w̃_i`. With (Hull):

(3.3) every point of `gỸ_i`, `g ∈ G`, is within `D_2` of `zx_0` for some vertex `z` of `gρ_i`.

## 4. Intersections with carriers of hyperplanes

(4.1) *For large `m`, every hyperplane `U` of `X` and every `i ∈ I`, `diam(N(U) ∩ Ỹ_i) < τ_i/20`.*

Suppose there are vertices `P, P' ∈ N(U) ∩ Ỹ_i` with `d(P,P') ≥ τ_i/20`. Let `z, z'` be vertices of `ρ_i` with `zx_0`, `z'x_0` within `D_2` of `P`, `P'`. The part of `ρ_i` between `z` and `z'` has length at least `|R_i|/Λ_2` for large `m`, by (3.2). Its image is close to a geodesic from `P` to `P'` in the convex subcomplex `N(U)`, every point of which is within 1 of `U`; so all its vertices `y` satisfy `d(yx_0,U) ≤ D_3`. Let `κ` be the number of hyperplanes at distance at most `D_3` from
`x_0`. The label of this part of `ρ_i` is a subword, of length at least `|R_i|/Λ_2`, of a power of `R_i`. The words `X_{ij}` and `l` are fixed, so for large `m` this subword contains `W_i^{±n}` with `n ≥ κ`. So there is `y ∈ G` such that `yw_i^jx_0` is within `D_3` of `U` for `0 ≤ j ≤ κ`. Then the `κ+1` hyperplanes `w_i^{-j}y^{-1}U` are at distance at most `D_3` from `x_0`, so two of them are equal: `w_i^{-j}y^{-1}U =
w_i^{-j'}y^{-1}U` with `j ≠ j'`. So `yw_i^{j'-j}y^{-1}` stabilises `U`, against (3.1).

So wall-pieces in `Y_i` have diameter less than `sys(Y_i)/20`.

(4.2) *Hyperplanes of `Y_i`.* Let `E` be a hyperplane of `Y_i` and `Ẽ` a lift to `Ỹ_i`; `Ẽ = U ∩ Ỹ_i` for a hyperplane `U` of `X`. The line `w̃_i` has points on both sides of `U`, since otherwise its convex hull `Ỹ_i` would be on one side; being a geodesic it crosses `U` exactly once. The carrier of `Ẽ` in `Ỹ_i` is contained in `N(U) ∩ Ỹ_i`, so by (4.1) it has diameter less than `τ_i/20`. So `diam N(E) < sys(Y_i)/20`. For `k ≠ 0` and
`P, P' ∈ N(Ẽ)` we have `d(P, R_i^kP') ≥ d(P',R_i^kP') − d(P,P') > τ_i − τ_i/20 > 0`. So the translates `R_i^kN(Ẽ)` are pairwise disjoint and `N(E)` is embedded. The hyperplanes `R_i^kẼ` are met by `w̃_i` in the order of `k`; they cut `Ỹ_i` into pieces, the piece between `Ẽ` and `R_iẼ` is mapped homeomorphically onto `Y_i − E`, and it is an intersection of `Ỹ_i` with two open halfspaces, so convex and contractible.

## 5. Cone-pieces

(5.1) *There is `Λ_5` such that, if `μ ≤ 1/Λ_5`, then for large `m` all cone-pieces in `Y_i`, `i ∈ I`, have diameter less than `τ_i/20`.*

Let `i, j ∈ I`, `g ∈ G`, and suppose `P, P' ∈ Ỹ_i ∩ gỸ_j` with `d(P,P') ≥ τ_i/20`. By (3.3) there are vertices `z_1, z_2` of `ρ_i` and `z_1', z_2'` of `gρ_j` with `d(z_1,z_1') ≤ D_4`, `d(z_2,z_2') ≤ D_4`, and for large `m` the part of `ρ_i` between `z_1` and `z_2` has length at least `|R_i|/Λ_3`. As both paths are `(λ,c)`-quasigeodesic, each vertex `z` of `ρ_i` between `z_1` and `z_2` is within
`D_5 ≥ D_4` of a vertex `z'` of `gρ_j` between `z_1'` and `z_2'`. For `m -> ∞` the quotient `|R_i|/|R_j|` tends to `|W_i|/|W_j|`. So there is `Λ_4 ≥ Λ_3` such that, for large `m`, if `z` is chosen at path distance `⌈|R_i|/Λ_4⌉` from `z_1`, then the part of `gρ_j` between `z_1'` and `z'` has length at most `(|R_i|/Λ_4 + 1 + 2D_5 + c)/λ ≤ |R_j|`.

Let `U` be the label of `ρ_i` from `z_1` to `z`, and `R` the word of length `|R_i|` read on `ρ_i` from `z_1` in the same direction; it is a cyclic shift of `R_i` or `R_i^{-1}`, `R ≡ UV`. Let `U'` be the label of `gρ_j` from `z_1'` to `z'`, and `R' ≡ U'V'` the word of length `|R_j|` read on `gρ_j` from `z_1'` in this direction, a cyclic shift of `R_j^{±1}`. (If `z' = z_1'`, take either direction.) With `Y = z_1'^{-1}z_1` and `Z =
z^{-1}z'` we have `U' = YUZ` in `G`, `|Y|,|Z| ≤ D_4 + D_5`. Take `Λ_5 = Λ_4` and use `C(ε,μ,λ,c,ρ)` with `ε ≥ D_4 + D_5` and `μ ≤ 1/Λ_5`: as `|U| ≥ μ|R|`, `U` is not an `ε`-piece, so `YRY^{-1} = R'` in `G`, that is

`z_1Rz_1^{-1} = z_1'R'z_1'^{-1}.`

The left side is `R_i^{±1}`: the element that translates `ρ_i` by one period. The right side is `gR_j^{±1}g^{-1}`. So `R_i` and `R_j^{±1}` are conjugate, and `i = j` by the choice of `I`. Then `g` normalises `⟨R_i⟩`, so `g ∈ E(R_i) = ⟨r_i⟩`, hence `gw̃_i = w̃_i` and `gỸ_i = Ỹ_i`. This case is excluded in the definition of cone-pieces.

## 6. Conclusion

Let `μ = min(μ_0, 1/Λ_5)`, take `l`, `X_{ij}` from (O1), then `ε = D_4 + D_5`, `ρ = 1`, and then `m` so large that (O1) holds for these `ε, ρ`, (O2) holds, and Sections 4 and 5 apply. All hypotheses of (FW) are satisfied. So `Ḡ = Ḡ_m` acts properly and cocompactly on a CAT(0) cube complex. The other properties are (O2) and Property 2 of Section 1. ∎
