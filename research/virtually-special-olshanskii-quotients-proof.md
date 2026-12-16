---
rg: 2
id: virtually-special-olshanskii-quotients-proof
kind: route
title: "The cubical presentation lives on the quotient of the cube complex by the torsion-free kernel; properness is tested on the torsion-free preimage of one infinite cyclic group at a time"
target: virtually-special-olshanskii-quotients
requires: [cubulations-avoiding-cyclic-subgroups, common-quotients-of-cubulated-hyperbolic-groups]
---

"Virtually special" and "acts properly and cocompactly on a CAT(0) cube complex" are equivalent for hyperbolic groups: Agol (*The virtual Haken conjecture*, Theorem 1.1) for one direction; for the other see the first paragraph of the proof of `common-quotients-of-cubulated-hyperbolic-groups`, which does not use that the group is torsion-free (Bergeron–Wise, *A boundary criterion for cubulation*, Theorem 1.4).

We first prove (a). As `E_G(G)` is normalised by `H_1`, we have `E_G(G) ≤ E_G(H_1) = 1`.

## 1. Ol'shanskii's relators

Source: A. Minasyan, *On residualizing homomorphisms preserving quasiconvexity*, https://arxiv.org/abs/math/0406126, Theorem 1 and Sections 6–8. Let `𝒜 = {a'_1,...,a'_r}` be a finite symmetric generating set of `G`, `|.|` the word length. Put `s = kr`, let `(a_i, Ĥ_i)`, `1 ≤ i ≤ s`, run through all pairs `(a'_p, H_q)`. The conditions `C(ε,μ,λ,c,ρ)`, `C_1(ε,μ,λ,c,ρ)` for a set `ℛ` of words that is closed under inverses and cyclic shifts are those of Ol'shanskii (IJAC 3 (1993), Chapter 4), to which that text refers. We use only `C`: all words in `ℛ` are `(λ,c)`-quasigeodesic and have length at least `ρ`, and every `ε`-piece `U` of `R ∈ ℛ` has length less than `μ|R|`; here a subword `U` of `R ≡ UV` is an `ε`-piece if there is `R' ∈ ℛ`, `R' ≡ U'V'`, with `U' = YUZ` in `G`, `|Y|,|Z| ≤ ε`, and
`YRY^{-1} ≠ R'` in `G`. As all `E_G(H_q)` are trivial, the `H_q` are `G`-subgroups in the sense of that text.

**(O1)** There are `λ ∈ (0,1]`, `c ≥ 0`, elements `w_i ∈ Ĥ_i` of infinite order and `x_{i0} ∈ a_iĤ_i`, with

- (1.1) `E(w_i) = ⟨w_i⟩`, where `E(w)` is the maximal elementary subgroup containing `w`; and `w_i`, `w_j` are not commensurable for `i ≠ j`;
- (1.2) `x_{i0} ∉ ⟨w_i⟩`,

such that for every `μ > 0` there are `l ≥ 1` and elements `x_{i1},...,x_{il} ∈ Ĥ_i` with

- (1.3) `x_{ij} ∉ ⟨w_i⟩`, and `⟨w_i⟩x_{ij}⟨w_i⟩ ≠ ⟨w_i⟩x_{ij'}⟨w_i⟩` for `j ≠ j'`, `0 ≤ j, j' ≤ l`,

with the following property. Let `W_i`, `X_{ij}` be shortest words for `w_i`, `x_{ij}`, let `R_i = R_i^{(m)} ≡ X_{i0}W_i^mX_{i1}W_i^m...X_{il}W_i^m`, and let `ℛ_m` be the set of cyclic shifts of the `R_i^{±1}`. For all `ε ≥ 0`, `ρ > 0` and all sufficiently large `m` the set `ℛ_m` satisfies `C(ε,μ,λ,c,ρ)` and `C_1(ε,μ,λ,c,ρ)`, and all paths labelled by powers of `R_i^{±1}` are `(λ,c)`-quasigeodesic.

**(O2)** There is `μ_0 > 0` such that, if `μ ≤ μ_0`, then for all sufficiently large `m` the quotient `φ: G -> Ḡ = G/N`, `N = ⟨⟨R_1,...,R_s⟩⟩`, has all the properties in (a) with the possible exception of "virtually special".

*Where this is in the source.* The `w_i` are `Ĥ_i`-suitable, which by definition means `E(w_i) = T × ⟨w_i⟩` with `T = E_G(Ĥ_i) = 1`, and pairwise non-commensurable; `x_{i0}` is defined in Section 7, where `b_i = 1` can be taken. The `x_{ij}`, `j ≥ 1`, are supplied by Lemma 2.12 there (Lemma 3.7 of Ol'shanskii), applied to the non-elementary subgroup `K_i ≤ Ĥ_i` and the constant `C_1` of Section 7; by the remark after Lemma 6.1 any such elements can be used. The lemma gives (1.3) for `j, j' ≥ 1`. For `j = 0`: take `l + 1` elements as in that lemma; at most one of them is in
`⟨w_i⟩x_{i0}⟨w_i⟩`; leave out this one, or any one.
The quasigeodesic property is Lemma 7.1, the small cancellation condition Lemma 7.2, and (O2) is the proof of Theorem 1 in Section 8, parts 1), 2), 3), 5), 6), 7), 9). For part 9), which gives `E_Ḡ(Ḡ) = 1`, the source replaces `Q` by `Q ∪ ⟨g⟩` for a suitable `g ∈ G`; so `w_i`, `x_{i0}` are the elements that Section 7 there constructs for this larger set. A finite `Q` satisfies the smallness condition of the theorem.

## 2. The cube complex and the lines

By `cubulations-avoiding-cyclic-subgroups`, applied to `w_1,...,w_s`, `G` acts properly and cocompactly on a CAT(0) cube complex `X` such that

- (2.1) no hyperplane stabiliser contains `gw_i^kg^{-1}` with `k ≠ 0`, `g ∈ G`.

We subdivide `X` twice; (2.1) remains true. Distances in `X` are combinatorial. Let `x_0` be a vertex; `g ↦ gx_0` is a quasi-isometry. Constants `D_1, D_2,...`, `Λ_1, Λ_2,...` depend only on `G`, `𝒜`, `X`, `x_0`, `λ`, `c` and the `w_i`, not on `μ, l, x_{ij}, ε, ρ, m`. "For large `m`" means: for all `m` larger than a bound that may depend on all other data.

Let `ρ_i` be the bi-infinite path in the Cayley graph through `1` that is labelled by the powers of `R_i`. `R_i` translates it by one period. Fix `i`, write `w = w_i`, `x_j = x_{ij}`. The path is a sequence of *blocks*, subpaths labelled `W^m`, separated by *connectors* labelled `X_j`. Let `v_n`, `n ∈ Z`, be the starting vertices of the blocks, in their order, numbered such that `v_{n+1} = v_nw^mx_{j(n)}` with `j(n) ∈ {0,...,l}`, `j(n) ≡ n mod (l+1)`. Then `R_iv_n = v_{n+l+1}`. Let `L_n = v_n⟨w⟩`.

(2.2) *Let `D ≥ 0`, `x ∈ G`, let `t_1 < ... < t_q` and `σ_1,...,σ_q` be integers with `d(xw_i^{t_a},w_j^{σ_a}) ≤ D`, and let `q` be larger than the number of elements of the ball of radius `D`. Then `i = j`, `x ∈ ⟨w_i⟩`, and `σ_b − σ_a = t_b − t_a` for some `a < b`.* Indeed, `w_j^{-σ_a}xw_i^{t_a} = w_j^{-σ_b}xw_i^{t_b}` for some `a < b`, so `xw_i^{t_b−t_a}x^{-1} = w_j^{σ_b−σ_a}`. The left side has infinite order. By (1.1) `i = j`, `x ∈ E(w_i) = ⟨w_i⟩`,
and then the exponents are equal.

(2.3) *For large `m`, `L_n ≠ L_{n'}` for `n ≠ n'`.* Let `n < n'` and `L_n = L_{n'}`. If `n' = n+1`, then `x_{j(n)} ∈ ⟨w⟩`, against (1.2), (1.3). If `n' > n+1`, the part of `ρ_i` from `v_nw^m` to `v_{n'}` is a quasigeodesic with both ends on the quasigeodesic line `L_n`, so it is in a neighbourhood of `L_n` whose radius does not depend on `m`. It contains the block number `n+1`. By (2.2), with `x = v_n^{-1}v_{n+1}`, `L_{n+1} = L_n`, which was excluded.

(2.4) **Lemma.** *For large `m` the following holds for all `g ∈ G` and all `i, j`. If `gρ_i` and `ρ_j` have the same two end points in `∂G`, then `i = j` and `g ∈ ⟨R_i⟩`.*

*Proof.* `gρ_i` and `ρ_j` are `(λ,c)`-quasigeodesic lines, so their Hausdorff distance is at most `D_1`. Let `v'_n` be the starting vertices of the blocks of `ρ_j`. Consider the block number `n` of `ρ_i`. For `0 ≤ t ≤ m` let `p_t` be a vertex of `ρ_j` with `d(gv_nw_i^t,p_t) ≤ D_1`. The part of `ρ_j` that contains all `p_t` has length at most `Λ_1m + D_2`, so it meets at most `Λ_2` connectors and `Λ_2 + 1` blocks of `ρ_j`. As the lengths of the connectors do not depend on
`m`, `p_t` lies in a connector only for a number of `t` that is bounded independently of `m`. So for large `m` there is one block of `ρ_j`, number `n*`, that contains `p_t` for at least `m/(2Λ_2+2)` numbers `t`. By (2.2), applied to `x = v'^{-1}_{n*}gv_n`, we get `i = j` and `gL_n = L_{n*}`; moreover, if we use only numbers `t` with large mutual distances, we find `t_a < t_b` in this set, `t_b − t_a` large, such that `p_{t_a}` comes before `p_{t_b}` on `ρ_j`.

So `i = j`, `v'_n = v_n`, and by (2.3) `n*` is the only number with `gL_n = L_{n*}`; put `β(n) = n*`. Two quasigeodesic lines at finite Hausdorff distance have the same or the opposite order for points that are far apart; by the last remark it is the same order here. Let `n < n'`. As many `t` are available, we can choose points in the blocks `n` and `n'` that are far apart from each other and are mapped by `g` close to the blocks `β(n)` and `β(n')`. So `β(n) ≤ β(n')`, and `β` is injective by (2.3). The same is true for `g^{-1}`,
which gives the inverse map. So `β` is an increasing bijection of `Z`: there is `h` with `β(n) = n + h` for all `n`.

Write `gv_n = v_{n+h}w^{u_n}`. From `v_{n+1} = v_nw^mx_{j(n)}` we get `v_{n+h}w^{u_n+m}x_{j(n)} = gv_{n+1} = v_{n+h}w^mx_{j(n+h)}w^{u_{n+1}}`, so `w^{u_n}x_{j(n)} = x_{j(n+h)}w^{u_{n+1}}`. By (1.3) `j(n) = j(n+h)`, so `l+1` divides `h`. If `u_n ≠ 0`, then `x_{j(n)}` conjugates a nontrivial power of `w` to a power of `w`, so `x_{j(n)} ∈ E(w) = ⟨w⟩`, a contradiction. So `gv_n = v_{n+h} = R_i^{h/(l+1)}v_n`, and `g ∈ ⟨R_i⟩`. ∎

*The convex subcomplexes.* `R_i` has infinite order and acts on the subdivided complex without inversions, so it has a combinatorial geodesic axis `w̃_i` in `X` (Haglund, *Isometries of CAT(0) cube complexes are semi-simple*, https://arxiv.org/abs/0705.3386, Theorem 1.4, Corollary 6.2). Let `τ_i` be its translation length on `w̃_i`; every vertex of `X` is moved by `R_i^k` by at least `|k|τ_i`. Let `Ỹ_i` be the convex hull of `w̃_i`, and `Y_i = ⟨R_i⟩\Ỹ_i`, a compact complex, because `Ỹ_i` is in the
`K_h`-neighbourhood of `w̃_i`, `K_h = K_h(X)` (Futer–Wise, *Cubulating random quotients of hyperbolic cubulated groups*, https://arxiv.org/abs/2106.04497, Lemma 4.2). Let `𝒴 = {gỸ_i : g ∈ G, 1 ≤ i ≤ s}`. If `gỸ_i = g'Ỹ_j`, then `gρ_i` and `g'ρ_j` have the same end points, so (2.4) gives:

(2.5) *For large `m`: `gỸ_i = g'Ỹ_j` if and only if `i = j` and `g^{-1}g' ∈ ⟨R_i⟩`. The stabiliser of `Ỹ = gỸ_i ∈ 𝒴` in `G` is `R_Ỹ := ⟨gR_ig^{-1}⟩`.*

## 3. Small cancellation

(3.1) `τ_i ≥ |R_i|/Λ_3`, *and every point of `gỸ_i` is within `D_3` of `zx_0` for some vertex `z` of `gρ_i`.* The first holds because `|R_i^n| ≥ λn|R_i| − c`. The second holds because the image of `ρ_i` in `X` and `w̃_i` are quasigeodesic lines with the same ends, and `Ỹ_i` is close to `w̃_i`.

(3.2) *For large `m`, `diam(N(U) ∩ Ỹ) < τ_i/20` for every hyperplane `U` of `X` and every `Ỹ = gỸ_i ∈ 𝒴`.* We may take `g = 1`. Suppose there are vertices `P, P' ∈ N(U) ∩ Ỹ_i` with `d(P,P') ≥ τ_i/20`. Let `z, z'` be vertices of `ρ_i` with `zx_0`, `z'x_0` within `D_3` of `P`, `P'`. The part of `ρ_i` between `z` and `z'` has length at least `|R_i|/Λ_4` for large `m`. Its image is close to a geodesic from `P` to `P'` in the convex subcomplex `N(U)`; so all its vertices `y` satisfy
`d(yx_0,U) ≤ D_4`. Let `κ` be the number of hyperplanes at distance at most `D_4` from `x_0`. As the `X_{ij}` and `l` are fixed, for large `m` this part contains a subpath labelled `W_i^{±κ}`. So there is `y ∈ G` such that `yw_i^jx_0` is within `D_4` of `U` for `0 ≤ j ≤ κ`. Two of the `κ+1` hyperplanes `w_i^{-j}y^{-1}U` are equal, so `yw_i^{k}y^{-1}` stabilises `U` for some `k ≠ 0`, against (2.1).

(3.3) *Hyperplanes of `Y_i`.* A hyperplane of `Ỹ_i` is `Ẽ = U ∩ Ỹ_i` for a hyperplane `U` of `X`; it is crossed by `w̃_i` exactly once, because `Ỹ_i` is the hull of the geodesic `w̃_i`. By (3.2) its carrier has diameter less than `τ_i/20`, so the translates of the carrier under `⟨R_i⟩` are pairwise disjoint, the carrier of the image `E` of `Ẽ` in `Y_i` is embedded and has diameter less than `τ_i/20`, and `Y_i − E` is the image of the part of `Ỹ_i` between `Ẽ` and `R_iẼ`, a convex set, so it is contractible.

(3.4) *There is `Λ_5` such that, if `μ ≤ 1/Λ_5`, then for large `m` and `Ỹ ≠ Ỹ'` in `𝒴`, `Ỹ` a translate of `Ỹ_i`, `diam(Ỹ ∩ Ỹ') < τ_i/20`.* We may take `Ỹ = Ỹ_i`, `Ỹ' = gỸ_j`. Suppose `P, P' ∈ Ỹ_i ∩ gỸ_j` with `d(P,P') ≥ τ_i/20`. By (3.1) there are vertices `z_1, z_2` of `ρ_i` and `z_1', z_2'` of `gρ_j` with `d(z_1,z_1'), d(z_2,z_2') ≤ D_5`, and for large `m` the part of `ρ_i` between `z_1` and `z_2` has length at least `|R_i|/Λ_4`. Each vertex `z` of `ρ_i`
between `z_1` and `z_2` is within `D_6 ≥ D_5` of a vertex `z'` of `gρ_j` between `z_1'` and `z_2'`. For `m -> ∞` the quotient `|R_i|/|R_j|` tends to `|W_i|/|W_j|`. So there is `Λ_5 ≥ Λ_4` such that, for large `m`, if `z` has path distance `⌈|R_i|/Λ_5⌉` from `z_1`, then the part of `gρ_j` between `z_1'` and `z'` has length at most `|R_j|`. Let `U` be the label of `ρ_i` from `z_1` to `z`, and `R ≡ UV` the word of length `|R_i|` read on `ρ_i` from `z_1` in the same direction, a cyclic shift
of `R_i^{±1}`; let `U'` be the label of `gρ_j` from `z_1'` to `z'` and `R' ≡ U'V'` the word of length `|R_j|` read from `z_1'` in this direction, a cyclic shift of `R_j^{±1}`. With `Y = z_1'^{-1}z_1`, `Z = z^{-1}z'` we have `U' = YUZ` in `G`. We use `C(ε,μ,λ,c,ρ)` with `ε ≥ 2D_6`: as `|U| ≥ μ|R|`, `U` is not an `ε`-piece, so `YRY^{-1} = R'`, that is `z_1Rz_1^{-1} = z_1'R'z_1'^{-1}` in `G`. The left side is `R_i^{±1}`, the right side is `gR_j^{±1}g^{-1}`. So `ρ_i` and `gρ_j` have
the same end points, and by (2.4) `i = j`, `g ∈ ⟨R_i⟩`, `gỸ_j = Ỹ_i`. This was excluded.

Now fix `μ = min(μ_0,1/Λ_5)`, then `l` and the `x_{ij}`, then `ε`, `ρ`, and then `m` so large that all statements above hold. As there are only finitely many `Y_i`, and the diameters are integers, there is `α < 1/20` such that all diameters in (3.2)–(3.4) are less than `ατ_i`. These bounds, with the same `α`, remain true if `X` is now subdivided further: a subdivision multiplies `τ_i` and the diameters by 2, the hull of `w̃_i` becomes the subdivision of `Ỹ_i`, and carriers of new hyperplanes are contained in carriers of old ones. (2.1) and (2.5) also remain true.

## 4. Cubical presentations with the same universal cover

`N` is torsion-free by (O2), and the stabilisers of points of `X` are finite. Let `L` be any torsion-free subgroup of `G` that contains `N`. It acts freely on `X`, so `L\X` is a nonpositively curved cube complex, in general not compact. For `Ỹ ∈ 𝒴` let `Y_Ỹ = R_Ỹ\Ỹ`; as `R_Ỹ ≤ N ≤ L`, there is a local isometry `Y_Ỹ -> L\X`. Let

`X_L^* = ⟨L\X | Y_Ỹ : Ỹ ∈ L\𝒴⟩`

(one cone for each `L`-orbit in `𝒴`; by (2.5) the choice of the representative does not matter).

(4.1) `π_1X_L^* = L/N`, because `N` is generated by all the groups `R_Ỹ`. *The universal cover of `X_L^*` is `𝔼 = X_N^*`*: the preimage of the cone on `Y_Ỹ` in the covering that belongs to `N` consists of the cones on `Y_{hỸ}`, `h ∈ L`, one for each element of `N\LỸ`, since the stabiliser of `Ỹ` in `L` is `R_Ỹ ≤ N`. So `𝔼` does not depend on `L`. The group `Ḡ = G/N` acts on `𝔼`; restricted to `L/N` this is the action by deck transformations.

(4.2) *Walls in the cones.* `Y_i` deformation retracts to the closed geodesic `⟨R_i⟩\w̃_i`, which has an even number `τ_i` of edges, because `X` was subdivided. By (3.3) each hyperplane of `Y_i` is dual to exactly one edge of it. As in Futer–Wise, a *wall* of `Y_i` is the pair of hyperplanes dual to two antipodal edges. We transport this structure by `g ∈ G` to `Y_{gỸ_i}`. By (2.5) this is well defined, since the stabiliser of `Ỹ_i` acts trivially on `Y_i`. So the structure on all cones is invariant under `G`. By (2.5) also
the group `Aut(Y_Ỹ -> L\X)` is trivial.

(4.3) *`X_L^*` satisfies the hypotheses of Theorem 3.8 of Futer–Wise.* That theorem (a restatement of Wise, *The structure of groups with a quasiconvex hierarchy*, Theorem 5.44, with Lemma 3.70 and Corollary 5.45) says: if `X^* = ⟨X | {Y_i}⟩` is `C'(1/14)` with a `B(6)` wall structure, the hyperplanes of the cones are piecefully convex, each infinite order element of `Aut(Y_i)` is cut by a wall, and a separation condition for geodesics in the cones holds, then `π_1X^*` acts with torsion stabilisers on the cube complex dual to
the wall structure on the universal cover. No compactness of the base is assumed; the same is true for the restatements by Arenas (arXiv:2202.01048, Theorem 2.27) and Arenas–Jankiewicz–Wise (arXiv:2509.13447, Theorem 8.1), who use it for non-compact bases (Theorem 7.12 there), and for the corresponding Theorem 5.50 in Wise's manuscript of October 2012, whose proof takes a lift of minimal translation length of an element of infinite order and finds a wall that cuts its axis. Definitions 3.1 and 3.6 of Futer–Wise are
written for finitely many cones; here there may be infinitely many, but they form finitely many isometry types (finitely many `G`-orbits), so all constants are uniform. The proof of Theorem 3.5 of Futer–Wise verifies these hypotheses, and the condition `B(8)`, for the wall structure of (4.2). It uses about the presentation only: the cones are compact and deformation retract to closed geodesics; hyperplanes of the cones have embedded carriers and contractible complements; all pieces in `Y` and all carriers of hyperplanes of `Y` have diameter less than `α·sys(Y)` for one constant `α < 1/20`; `Aut(Y_i -> X)` preserves the wall structure; and `X` may be
subdivided a finite number of times. (There finiteness of the presentation is used to find `α` and the number of subdivisions, and compactness of `X` for cocompactness.) All this holds for `X_L^*`: pieces of `X_L^*` are the intersections in (3.4) and intersections `Ỹ ∩ N(U)`, `U ∩ Ỹ = ∅`, which are covered by (3.2), and `sys(Y_Ỹ) = τ_i`. The further subdivisions are made now, after `m` and `α` have been fixed; see the end of Section 3.

So `𝔼` carries a wall structure whose walls are the classes of the equivalence relation on hyperplanes of `N\X` that is generated by the walls of the cones. It is the same for all `L`, and `Ḡ` preserves it.

## 5. The action of Ḡ

Let `𝔼_0 = N\X ⊂ 𝔼`, `x̄_0` the image of `x_0`. `Ḡ` acts properly and cocompactly on `𝔼_0`.

(5.1) *The stabiliser `Ḡ_𝒲` of a wall `𝒲` of `𝔼` is quasiconvex in `Ḡ`, and there are finitely many orbits of walls.* Every hyperplane of `𝔼_0` belongs to exactly one wall, and there are finitely many `Ḡ`-orbits of edges of `𝔼_0`. If `e` and `ḡe` are edges dual to `𝒲`, then `ḡ ∈ Ḡ_𝒲`. So `Ḡ_𝒲` has finitely many orbits on the edges dual to `𝒲`, and acts cocompactly on the carrier `N(𝒲)`, the union of the carriers of the hyperplanes of `𝒲` and of the cones that they meet (every edge of `𝔼_0` lies in finitely many cones, because `R_Ỹ` acts cocompactly on `Ỹ`, `G` acts properly on `X`, and `𝒴` consists of finitely many orbits). `N(𝒲)` is connected, and the action of `Ḡ_𝒲` on `N(𝒲) ∩ 𝔼_0` is proper. By Jankiewicz–Wise, *Cubulating small cancellation free products*,
https://arxiv.org/abs/2111.03948, Lemma 2.7 (Wise, loc. cit., Corollary 5.30): "Let `X^*` be `B(8)`. Suppose that pieces have uniformly bounded diameter. Then for each wall `W`, the map `N(W) -> X̃^*` is a quasi-isometric embedding with uniform quasi-isometry constants." (We apply it to `X_N^*`, that is, `L = N`. In Wise's manuscript of 2012 this is Lemma 5.35, and the hypothesis is that pieces and cones are uniformly bounded in size. Both hold here, since there are finitely many isometry types of cones.) So the orbit map from `Ḡ_𝒲` to `𝔼_0`, and to `Ḡ`, is a quasi-isometric embedding.

*The walls of `Ḡ`.* For a wall `𝒲` with halfspaces `𝒲^+`, `𝒲^-` let `A_𝒲 = {ḡ ∈ Ḡ : ḡx̄_0 ∈ 𝒲^+}`. The partition `{A_𝒲, Ḡ − A_𝒲}` is a `Ḡ_𝒲`-wall in the sense of Hruska–Wise, *Finiteness properties of cubulated groups*, https://arxiv.org/abs/1209.1074, Definition 2.10: if `ḡ ∈ A_𝒲`, `ḡa ∉ A_𝒲` for a generator `a`, then a path of bounded length from `ḡx̄_0` to `ḡax̄_0` crosses `𝒲`, and `Ḡ_𝒲` acts cocompactly on `𝒲 ∩ 𝔼_0`. Let `C` be the CAT(0) cube complex dual to the set of those partitions of `Ḡ`, for all walls `𝒲`, that have
two nonempty parts. By (5.1) and Theorem 7.1 there, `Ḡ` acts cocompactly on `C`.

(5.2) *No element `ḡ ∈ Ḡ` of infinite order fixes a vertex of `C`.* Let `L` be the preimage of `⟨ḡ⟩` in `G`. An element of finite order in `L` has finite order in `L/N ≅ Z`, so it lies in `N`, which is torsion-free. So `L` is torsion-free, contains `N`, and `π_1X_L^* = L/N = ⟨ḡ⟩`.
(*A remark on the source.* The proof of Theorem 5.50 in the manuscript of 2012 uses that the axis of a minimal lift of `ḡ` is geodesic in the universal cover, which need not be true for `ḡ` itself. It is enough to prove (5.2) for a power of `ḡ`. The 1-skeleton of `𝔼_0` is a locally finite hyperbolic graph on which `Ḡ` acts cocompactly, so some power `ḡ^n`, `n ≥ 1`, has an axis that is a geodesic of `𝔼_0`; it lifts to a geodesic axis in `X` of a lift of `ḡ^n`, and the argument of the manuscript applies to this axis. We did not see the
published proof of Theorem 5.44.) By (4.3) `⟨ḡ⟩` acts with torsion stabilisers, that is, freely, on the cube complex `C(𝔼)` dual to the wall structure of `𝔼`. A vertex of `C(𝔼)` is a choice of a halfspace for every wall such that any two chosen halfspaces meet and every
point of `𝔼_0` that is not on a wall is in all but finitely many of them. Let `c` be a vertex of `C`. For a wall `𝒲` of `𝔼` choose the halfspace that contains the part of `Ḡx̄_0` that `c` chooses; if one of the two parts is empty, choose the halfspace that contains `Ḡx̄_0`. Any two chosen halfspaces meet: this is clear if `c` chooses for both walls, or if for one of them all of `Ḡx̄_0` is contained in the chosen halfspace. The point `x̄_0` is in all but finitely many chosen halfspaces: this is true for the partitions chosen by `c`, and a partition with two nonempty parts comes from finitely many walls only, since all these walls separate two fixed points of `Ḡx̄_0`. The same is true for any other vertex, as two vertices of `𝔼_0` are separated by finitely
many walls. So we have a `Ḡ`-equivariant map from the vertices of `C` to the vertices of `C(𝔼)`. If `ḡ` fixed `c`, it would fix the image of `c`, a contradiction.

So the stabilisers of vertices of `C` are torsion subgroups of the hyperbolic group `Ḡ`, hence finite. As `Ḡ` acts cocompactly on `C`, that is, with finitely many orbits of cells, and with finite stabilisers, the action is proper. So `Ḡ` is virtually special, and (a) is proved.

## 6. Common quotients

Let `G_1,...,G_k` be non-elementary virtually special hyperbolic groups. Let `E_i = E_{G_i}(G_i)`, the largest finite normal subgroup, and `G_i' = G_i/E_i`. A torsion-free finite-index subgroup of `G_i` that is the fundamental group of a compact special cube complex is mapped injectively to a finite-index subgroup of `G_i'`; so `G_i'` is virtually special, hyperbolic, non-elementary, and `E_{G_i'}(G_i') = 1`.

Let `Γ = G_1' * ... * G_k'`. It is hyperbolic, and it acts properly and cocompactly on a CAT(0) cube complex: let `G_i'` act on `X_i`, choose a vertex `y_i ∈ X_i`, and take the tree of spaces for the free product, in which each copy `gX_i` is joined at the vertices `gg'y_i`, `g' ∈ G_i'`, to the vertices `gg'` of a set on which `Γ` acts freely and transitively, by one edge for each `gg' ∈ Γ`.

(6.1) *If `H ≤ G_i'` is infinite, then a finite subgroup `F` of `Γ` that is normalised by `H` is contained in `G_i'`.* Let `F ≠ 1`. `Γ` acts on the Bass–Serre tree of the free product with trivial edge stabilisers, so `F` fixes exactly one vertex. `H` permutes the fixed points of `F`, so it fixes this vertex. But the infinite subgroup `H ≤ G_i'` fixes only the vertex with stabiliser `G_i'`.

So `E_Γ(G_i') = E_{G_i'}(G_i') = 1`. By (a) there is an epimorphism `φ: Γ -> Ḡ` onto a non-elementary virtually special hyperbolic group with `φ(G_i') = Ḡ` for all `i`. The maps `G_i -> G_i' -> Ḡ` are epimorphisms. ∎
