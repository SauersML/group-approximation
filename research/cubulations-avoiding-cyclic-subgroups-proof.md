---
rg: 2
id: cubulations-avoiding-cyclic-subgroups-proof
kind: route
title: "Turn each hyperplane along a sparse random family of far-apart hyperplanes that meets every conjugate of the given elements, and take a component of a level set of the dual weighted height function"
target: cubulations-avoiding-cyclic-subgroups
requires: [sparse-convex-unions-are-quasiconvex]
---

If `G` is finite there is nothing to prove, and if `G` is virtually infinite cyclic it acts properly and cocompactly on a line with finite hyperplane stabilisers. So let `G` be non-elementary.

## 0. Conventions and quoted theorems

`X` is a CAT(0) cube complex with a proper cocompact action of `G`; distances, geodesics, balls are taken in the CAT(0) metric; `X` is proper, finite-dimensional and `δ`-hyperbolic. Hyperplanes and the two closed halfspaces of a hyperplane are convex. After one cubical subdivision no element of `G` maps a hyperplane to itself and exchanges its sides, so we can fix a
`G`-invariant orientation: every hyperplane `w` has open sides `w^+`, `w^-` with `g(w^±) = (gw)^±`. Stabilisers of hyperplanes act cocompactly on them and are quasiconvex in `G`.

Two elementary facts. (α) If a geodesic of `X` has a nondegenerate segment inside a hyperplane `w`, it does not leave `w` (near a point of `w` the space is a product `w × (−ε,ε)`, and the second coordinate is affine on geodesics). So a geodesic line with points in `w^+` and in `w^-` meets `w` in exactly one point. (β) If `z ∈ X` lies on exactly the hyperplanes `w_1,...,w_k`, then these
cross pairwise and a neighbourhood of `z` is a product `(−ε,ε)^k × B` with `w_i = {t_i = 0}` and `B` connected.

- **(A)** Agol, *The virtual Haken conjecture*, Doc. Math. 18 (2013), Theorem 1.1, https://arxiv.org/abs/1204.2810: `G` has a finite-index subgroup `G_s` such that `G_s\X` is a special cube complex. (Corollary 1.2 there: quasiconvex subgroups of `G` are separable.)
- **(HW)** Haglund–Wise, *Special cube complexes*, GAFA 17 (2008), Theorem 7.3 and Corollary 7.4: quasiconvex subgroups of `G_s` are separable in `G_s`. Hence quasiconvex subgroups of `G` are separable in `G`.
- **(M)** Minasyan, *Separable subsets of GFERF negatively curved groups*, J. Algebra 304 (2006), Theorem 1.1: if every quasiconvex subgroup of a hyperbolic group `G` is separable, then every product `Q_1Q_2...Q_n` of quasiconvex subgroups is closed in the profinite topology of `G`.
- **(Sa)** Sageev's dual cube complex, in the form of G. C. Hruska and D. T. Wise, *Finiteness properties of cubulated groups*, Compositio Math. 150 (2014), https://arxiv.org/abs/1209.1074, Theorem 7.1: "Let `H_1,...,H_k` be quasiconvex subgroups of a word-hyperbolic group `G`. Choose an `H_i`-wall for each `i`. Then `G` acts cocompactly on the associated dual cube complex." (Walls: Definition 2.10 and Remark 2.12 there; the complex: Construction 3.2. For
one subgroup this is Sageev, *Codimension-1 subgroups and splittings of groups*, J. Algebra 189 (1997), Theorem 3.1.) In our notation: Let `S_1,...,S_k` be quasiconvex subgroups of the
hyperbolic group `G` and `A_a ⊂ G` subsets with `S_aA_a = A_a` such that the coboundary of `A_a` in a Cayley graph of `G` is finite modulo `S_a`, and neither `A_a` nor `G − A_a` is contained in a finite neighbourhood of `S_a`. Then `G` acts cocompactly on the CAT(0) cube complex `C` dual to the partitions (*walls*) `{gA_a, G − gA_a}`. The hyperplanes of `C` correspond to the walls, equivariantly. A vertex of `C` is
a choice of one side of every wall, any two chosen sides intersecting, such that each `g ∈ G` lies in all but finitely many of the chosen sides.

By (M), for quasiconvex `P, Q ≤ G` and `g ∈ G` the set `PgQ = g(g^{-1}Pg)Q` is closed. We use this as follows.

**(S)** If `P_1g_1Q_1,...,P_ng_nQ_n` are finitely many such sets, none of which contains `1`, then some finite-index normal subgroup of `G` is disjoint from all of them.

**Plan.** For any two different points `p, q ∈ ∂G` we construct in Sections 1–7 a quasiconvex subgroup `S` and an `S`-invariant partition of `G` that separates `p` from `q`, such that

- (0.1) `S` contains no `gc_i^kg^{-1}` with `k ≠ 0`, `g ∈ G`.

In Section 8 finitely many of these partitions are used in (Sa). Fix `p ≠ q`.

## 1. The hyperplanes u and v_i

Let `γ` be a geodesic line from `q` to `p`. Two far apart points of `γ` are separated by a hyperplane `u`; by (α) `γ ∩ u` is one point `o`. If `p ∈ Λu`, then, `u` being closed and convex, the ray of `γ` from `o` to `p` would be in `u`; so `p ∉ Λu`, and likewise `q ∉ Λu`. Parametrise `γ` with `γ(0) = o`, `γ(+∞) = p`. As `p, q ∉ Λu`, the distance `d(γ(t),u)` tends to
infinity for `t → ±∞`.

Let `ℓ_i` be an axis of `c_i` in `X`. In the same way there is a hyperplane `v_i` that meets `ℓ_i` in exactly one point. Then `c_i^kv_i ≠ v_i` for `k ≠ 0`, because `c_i^k` moves this point along `ℓ_i`. Replacing `c_i` by `c_i^{-1}` if necessary, assume that `ℓ_i`, directed so that `c_i` translates forwards, crosses `v_i` from `v_i^-` to `v_i^+`. Then for all `x ∈ G`, `k ∈ Z` the line `xℓ_i`, with
the transported direction, crosses `xc_i^kv_i` from the negative to the positive side. Let `V_i = Stab_G(v_i)`.

## 2. The subgroup G_0 and the homomorphisms φ_i

`⟨c_i⟩` is cocompact on `ℓ_i` and `V_i` on `v_i`, so `{g : gv_i ∩ ℓ_i ≠ ∅}` is a finite union of sets `⟨c_i⟩gV_i`, and `{g : gv_i ∩ v_i ≠ ∅}` is a finite union of sets `V_igV_i`. Those that contain `1` are `⟨c_i⟩V_i` and `V_i`. By (S) there is a finite-index normal subgroup `G_0` of `G` such that for all `h ∈ G_0` and all `i`

- (2.1) if `hv_i ∩ ℓ_i ≠ ∅`, then `hv_i = c_i^kv_i` for some `k`;
- (2.2) if `hv_i ∩ v_i ≠ ∅`, then `hv_i = v_i`.

For a `G_0`-orbit of oriented hyperplanes, counting crossings with sign defines a homomorphism to `Z`. Precisely, let `F_i(y) = Σ_{w ∈ G_0v_i} (1[y ∈ w^+] − 1[o' ∈ w^+])` for `y` outside these hyperplanes, `o'` a base point; the sum is finite, `F_i(hy) − F_i(hy') = F_i(y) − F_i(y')` for `h ∈ G_0`, so `φ_i(h) = F_i(hy) − F_i(y)` does not depend on `y` and is a homomorphism `φ_i: G_0 → Z`.

- (2.3) `φ_i = 0` on `V_i ∩ G_0`. Take `y ∈ v_i^+` very close to `v_i`. For `h ∈ V_i ∩ G_0` the points `y`, `hy` can be joined by a path in `v_i^+` close to `v_i`, and by (2.2) this path meets no member of `G_0v_i`.
- (2.4) If `k > 0` and `c_i^k ∈ G_0`, then `φ_i(c_i^k) > 0`. Take `y ∈ ℓ_i`. By (2.1) and Section 1 the segment from `y` to `c_i^ky` crosses only hyperplanes `c_i^jv_i`, all in the positive direction, and it crosses at least one member of `{c_i^{kj}v_i : j ∈ Z} ⊂ G_0v_i`.

Let `k_i > 0` be least with `c_i^{k_i} ∈ G_0`, `e_i = φ_i(c_i^{k_i}) ≥ 1`, `e = max e_i`, `s = [G:G_0]`.

For `N ∈ N` let `H_N = {h ∈ G_0 : φ_i(g^{-1}hg) ∈ NZ for all g ∈ G and all i}`. It is normal in `G`. For fixed `i` the homomorphism `h ↦ φ_i(g^{-1}hg)` depends only on `gG_0`, so `H_N` is the kernel of a homomorphism from `G_0` to `(Z/N)^{sl}`, and

- (2.5) `[G_0 : H_N] ≤ N^{sl}`.
- (2.6) Let `H ≤ H_N` be normal in `G`, `x ∈ G`. The hyperplanes `xc_i^{jk_i}v_i`, `0 ≤ j < N/e_i`, lie in pairwise different `H`-orbits. Indeed, if `xc_i^{jk_i}v_i = hxc_i^{j'k_i}v_i` with `h ∈ H`, put `h' = x^{-1}hx ∈ H`; then `c_i^{-jk_i}h'c_i^{j'k_i} ∈ V_i ∩ G_0`, and (2.3) gives `(j' − j)e_i + φ_i(h') = 0`. So `N` divides `(j'−j)e_i`, whose absolute value is less
than `N`; hence `j = j'`.

## 3. The constants, in the order of their choice

1. `M = 2sl` and `m = (M+1)2^M`.
2. `r = r(m,δ)` and `K = K(m,δ)` from `sparse-convex-unions-are-quasiconvex`. Let `r' = r + diam(cube)`, so that every ball of radius `r` lies in a ball of radius `r'` around a vertex. Let `κ` be the maximal number of hyperplanes that meet a ball of radius `r'` around a vertex.
3. `T_1 > 0` with `d(γ(t),u) > K+1` for `t = ±T_1`. Put `R_0 = T_1 + K + 2`. Let `κ_0` be the number of hyperplanes that meet the ball `B(o,R_0)`.
4. A finite-index normal subgroup `G_r ≤ G_0` of `G` such that for `h ∈ G_r`: if `hv_i ≠ v_i`, then `d(v_i,hv_i) > 2r'`; and if `hu ≠ u`, then `d(u,hu) > 2max(r',R_0)`. It exists by (S): `{g : d(u,gu) ≤ C}` is a finite union of double cosets of `Stab_G(u)`, and similarly for `v_i`.
5. `N`, large, to be chosen in Section 4. Put `H = G_r ∩ H_N`; it is normal in `G`, and `[G:H] ≤ [G:G_r]N^{sl}`.

By normality, 4 holds for all translates: if `w ∈ Gv_i`, `h ∈ H`, `hw ≠ w`, then `d(w,hw) > 2r'`.

## 4. A sparse family of hyperplanes that cuts all conjugates

Let `W = ∪_i Gv_i`. It is a union of finitely many `H`-orbits.

**Claim.** If `N` is large enough, there is an `H`-invariant subset `W_0 ⊂ W` such that

- (4.1) every ball of radius `r` meets at most `M` members of `W_0`;
- (4.2) for all `x ∈ G` and all `i` there is `j` with `xc_i^{jk_i}v_i ∈ W_0`;
- (4.3) no member of `W_0` meets `B(o,R_0)`.

*Proof.* Choose each `H`-orbit in `W` that has no member meeting `B(o,R_0)` independently with probability `P = N^{-1/2}`; let `W_0` be the union of the chosen orbits. (4.3) holds.

(4.1) It suffices to consider balls of radius `r'` around vertices `y`, and only one `y` from each `H`-orbit, that is, at most `a·[G:H]` vertices, `a` the number of `G`-orbits of vertices. Different members of `W` that meet one such ball lie in different `H`-orbits, by the last line of Section 3, so they are chosen independently. The probability that more than `M` of them are chosen is at most `κ^{M+1}P^{M+1}`. The sum over the `y` is
at most `a[G:G_r]κ^{M+1} · N^{sl − (2sl+1)/2} = O(N^{-1/2})`.

(4.2) The condition for `(x,i)` depends only on `i` and `Hx`. By (2.6) the hyperplanes `xc_i^{jk_i}v_i`, `0 ≤ j < N/e_i`, lie in different orbits, and at most `κ_0` of these orbits have members that meet `B(o,R_0)`. So the probability that none is chosen is at most `(1−P)^{N/e − κ_0} ≤ exp(−N^{-1/2}(N/e − κ_0))`. The number of conditions is at most `l[G:G_r]N^{sl}`. So the sum of these probabilities tends to 0.

For large `N` the sum of all probabilities is less than 1. ∎

Fix such `N` and `W_0`. Let `𝓗 = Hu ∪ W_0`. The orbit `Hu` is not in `W_0`, as `u` meets `B(o,R_0)`. By item 4 of Section 3 at most one member of `Hu` meets a given ball of radius `r'`, and `u` is the only member of `Hu` that meets `B(o,R_0)`. So

- (4.4) every ball of radius `r` meets at most `M+1` members of `𝓗`, and `u` is the only member of `𝓗` that meets `B(o,R_0)`.

## 5. Weights

Let `O_1,...,O_b` be the `H`-orbits in `𝓗`. As in Section 2 each gives a homomorphism `ψ_a: H → Z` by counting crossings with members of `O_a` with sign. Let `K_0 > 0` be such that `c_i^{K_0} ∈ H` for all `i`; then `xc_i^{K_0}x^{-1} ∈ H` for `x ∈ G`.

(5.1) *For all `x ∈ G` and `i` some `ψ_a(xc_i^{K_0}x^{-1})` is not 0.* By (4.2) some `w = xc_i^nv_i` lies in `W_0`; let `O_a = Hw`. Suppose `hw` crosses `xℓ_i`, `h ∈ H`. Put `h' = c_i^{-n}x^{-1}hxc_i^n ∈ H ≤ G_0`. Then `h'v_i` crosses `c_i^{-n}ℓ_i = ℓ_i`, so by (2.1) `h'v_i = c_i^{n'}v_i` and `hw = xc_i^{n+n'}v_i`. So all members of `O_a` that cross `xℓ_i` are crossed in the positive direction, and among them are the translates of
`w` under powers of `xc_i^{K_0}x^{-1} ∈ H`. So `ψ_a(xc_i^{K_0}x^{-1}) > 0`.

The vector `(ψ_a(xc_i^{K_0}x^{-1}))_a` depends only on `i` and `Hx`, so there are finitely many such vectors, and none is 0. Hence there are positive integers `n_1,...,n_b` such that for `ψ = Σ_a n_aψ_a: H → Z`

- (5.2) `ψ(xc_i^{K_0}x^{-1}) ≠ 0` for all `x ∈ G` and all `i`.

For `w ∈ O_a` put `n_w = n_a`. For `y ∉ ∪𝓗` let `F(y) = Σ_{w ∈ 𝓗} n_w(1[y ∈ w^+] − 1[o' ∈ w^+])`, a finite sum. `F` is constant on the components of `X − ∪𝓗`, it increases by `n_w` when `w` is crossed from `w^-` to `w^+`, and `F(hy) = F(y) + ψ(h)` for `h ∈ H`.

## 6. The surface Σ

`B(o,R_0) − u` has two parts, in `u^-` and `u^+`; by (4.4) `F` has constant values `t_0` and `t_0 + n_u` on them. Let `t = t_0 + n_u`. For an integer `t'` let `P_{t'}` be the closure of `{F ≥ t'}`. Let `Σ` be the component of the topological boundary `∂P_t` that contains the connected set `u ∩ B(o,R_0)`.

For `w ∈ 𝓗` consider the components of `w − ∪(𝓗 − {w})`. Such a component is the set of points of `w` which lie on given sides of the other members of `𝓗`, so it is convex. Its closure, also convex, is called a *face*. The faces form a locally finite family.

(6.1) *Each `∂P_{t'}` is a union of faces, and so is `Σ`.* Let `z ∈ ∂P_{t'}`. By (β), applied to the members `w_1,...,w_k` of `𝓗` through `z` (the other hyperplanes through `z` are ignored), near `z` the set `X − ∪𝓗` consists of `2^k` orthants. `F` is constant on each; it is `≥ t'` on some and `< t'` on others. Changing one sign at a time we find two orthants that differ only in the sign of one `t_i` and
have `F ≥ t'` on one and `F < t'` on the other. The common wall of the two orthants is contained in one component `f` of `w_i − ∪(𝓗 − {w_i})`, whose closure contains `z`. `F` is constant along `f` on each side of `f`. So the whole face `f̄` is contained in `∂P_{t'}`. A face is connected, so it lies in one component of `∂P_{t'}`.

(6.2) *Every ball `B` of radius `r` meets at most `m` faces.* By (4.4) `B` meets at most `M+1` members of `𝓗`. Let `w` be one of them, and let `f̄_1 ≠ f̄_2` be faces in `w` that meet `B` in `z_1`, `z_2`. Then some `w' ∈ 𝓗 − {w}` has `f_1`, `f_2` on different sides, so `z_1`, `z_2` lie in different closed halfspaces of `w'`, and the geodesic `[z_1,z_2] ⊂ B` meets `w'`. So the faces in `w` that meet `B` are determined by
their sides with respect to the at most `M` other members of `𝓗` that meet `B`. This gives at most `(M+1)2^M = m` faces.

By (6.1), (6.2) and `sparse-convex-unions-are-quasiconvex`, applied to the faces in `Σ`:

- (6.3) `Σ` is `K`-quasiconvex.

By (4.4), `∂P_t ∩ B(o,R_0) = u ∩ B(o,R_0)`, so

- (6.4) `Σ ∩ B(o,R_0) = u ∩ B(o,R_0)`.

**The subgroup.** Let `S = {h ∈ H : hΣ = Σ, ψ(h) = 0}`.

(6.5) *`S` acts cocompactly on `Σ`.* The group `H` acts on the set `𝒮` of pairs `(Σ',t')`, `t' ∈ Z`, `Σ'` a component of `∂P_{t'}`, by `h(Σ',t') = (hΣ',t'+ψ(h))`. A compact set `D` meets finitely many faces, and a face contained in `w` lies in `∂P_{t'}` for exactly `n_w` values of `t'`, and then in one component. So `D` meets `Σ'` for only finitely many pairs in `𝒮`. Take `D` compact with `HD = X`. For `z ∈ Σ` there
is `h ∈ H` with `h^{-1}z ∈ D`, and then `h^{-1}(Σ,t)` is one of the finitely many pairs whose `Σ'` meets `D`. Choose for each pair `(Σ',t')` of these that lies in the orbit of `(Σ,t)` one `h_a` with `h_a^{-1}(Σ,t) = (Σ',t')`. Then `h ∈ Sh_a` for some `a`, so `z ∈ S(∪_a h_aD)`. As `S` is the stabiliser of `(Σ,t)`, (6.5) follows.

So `S` is quasiconvex in `G` and `ΛS = ΛΣ`.

(6.6) *`S` contains no `xc_i^kx^{-1}` with `k ≠ 0`.* Otherwise `ψ(xc_i^kx^{-1}) = 0`, so `0 = K_0ψ(xc_i^kx^{-1}) = ψ(xc_i^{kK_0}x^{-1}) = kψ(xc_i^{K_0}x^{-1})`, against (5.2). This is (0.1).

## 7. Σ separates p from q

(7.1) *`γ ∩ Σ = {o}`, and `p, q ∉ ΛΣ`.* Let `z = γ(t) ∈ Σ` with `t > 0`. If `t ≤ T_1`, then `z ∈ B(o,R_0)`, so `z ∈ u ∩ γ = {o}` by (6.4), a contradiction. If `t > T_1`, then `γ(T_1) ∈ [o,z]`, so by (6.3) there is `z' ∈ Σ` with `d(z',γ(T_1)) ≤ K`. Then `z' ∈ B(o,R_0)`, so `z' ∈ u` by (6.4), and `d(γ(T_1),u) ≤ K`, against the choice of `T_1`. If `p ∈ ΛΣ`, there are `z_n ∈ Σ` converging to `p`; the segments `[o,z_n]` converge to the ray from
`o` to `p`, so for some `n` a point of `[o,z_n]` is within 1 of `γ(T_1)`, and a point `z' ∈ Σ` is within `K+1` of `γ(T_1)`; this leads to the same contradiction. The same arguments apply for `t < 0` and `q`.

(7.2) *There is a locally constant function `χ: X − Σ → {0,1}` that is different on the two parts of `B(o,R_0) − u`.* `Σ` is a component of the locally finite union of faces `∂P_t`, so it has an open connected neighbourhood `U` that is disjoint from `∂P_t − Σ`. Let `g: U − Σ → {0,1}` be the indicator function of `P_t`; it is locally constant. By the Mayer–Vietoris sequence of the open cover `X = U ∪ (X − Σ)`,

`H^0(U;Z) ⊕ H^0(X−Σ;Z) → H^0(U−Σ;Z) → H^1(X;Z) = 0,`

`g = g_1 + g_2` with `g_1` locally constant on `U`, hence constant, and `g_2` locally constant on `X − Σ`. Put `χ = g_2 + g_1`. It agrees with `g` on `U − Σ`. Every component of `X − Σ` meets `U`, as `X` is connected, so `χ` has values in `{0,1}`. On the two parts of `B(o,R_0) − u` near `o` the values of `g` are different. (These parts are connected and disjoint from `Σ`.)

By (7.1) and (7.2) `χ` is constant on `γ((0,∞))` and on `γ((−∞,0))`, with different values.

(7.3) *`p` and `q` lie in different components of `∂G − ΛS`.* For `ξ ∈ ∂X − ΛΣ` and a ray from `o` to `ξ` the distance to `Σ` tends to infinity along the ray (otherwise, by (6.3), the ray would stay in a bounded neighbourhood of `Σ` and `ξ ∈ ΛΣ`). So `χ` is eventually constant on the ray; let `χ(ξ)` be this value. *`χ` is locally constant on `∂X − ΛΣ`.* Let `ξ_n → ξ`, `ξ ∉ ΛΣ`, let `ρ, ρ_n` be the rays from
`o` to `ξ`, `ξ_n`. Take `T_2` with `d(ρ(T_2),Σ) > K+1` and `χ(ρ(t)) = χ(ξ)` for `t ≥ T_2`. For large `n`, `d(ρ_n(T_2),ρ(T_2)) < 1`, so `χ(ρ_n(T_2)) = χ(ξ)`. If `ρ_n(t) ∈ Σ` for some `t ≥ T_2`, then `ρ_n(T_2) ∈ [o,ρ_n(t)]` is within `K` of `Σ`, against `d(ρ(T_2),Σ) > K+1`. So `χ(ξ_n) = χ(ξ)`. Hence `{χ = 0}` and `{χ = 1}` are disjoint open sets that cover `∂G − ΛS`; `p` is in one of them and `q` in the other.

(7.4) *`χ` is `S`-invariant*, on `X − Σ` and on `∂G − ΛS`. Let `h ∈ S`. As `ψ(h) = 0`, `h` maps `{F ≥ t}` to itself, so `hP_t = P_t`, and `hΣ = Σ`. So `χ ∘ h` and `χ` both agree with the indicator function of `P_t` on `(U ∩ h^{-1}U) − Σ`. Every component of `X − Σ` meets the neighbourhood `U ∩ h^{-1}U` of `Σ`. Hence `χ ∘ h = χ` on `X − Σ`. By the argument for (7.3), `χ(x) = χ(ξ)` for all `x ∈ X` that are close to `ξ ∈ ∂X − ΛΣ`. So the statement for `∂G − ΛS` follows.

## 8. The cube complex

Fix a vertex `y_0` of `X`; no hyperplane contains a vertex, so `Gy_0 ∩ Σ = ∅` for all `Σ` as above. For the pair `(p,q)` let `A = {g ∈ G : χ(gy_0) = 1}`.

(8.1) *`S` and `A` are as in (Sa).* `SA = A` by (7.4). If `g ∈ A`, `ga ∉ A` for a generator `a`, then `[gy_0,gay_0]` meets `Σ`, so `gy_0` is at bounded distance from `Σ`; by (6.5) there are only finitely many such edges modulo `S`. By (7.1) the points `γ(t)`, `|t|` large, are far from `Σ`, and `χ` has different values for `t > 0` and `t < 0`; so `A` and `G − A` both contain elements arbitrarily far from `S`.

(8.2) *The stabiliser of the partition `{A, G−A}` contains `S` as a subgroup of finite index.* It permutes the edges of the coboundary of `A`, a nonempty set that is finite modulo `S`, and `G` acts on the edges of its Cayley graph with finite stabilisers.

*Finitely many partitions.* Let `Θ` be the space of triples of different points of `∂G`; `G` acts cocompactly on it, as `G` is hyperbolic. For a pair `(p,q)` with `S, χ` as constructed let `Θ_{(p,q)}` be the set of all `(p',q',w) ∈ Θ` with `p', q' ∉ ΛS`, `χ(p') = χ(p)`, `χ(q') = χ(q)`. It is open by (7.3) and contains all `(p,q,w)`. So the sets `GΘ_{(p,q)}` are an open cover of `Θ`, and finitely many of them suffice. Let
`(S_a,Σ_a,χ_a,A_a)`, `1 ≤ a ≤ k`, be the corresponding data. As `∂G` has more than two points, we have: *for any two different points `p', q'` of `∂G` there are `a` and `g ∈ G` with `p', q' ∉ gΛS_a` and `χ_a(g^{-1}p') ≠ χ_a(g^{-1}q')`.*

By (Sa) `G` acts cocompactly on the dual cube complex `X'` of the walls `{gA_a, G − gA_a}`.

(8.3) *The action is proper.* As it is cocompact it is enough that vertex stabilisers are finite, and since every infinite subgroup of a hyperbolic group contains an element of infinite order, it is enough that no `g` of infinite order fixes a vertex. Let `g^{±∞}` be the fixed points of `g` in `∂G`. After conjugation of `g` and possibly exchange of `g` and `g^{-1}` there is `a` with `g^{±∞} ∉ ΛΣ_a`, `χ_a(g^{+∞}) = 1`, `χ_a(g^{-∞}) = 0`. Write
`Σ, χ, A` for `Σ_a, χ_a, A_a`. The set `Σ ∪ ΛΣ` is compact in `X ∪ ∂X` and does not contain `g^{-∞}`, so for large `n` the set `g^nΣ` lies in a small neighbourhood of `g^{+∞}` in `X ∪ ∂X`; by (7.4) such a neighbourhood can be chosen in `{χ = 1}`. Let `B = {χ = 0} ∪ Σ`. It is connected, as `Σ` is connected and the closure of every component of `X − Σ` meets `Σ`. It is disjoint from `g^nΣ`. So `χ ∘ g^{-n}` is
constant on `B`. It is 0 near `g^{-∞}`, and `B` contains points near `g^{-∞}`. So `χ ∘ g^{-n} = 0` on `B`, that is `g^nA ⊂ A`. Likewise `g^{kn}A ⊂ A` for `k ≥ 1`, so the sets `g^{kn}A`, `k ∈ Z`, decrease with `k`. For every `f ∈ G` we have `f ∈ g^{kn}A` for `k` very negative and `f ∉ g^{kn}A` for `k` very large, because `g^{-kn}fy_0` converges to `g^{+∞}`, respectively `g^{-∞}`. In particular these walls are pairwise different. If `g` fixed
a vertex of `X'`, then this vertex would choose `g^{kn}A` for all `k`, or `G − g^{kn}A` for all `k`. In the first case `1` would fail to be in infinitely many of the chosen sides (`k` large), in the second case also (`k` very negative). This contradicts the description of vertices.

(8.4) *Hyperplane stabilisers.* The stabiliser of a hyperplane of `X'` is the stabiliser of a wall `{gA_a, G − gA_a}`. By (8.2) it contains `gS_ag^{-1}` as a subgroup of finite index. If it contained `xc_i^kx^{-1}` with `k ≠ 0`, then `gS_ag^{-1}` would contain `xc_i^{k'}x^{-1}` for some multiple `k' ≠ 0` of `k`, against (0.1). This proves the theorem. ∎
