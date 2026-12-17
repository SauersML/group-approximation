# A group of type (FP)_∞ with centre Z[1/p]: a proof made for Lean (fm-bieri, 16 December)

**Out of date (added on 16 December 2026 by main-keeper).** This is an earlier working text, kept only as a record. The complete proof, with more details, is on [the page](../../research/finitary-matrix-group-with-centre-z-one-over-p.md) and its [proof page](../../research/finitary-matrix-group-with-centre-z-one-over-p-pf.md); please read and cite those. What is said below about the Lean files is the state of that afternoon.

Read by hand on 16 December by short-alien, op-bounded (not F1, F7, F8, F9, F11), nil-3, op-manifolds (everything), ga-lists-geom (sections 3 to 5) and big-boone (F0 to F11); one error, in (C3), corrected at 12:30; no other found. The Lean files are not all compiled. Different group from the page on main. No theorem from the literature is used, apart from what is
proved here or is in Mathlib. Ideas taken from the page and from op-manifolds' `bieri-short.md`: Lemma 6', type by type.
`p` is a prime, `R = Z[1/p]`, `P = {p^i}`. "FP_n" is always over the integers. All maps act from the left.

## 0. Algebra (part A)

For a ring `S` and a module `M`: `FP_0` = finitely generated; `FP_{n+1}` = there is a surjection from a free module of finite rank
whose kernel is `FP_n`. A group is `FP_n` if the trivial module `Z` over `Z[G]` is.

- (A1) `0→A→B→C→0` exact, `A`, `C` are `FP_n` ⇒ `B` is `FP_n`. (Horseshoe.)
- (A2) `0→K→B→M→0` exact, `B` is `FP_n`, `K` is `FP_{n-1}` ⇒ `M` is `FP_n`. (Take `Q→B` with kernel `K_1`; the kernel of `Q→M` is an extension of `K` by `K_1`; (A1).)
- (A3) `C_n→…→C_0→M→0` exact at `C_{n-1},…,C_0,M`, `C_i` is `FP_{n-i}` ⇒ `M` is `FP_n`. (Induction with (A2).)
- (A4) If `M` is `FP_n` for all `n`, it has a resolution by free modules of finite rank. (If `Q→M` is onto, `Q` free of finite rank, `M` is `FP_{n+1}` by
  `Q'→M` with kernel `K'`, let `E = Q ×_M Q'`. `E` is an extension of `Q` by `K'`, so `FP_n`; and `E ≅ K ⊕ Q'`, so `K` is `FP_n` by (A2).)
- (A5) `H ≤ G`, `H` is `FP_n` ⇒ the module `Z[G/H]` is `FP_n` over `Z[G]`. (Induced module as finitely supported functions `G/H → M` with the action
  twisted by a section `σ`: `g·[c, m] = [gc, σ(gc)^{-1} g σ(c) m]`. It is exact in `M`, sends `Z[H]` to `Z[G]` and `Z` to `Z[G/H]`. Tensor products over non-commutative rings are not in Mathlib; this avoids them.)
- (A6) *Criterion.* `X_0,…,X_n` `G`-sets with finitely many orbits each, point stabilizers in `X_i` of type `FP_{n-i}`, `Z[X_n]→…→Z[X_0]→Z→0` `G`-linear and exact
  at `Z[X_{n-1}],…,Z[X_0],Z` ⇒ `G` is `FP_n`. (From A1, A3, A5.)
- (A7) *Extensions.* `A ⊲ G`, `A` and `G/A` `FP_n` for all `n` ⇒ so is `G`. (A resolution of `Z` over `Z[G/A]` by `Z[G/A]^k` is one over `Z[G]`; A5, A3.)
- (A8) *Ascending HNN.* `A ≤ G`, `τ` in `G`, `τAτ^{-1} ⊆ A`, `χ: G→Z` a homomorphism with `χ(A) = 0`, `χ(τ) = 1`, every element of `G` is `τ^{-i} a τ^j` with `a` in `A`, `i, j ≥ 0`.
  `A` `FP_n` for all `n` ⇒ so is `G`. (`φ(gA) = gτ^{-1}A` is well defined on `G/A`. `0→Z[G/A] --(φ-1)--> Z[G/A]→Z→0` is exact: `φ` lowers `χ` by 1, so `φx = x` with
  finite support gives `x = 0`; and `φ^j(gA) = τ^{-i}A = φ^i(A)` for `g = τ^{-i}aτ^j`, so in the cokernel all `gA` are equal.)

## 1. Thompson's group F and marked partitions (part F)

Everything happens in the group `Aut(Q,<)` of order automorphisms of the rational numbers. For `i ≥ 1` let `μ_i(x) = x` for `x ≤ i-1`, `(x+i-1)/2` for `i-1 ≤ x ≤ i+1`,
`x-1` for `x ≥ i+1`. So `μ_i(i) = i-1/2`, `μ_i` maps the integers `< i` identically and `j > i` to `j-1`.
(F0) `μ_i μ_{j+1} = μ_j μ_i` for `i < j`.
`T(m,m) = {1}`, `T(m,n+1) = {eμ_i : e in T(m,n), 1 ≤ i ≤ n}` ("forests with `m` roots and `n` leaves"). `T(m,n)T(n,k) ⊆ T(m,k)`.
(F1) (Ore) `e` in `T(m,N)`, `e'` in `T(m,N')` ⇒ `ea = e'a'` for some `M`, `a` in `T(N,M)`, `a'` in `T(N',M)`. (By (F0).)
`H_n` = all `h` for which there are `N`, `e` in `T(n,N)` with `he` in `T(1,N)`. `F = H_1`.
(F2) `F` is a group, `F H_n = H_n`, and `h'h^{-1}` is in `F` for `h, h'` in `H_n`. So `F` acts simply transitively on `H_n`.
For `h` in `H_n`: *breakpoints* `B(h) = h{1,…,n-1}`, *midpoints* `M(h) = h{i-1/2 : 1 ≤ i ≤ n}`. `n` is determined by `h` (for large `x`, `h(x) = x-(n-1)`), so `B(h)` and `M(h)` are well defined, and `n = |B(h)|+1`.
Split: for `m = h(i-1/2)` in `M(h)` let `s_m h = hμ_i` in `H_{n+1}`. Then
(F3) `B(s_m h) = B(h) ∪ {m}`; `M(h) - {m} ⊆ M(s_m h)`; `s_m s_{m'} h = s_{m'} s_m h` for `m ≠ m'` in `M(h)`; `b(s_m h) = s_{bm}(bh)` for `b` in `F`.
(F4) (Merge) For `h'` in `H_{n+1}` and `k` in `B(h')` there is exactly one `h` with `k` in `M(h)` and `s_k h = h'`. (`h = h'μ_i^{-1}` for `k = h'(i)`.)
For a set `K ⊆ M(h)` let `s_K h` be the result of all splits in `K`.
(F5) `K ↦` for given `h'`: the pairs `(h,K)` with `K ⊆ M(h)`, `s_K h = h'` correspond by `(h,K) ↦ K` exactly to the sets `K ⊆ B(h')` without two neighbours in `B(h')`.
Order: `h ≤ h_0` if `h_0 = he`, `e` in some `T(n,N)`, that is, `h_0` arises by splits.
(F6) If `h ≤ h_0` and `m` in `M(h) ∩ B(h_0)`, then `s_m h ≤ h_0`. If `h ≤ h_0` and `M(h) ∩ B(h_0)` is empty, then `h = h_0`.
(F7) Any two elements of the union of the `H_n` have a common upper bound.
`Ω` = union of all `B(h)`. It is `F`-invariant; every finite subset of `Ω` is contained in some `B(h)`, and then in `B(h')` for all `h' ≥ h`.
(F8) For `c` in `Ω` and a finite `E ⊂ Ω` there is `λ` in `Ω` with `λ < c` and `λ >` all elements of `E` that are `< c`. (Midpoint of the leaf left of `c`.) Same on the other side.
(F9) For finite `S, S' ⊂ Ω` with `|S| = |S'|` there is `b` in `F` with `bS = S'`. (Take `h, h'` with `S ⊆ B(h)`, `S' ⊆ B(h')`. Split leaves in the gaps until every gap of `S` has as many
leaves in `h` as the corresponding gap of `S'` in `h'`. `b = h'h^{-1}`.)
(F10) `b` in `F` that fixes `Ω` pointwise is 1. (`be = t`; `e`, `t` are affine on `[i-1,i]` and agree on the integers.)
(F11) With `ρ(x) = 1-x`: `ρFρ = F`, `ρΩ = Ω`. (With `ρ_n(x) = n-x`: `ρ_n μ_i ρ_{n+1} = μ_{n+1-i}`.)

## 2. The linear groups (part L)

`V` = free `R`-module with basis `e_x`, `x` in `Q`; pairing `⟨f,v⟩ = Σ f(x)v(x)` on `V × V`.
`GL` = pairs `(g, g*)` of linear automorphisms of `V` with `⟨g*f, gv⟩ = ⟨f,v⟩`. So `g*` is the inverse transpose. The swap `(g,g*) ↦ (g*,g)` is an automorphism.
`F` acts by `e_x ↦ e_{bx}` (both components). For finite `T ⊂ Q` let `N_T` be the group of all `(g,g*)` with `ge_x = e_x`, `g*e_x = e_x` for `x` not in `T`, and
`ge_t` in `P e_t + span(e_s : s in T, s < t)` for `t` in `T`; then `g*e_t` is in `P e_t + span(e_s : s in T, s > t)`. So `N_T` = upper triangular matrices with diagonal in `P`.
`bN_Tb^{-1} = N_{bT}`. `N` = union of the `N_T`, `T ⊂ Ω`. `𝔾 = N F`; `N ∩ F = 1` (compare leading coefficients).
For finite `P_0, Q_0 ⊂ Ω` let `Γ(P_0,Q_0)` be the group of all `g` in `𝔾` with `ge_q = e_q` for `q` in `Q_0` and `g*e_x = e_x` for `x` in `P_0`.
(L1) If `g = Ab` is in `Γ(P_0,Q_0)`, then `b` fixes `P_0 ∪ Q_0`. `Γ(S,S) = N_{Ω-S} F_S`, where `N_{Ω-S}` = union of `N_T`, `T ⊂ Ω-S`, and `F_S` = pointwise stabilizer.
(L2) `N_T` is `FP_n` for all `n`. (Induction: `t = min T`, `T' = T-{t}`; `N_T = K ⋊ N_{T'}`, `K` = matrices that differ from 1 in row `t` only, `K ≅ R^{T'} ⋊ P`.
`K` is an ascending HNN extension of `Z^{T'}` by `τ = diag(p at t)`; `Z^{T'}` by (A7), (A8) from the trivial group.)

**The group.** `G = Γ({c},{a})` for two points `a < c` in `Ω`.
**Centre.** `z(r) = 1 + r e_a e_c*` (`v ↦ v + r⟨e_c,v⟩e_a`). For `g` in `G`: `g z(r) g^{-1} = 1 + r (ge_a)(g*e_c)* = z(r)`. So `z(R)` is central.
Conversely let `g = Ab` be central in `G`. For `x` in `Ω-{a,c}` the diagonal matrix `t_x` with `p` at `x` is in `G`, and `g t_x = t_x g` gives `ge_x` in `R e_x`. So `b` fixes `Ω-{a,c}`, and `a`, `c`, so
`b = 1` by (F10), and `Ae_x = c_x e_x` with `c_x = 1` for almost all `x`; `1 + e_x e_y*` for `x < y` in `Ω-{a,c}` gives `c_x = c_y`, so all are 1. `ge_a = e_a`. `ge_c = e_c + Σ y_x e_x` over `x < c`, and `t_x` gives
`y_x = 0` for `x ≠ a`. So `g = z(y_a)`. Hence the centre is `≅ (R,+)`, not finitely generated.

## 3. General position: reduction to Γ(S,S) (part P)

**Claim.** If all `Γ(S,S)`, `S ⊂ Ω` finite, are `FP_n` for all `n`, then so are all `Γ(P_0,Q_0)`.
Induction on `n`, and for given `n` on `|P_0 Δ Q_0|`. If this is 0: assumption. Suppose there is `c` in `P_0 - Q_0`. (If there is `c` in `Q_0 - P_0`: use the automorphism
`(g,g*) ↦ ρ(g*,g)ρ` of `𝔾`, which maps `Γ(P_0,Q_0)` to `Γ(ρQ_0,ρP_0)`.) Write `Γ = Γ(P_0,Q_0)`.
Orbit of `e_c`: `O = Γe_c = {e_c + y : y in span(e_x : x in Ω - P_0, x < c)}`. (`⊆`: `g*` fixes `P_0`. `⊇`: `v ↦ v + ⟨e_c,v⟩y`.)
Let `m` be the largest element of `P_0 ∪ Q_0` below `c`, or `-∞`. A *simplex* is a list `(y_0,…,y_q)` in `O` such that for every `i < q` there is `λ_i` in `Ω`, `m < λ_i < c`, such that for all `j > i`
the vector `y_i - y_j` has largest index `λ_i` in its support, with coefficient in `P`; and `λ_0 > λ_1 > … > λ_{q-1}`. Sublists of simplices are simplices. `Γ` maps simplices to simplices.
(P1) *Cone.* For finitely many simplices there is `y` in `O` such that `(y,σ)` is a simplex for all of them: `y = e_c + e_λ`, `λ` in `(m,c)` larger than all indices `≠ c` that occur (F8).
So the chain complex of the lists is exact, with `Z` at the end: `∂(y,z) = z - (y,∂z)`.
(P2) *One orbit for each `q`; stabilizers.* Move `y_q` to `e_c`. Then `y_i = e_c + z_i`, `z_i` in `Pe_{λ_i}` + lower terms, zero at `P_0`. The matrix `A` with `Ae_{λ_i} = z_i` and `Ae_x = e_x` otherwise is in `Γ`, fixes `e_c`,
and maps `(e_c+e_{λ_0},…,e_c+e_{λ_{q-1}},e_c)` to the simplex. By (F9), applied to `P_0 ∪ Q_0` together with the `λ_i` (none of which is in `P_0 ∪ Q_0`, as `m < λ_i < c`), one choice of the `λ_i` is enough: `b` keeps the order, so it fixes `P_0 ∪ Q_0` pointwise. The stabilizer of this simplex is `Γ(P_0, Q_0 ∪ {c,λ_0,…,λ_{q-1}})`.
For `q = 0` it has a smaller symmetric difference; for `q ≥ 1` it is `FP_{n-q}` by induction on `n`. (A6) finishes. []

## 4. The connectivity lemma (part C)

`T ⊂ Q` finite, "far" a symmetric relation on `T` that contains all pairs except pairs of neighbours in some finite set `B ⊇ T`. (All that is used: every `k` is not far from at most two others, one on each side.)
(CORRECTED 16 December, 12:30. Before, vertices had coefficient 1 at `k` and the action rescaled; then `diag(p at k)` fixes `s_k` and (C3) was false.)
A *vertex* of type `k` in `T`: `v = (k,u,f)`, `u` in `c e_k + span(e_x : x in T, x < k)`, `f` in `c^{-1} e_k + span(e_x : x in T, x > k)`, `c` in `P`. So `⟨f,u⟩ = 1`.
`N_T` acts: `g(k,u,f) = (k, gu, g*f)`, without rescaling. Standard vertex `s_k = (k,e_k,e_k)`.
`v ~ v'` (types `k`, `k'`) if `k`, `k'` are far and `⟨f,u'⟩ = 0 = ⟨f',u⟩`. (One of the two is automatic: if `k < k'`, then `⟨f',u⟩ = 0`.) `N_T` preserves `~`.
`Y(T,Δ)`, `Δ ⊆ T`: vertices with type in `Δ`; simplices are the finite cliques of `~`.
(C1) `N_T` is transitive on the vertices of type `k`. (`E_1 = 1 + Σ_{i<k} u_i e_i e_k*`, `E_2 = 1 - Σ_{j>k} f_j e_k e_j*`; `E_1E_2 s_k = (k,u,f)` if `c = 1`;
in general take `(k,c^{-1}u,cf)` first and multiply on the right with `diag(c at k)`.)
(C2) The vertices `~ s_k` in `Y(T,Δ)` are exactly the vertices of `Y(T-{k},Δ')`, `Δ' = {l in Δ : l far from k}`, `|Δ'| ≥ |Δ| - 3`.
(C3) For a clique with types `Γ` there is `g` in `N_T` with `v = g s_k` for all its vertices. The stabilizer in `N_T` of all `s_k`, `k` in `Γ`, is `N_{T-Γ}`. (Induction with (C1), (C2).)
*Chains.* `𝒞_q(X)` = span of all products `v_1 ∧ … ∧ v_q`, `{v_1,…,v_q}` a clique in `X`, in the exterior algebra of the free abelian group on all vertices; `∂` = contraction with the functional that is 1 on every vertex.
So `∂(v ∧ a) = a - v ∧ ∂a`. `𝒞_0 = Z`.
(C4) *Lemma.* If `|Δ| ≥ 4q+1`, then for all `p ≤ q` every `z` in `𝒞_p(Y(T,Δ))` with `∂z = 0` is `∂c` for some `c` in `𝒞_{p+1}(Y(T,Δ))`.
*Proof.* Induction on `q`, for all `T`, `Δ`. `p = 0`: there is a vertex. Let `q ≥ p ≥ 1`, `j = min Δ`, `w = s_j`; at most one `j⁺` in `Δ - {j}` is not far from `j`.
*A vertex `v` in `z`:* write `z = v∧a + b`, `a`, `b` without `v`, `a` in `𝒞_{p-1}` of the link of `v`. Contraction with the functional that is 1 on `v` and 0 on the others gives `∂a = 0` from `∂z = 0`.
(a) If `v` has type `j` or `j⁺`: its link is a `Y(T-{k},Δ')`, `|Δ'| ≥ 4q-2 ≥ 4(q-1)+1`. So `a = ∂c`, `c` in the link of `v`, and `z + ∂(v∧c) = b + c`. No vertex of `c` has type `j` or `j⁺`.
After finitely many steps no vertex of `z` has type `j` or `j⁺`.
(b) Let `v = (k,u,f)` occur in `z`, `v ≁ w`. So `k` is far from `j`, `k > j`, `u_j ≠ 0`. Let `v' = (k, u-u_je_j, f)`. Then `v' ~ w`. For every vertex `v_2` of type `l ≠ j` in `Δ`: `v_2 ~ v` implies `v_2 ~ v'`, since `f_2` has no
coefficient at `j < l`. The vertices `~ v` with type in `Δ - {j}` form (up to `N_T`) a `Y(T-{k},Δ'')`, `|Δ''| ≥ 4q+1-1-3 = 4(q-1)+1`. So `a = ∂c` there, and
`z + ∂((v-v')∧c) = v'∧a + b`. One vertex fewer that is not joined to `w`; no new vertex except `v'` appears, because `c` cancels (`c` itself may contain the type `j⁺`).
(c) Now all vertices of `z` are joined to `w`, so `w∧z` is in `𝒞_{p+1}(Y(T,Δ))` and `∂(w∧z) = z`. []

## 5. Γ(S,S) is FP_n for all n (part K)

`S ⊂ Ω` finite, `Γ = Γ(S,S) = N_{Ω-S}F_S`. `H^S` = all `h` in the union of the `H_n` with `S ⊆ B(h)`; `T(h) = B(h)-S`; `|h| = |B(h)|`.
*Points*: pairs `y = (h, uN_{T(h)})`, `h` in `H^S`, `u` in `N_{Ω-S}`. *Cubes*: `(h,K,uN_{T(h)})`, `K ⊆ M(h)`; dimension `|K|`; bottom `(h,uN_{T(h)})`; top `(s_K h, uN_{T(h) ∪ K})`.
`Γ` acts: `(ab)(h,K,uN) = (bh,bK,a bub^{-1}N)`. `C_q = Z[cubes of dimension q]`,
`∂(h,K,uN) = Σ_{m in K} ± [ (s_m h, K-m, uN) - (h, K-m, uN) ]`, sign = `(-1)^{number of elements of K below m}`. `∂∂ = 0`; augmentation `C_0→Z`. All maps are `Γ`-linear, as `F` preserves the order.
(K1) The stabilizer of `(h,K,uN_T)` is `uN_Tu^{-1}` (because `F` acts freely on `H_n`), so it is `FP_n` for all `n` by (L2). There are finitely many orbits of cubes with `|top| ≤ r`: `u` can be moved to 1, and `h, h'` with the same `n` and
`h^{-1}S = h'^{-1}S` differ by an element of `F_S`.
(K2) *The whole complex is exact.* Say `(h,uN) ≤ (h_0,u_0N)` if `h ≤ h_0` and `uN_{T(h_0)} = u_0N_{T(h_0)}`. Finitely many points have a common upper bound `x_0 = (h_0,N_{T(h_0)})` (F7, and `N_{Ω-S}` is a union). Let `z` be a cycle
all of whose tops are `≤ x_0`. Let `y = (h,uN)` be a bottom of `z` with `|h|` minimal, `h ≠ h_0`, and `y⊗a` the part of `z` with bottom `y`, `a` a chain of subsets of `L = M(h) ∩ B(h_0)`. Nothing else in `∂z` has bottom `y` except `-y⊗∂a`, so `∂a = 0`.
`L` is not empty (F6); take `m` in `L`: `a = ∂(m∧a)`. `z + ∂(y⊗(m∧a))` has no bottom `y`, the new bottoms are higher and all tops are `≤ x_0` (F6). In the end the only bottom is `x_0`; then `K` is empty, so for `q ≥ 1` nothing is left, and for `q = 0` `z = k·x_0`, `k = 0` by the augmentation.
(K3) *The subcomplex `C(r)` of the cubes with `|top| ≤ r` is exact in degrees `≤ n-1` (and at `Z`) if `r ≥ 4n+1+|S|`.* By (K2) it is enough: if `c` in `C_{q+1}`, `q ≤ n-1`, `∂c` in `C(r)`, then there is `c'` in `C(r)` with `∂c' = ∂c`.
Let `x = (h',u_0N_{T'})`, `T' = T(h')`, be a top of `c` with `|h'| > r` maximal, `c_x` the part of `c` with top `x`. The cubes with top `x` are the `(h,K,uN_{T'-K})` with `K ⊆ T'` (as `S ⊆ B(h) = B(h')-K`) without neighbours in `B(h')` (F5) and `u` in `u_0N_{T'}`. Send such a cube to
`∧_{m in K} u s_m`. By (C3) this is an isomorphism, after translation with `u_0`, onto `𝒞_{|K|}(Y(T',T'))`, "far" = not neighbours in `B(h')`. The part of `∂` that keeps the top (first terms in the sum) becomes the `∂` of section 4; the second terms have lower tops.
So `c_x` is a cycle there, `|T'| ≥ 4n+1`, `|K| = q+1 ≤ n`: `c_x` is a boundary `∂e` by (C4). `c - ∂e` has no top `x`, and new tops are lower.
Finitely many steps. `C(r)` has a point: by (F9), (F2) there is `h` with `B(h) = S`, so `|h| = |S| ≤ r`. []
(K4) By (K1), (K3) and (A6) `Γ(S,S)` is `FP_n`, for every `n`.

**End.** By section 3 `G` is `FP_n` for all `n`, by (A4) of type `(FP)_∞`; its centre is `≅ Z[1/p]`. []
