---
rg: 2
id: tile-cost-gap-for-linear-groups-proof
kind: route
title: Contracting elements on projective spaces; every element spoils only the directions near one hyperplane
target: tile-cost-gap-for-linear-groups
requires:
  - groups-with-hyperbolic-quotients-have-cheap-tiles
  - wreath-products-with-free-groups-have-cheap-tiles
---

A tile is a finite set `T ⊂ G` such that `G` is a disjoint union of left translates `cT`. If `T` is a tile, so is `Tg` for `g ∈ G`. A tile of a subgroup of `G` is a tile of `G`.

# Part A. A criterion

A *local field* is `R`, `C`, or a field with a nontrivial discrete absolute value that is locally compact. Let `W` be a vector space of finite dimension `d ≥ 2` over a local field `k`. Fix a basis, and let `‖·‖` be the maximum of the absolute values of the entries, for vectors, functionals (rows) and matrices. For a vector `v` and a functional `φ` let `v⊗φ` be the matrix `w ↦ φ(w)v`; then `‖v⊗φ‖ = ‖v‖‖φ‖`. We have `‖AB‖ ≤ d‖A‖‖B‖`. Every element of `PGL(W)` has a lift of norm 1, unique up to scalars of absolute value 1. The matrices of norm 1 form a compact set.

Let `ρ: G → PGL(W)` be a homomorphism. It is *strongly irreducible* if no subgroup of finite index in `G` has an invariant subspace other than 0 and `W`. A sequence `s_n ∈ G` is *contracting* for `ρ` if suitable lifts of norm 1 of `ρ(s_n)` converge to a matrix of rank one.

**Theorem A.** *Let `ρ_j: G → PGL(W_j)`, `j = 1, …, q`, `q ≥ 1`, be strongly irreducible, over local fields `k_j`, with `d_j = dim W_j ≥ 2`. Suppose that for every `j` there is a contracting sequence in `G`. Let `K` be the common kernel, `F ⊂ G` a set of `m ≥ 1` elements, and `Δ = |FF⁻¹ ∩ K| − 1`. Then `F` lies in a tile with at most*

    m + Σ_j (d_j − 1) + max(1, 2Δ)

*elements.*

## Step 1. Generic elements

Give `G` the coarsest topology for which all `ρ_j` are continuous, for the Zariski topologies on `PGL(W_j)`. It comes from a map to a finite product of noetherian spaces with the product topology. Such a product is noetherian. Otherwise there are boxes `B_n = ∏_j O_n^j` with open `O_n^j`, and points `x_n ∈ B_n` that lie in no `B_i` with `i < n`. For `i < n` there is a coordinate `j` with `x_n^j ∉ O_i^j`. By Ramsey's theorem the same `j` serves for all `i < n` in an infinite set of indices, and there the unions of the `O_i^j` increase strictly, a contradiction. So `G` is noetherian. Left and right translations and the inversion are homeomorphisms. `G` has finitely many irreducible components. One of them is not contained in the union of the others, so some element lies in only one component. By translation this holds for every element. So the components are disjoint, and the component `G°` of 1 is a subgroup of finite index: for `g ∈ G°` the component `g⁻¹G°` contains 1.

**(Gen)** *Let `Y` be a proper subspace of `W_j` and `0 ≠ u ∈ W_j`. The sets `{g : ρ_j(g)u ∈ Y}` and `{g : ρ_j(g)⁻¹u ∈ Y}` are closed and do not contain `G°`. The same holds for functionals, with `φρ_j(g)` and `φρ_j(g)⁻¹`. Finitely many such sets do not cover `G°`.* Indeed, if `ρ_j(g)u ∈ Y` for all `g ∈ G°`, then the span of these vectors is a proper subspace that is invariant under `G°`. The last sentence holds since `G°` is irreducible.

**Lemma 1.** *There is a sequence `s_n ∈ G` such that for every `j` suitable lifts of norm 1 of `ρ_j(s_n)` and of `ρ_j(s_n⁻¹)` converge to matrices `v_j⊗φ_j` and `v_j⁻⊗φ_j⁻` of rank one.*

*Proof.* Consider the `2q` homomorphisms `ρ_j` and `ρ_j*`, where `ρ_j*(g)` is the transpose of `ρ_j(g)⁻¹`, acting on the dual space. They are strongly irreducible. If `u_n` is contracting for `ρ_j`, then `u_n⁻¹` is contracting for `ρ_j*`. So it is enough to find one sequence that is contracting for all of finitely many strongly irreducible `σ_1, …, σ_r`, if there is one for each. (The topology for the `ρ_j` serves for the `ρ_j*` too.) By induction let `s_n` be contracting for `σ_1, …, σ_{r−1}` and `u_n` for `σ_r`. Pass to subsequences such that for every `j` lifts of norm 1 of `σ_j(s_n)` and `σ_j(u_n)` converge, to `P_j ≠ 0` and `Q_j ≠ 0`. By (Gen) there is `g ∈ G°` with `P_jσ_j(g)Q_j ≠ 0` for all `j`: choose vectors in the images of the `Q_j`, and `Y = ker P_j`. Then lifts of norm 1 of `σ_j(s_ngu_n)` converge to a multiple of `P_jσ_j(g)Q_j`. This has rank one for all `j`, since `P_j` has rank one for `j < r` and `Q_r` has rank one. ∎

## Step 2. The added elements

We may assume `1 ∈ F`. Let `𝓑 = FF⁻¹`; it contains `F` and `F⁻¹`. Let `L = Σ_j (d_j − 1) + max(1, 2Δ)`. We look for `g_1, …, g_L, g_1', …, g_L' ∈ G°` and put

    z_i = g_i s_n g_i'

with a large `n` that is chosen at the end. For fixed `j` put (we do not write `j`)

    v_i = ρ(g_i)v,  φ_i = φρ(g_i'),  u_i = ρ(g_i')⁻¹v⁻,  ψ_i = φ⁻ρ(g_i)⁻¹,

scaled to norm 1, where `v, φ, v⁻, φ⁻` are those of Lemma 1. As `n → ∞`, suitable lifts of norm 1 satisfy

(1) `ρ(z_i) → v_i⊗φ_i` and `ρ(z_i⁻¹) → u_i⊗ψ_i`.

*The `g_i` and `g_i'` can be chosen such that for every `j`:*

- (G1) any `d_j` of the functionals `φ_1, …, φ_L` are linearly independent;
- (G2) `ρ(b)v_i` and `v_k` are not proportional, for all `b ∈ 𝓑` and all `i, k`, except if `i = k` and `ρ(b) = 1`;
- (G3) `ρ(b)v_i` and `u_k` are not proportional, for all `b ∈ 𝓑` and all `i, k`;
- (G4) `ψ_k(v_i) ≠ 0` for `i ≠ k`;
- (G5) `u_i` and `u_k` are not proportional for `i ≠ k`.

*Proof.* Choose first `g_1, …, g_L` and then `g_1', …, g_L'`, one after the other. Each time finitely many sets as in (Gen) are forbidden. For `g_k`: in (G2) with `i = k` the vector `ρ(g_k)v` must not be an eigenvector of a lift of `ρ(b) ≠ 1`, and the eigenvectors lie in finitely many proper subspaces; in (G2) with `i < k` it must not lie on finitely many lines (this is enough, as `𝓑 = 𝓑⁻¹`); in (G4) we need `φ⁻(ρ(g_k)⁻¹v_i) ≠ 0` and `ψ_i(ρ(g_k)v) ≠ 0` for `i < k`. For `g_k'`: in (G1) the functional `φρ(g_k')` must not lie in the span of `d_j − 1` earlier ones, and in (G3) and (G5) the vector `ρ(g_k')⁻¹v⁻` must not lie on finitely many lines. Lines are proper subspaces since `d_j ≥ 2`. ∎

## Step 3. Directions

For a matrix `A` of norm 1 and a vector `v` of norm 1 say that `A` *is η-near to* `v` if `‖A − v⊗χ‖ ≤ η` for some functional `χ`. Then `|‖χ‖ − 1| ≤ η`.

*Choice of `ε`, `η_1`, `η`, in this order, for all `j` at once.*

- `ε ∈ (0, 1)` such that for every `A` of norm 1 there are at most `d_j − 1` indices `i` with `‖φ_iA‖ < 2ε`, and such that `|ψ_k(v_i)| ≥ 4ε` for `i ≠ k`. This is possible: otherwise, by compactness, there would be `A` of norm 1 and `d_j` indices with `φ_iA = 0`, so `A = 0` by (G1).
- `η_1 > 0` such that no `A` of norm 1 is `η_1`-near to two vectors that are not proportional and belong to the finite list of all normed `ρ(b)v_i`, `b ∈ 𝓑`, and all `u_k`. This is possible by compactness, since `v⊗χ = v'⊗χ' ≠ 0` implies that `v` and `v'` are proportional.
- `η ∈ (0, η_1]` such that (3) below holds for all large `n`.

(2) *Let `‖A‖ = 1` and `‖φ_iA‖ ≥ 2ε`. If `n` is large, then `‖ρ(z_i)A‖ ≥ ε`, and the multiple of `ρ(z_i)A` of norm 1 is `η`-near to `v_i`.* Here and below we use the lifts of (1). Indeed `ρ(z_i)A` tends to `v_i⊗φ_iA`, uniformly in `A`.

(3) *Let `‖A‖ = 1`, and let `A` be `η`-near to `v_i`. If `n` is large, then for all `b ∈ 𝓑` the multiple of `ρ(b)A` of norm 1 is `η_1`-near to the normed vector `ρ(b)v_i`, and for all `k ≠ i` we have `‖ρ(z_k⁻¹)A‖ ≥ ε`, and the multiple of `ρ(z_k⁻¹)A` of norm 1 is `η_1`-near to `u_k`.* Indeed, `A` is close to `v_i⊗χ`, so `ρ(b)A` is close to `ρ(b)v_i⊗χ`, and `ρ(z_k⁻¹)A` is close to `ψ_k(v_i)u_k⊗χ`, with errors that tend to 0 with `η` and `1/n`.

**Good indices.** For `x ∈ G` call the index `i` *good* if `‖φ_iρ_j(x⁻¹)‖ ≥ 2ε` for all `j`, for the lifts of norm 1. By the choice of `ε` at most `Σ_j (d_j − 1)` indices are not good, so at least `max(1, 2Δ)` are good. Which ones are good depends only on `xK`. If `i` is good for `x` and `c = xz_i⁻¹`, then `c⁻¹ = z_ix⁻¹`, and by (2)

(4) `ρ_j(c⁻¹)` is `η`-near to `v_i`, for all `j`.

Let `T = F ∪ {z_1, …, z_L}`.

**Lemma 2.** *Let `i` be good for `x` and `i'` good for `x'`, let `c = xz_i⁻¹`, `c' = x'z_{i'}⁻¹`, and `w = ct = c't'` with `t, t' ∈ T`, `t ≠ z_i`, `t' ≠ z_{i'}`. Then either `c = c'`, or `t, t' ∈ F` and `cK = c'K`.*

*Proof.* *Both in `F`.* Let `b = t't⁻¹ ∈ 𝓑`. Then `c'⁻¹ = bc⁻¹`. If `ρ_j(b) ≠ 1` for some `j`, then by (3) and (4) `ρ_j(c'⁻¹)` is `η_1`-near to `ρ_j(b)v_i` and to `v_{i'}`, against (G2). So `b ∈ K`.

*One in `F`*, say `t ∈ F` and `t' = z_k`, `k ≠ i'`. Take any `j`. By (3), `ρ_j(w⁻¹) = ρ_j(t⁻¹c⁻¹)` is `η_1`-near to `ρ_j(t⁻¹)v_i`, and `ρ_j(w⁻¹) = ρ_j(z_k⁻¹c'⁻¹)` is `η_1`-near to `u_k`. This contradicts (G3).

*None in `F`*, so `t = z_k`, `k ≠ i`, and `t' = z_{k'}`, `k' ≠ i'`. By (3) `ρ_j(w⁻¹)` is `η_1`-near to `u_k` and to `u_{k'}`. By (G5) `k = k'`, so `c = wz_k⁻¹ = c'`. ∎

## Step 4. Heights

Let `d = d_1`, and for `g ∈ G` let `μ(g) = −log|det A|`, where `A` is a lift of norm 1 of `ρ_1(g)`. As `|det A| ≤ d!`, `μ` is bounded from below. If `A` and `B` are lifts of norm 1 of `ρ_1(g)` and `ρ_1(g')`, then

(5) `μ(gg') = μ(g) + μ(g') + d log‖AB‖`.

Put `h(x) = μ(x⁻¹)`. This depends only on `xK`.

**Lemma 3.** *If `n` is large, then for all `x ∈ G`, all indices `i` that are good for `x`, and all `t ∈ T` with `t ≠ z_i`: `h(xz_i⁻¹t) > h(x) + 1`.*

*Proof.* Let `c = xz_i⁻¹`. By (2) and (5), `h(c) = μ(z_ix⁻¹) ≥ h(x) + μ(z_i) + d log ε`. If `t = z_k`, `k ≠ i`, then by (3), (4) and (5) `h(cz_k) = μ(z_k⁻¹c⁻¹) ≥ h(c) + μ(z_k⁻¹) + d log ε`. If `t ∈ F`, then `h(ct) = μ(t⁻¹c⁻¹) ≥ h(c) − κ_F`, where `κ_F` depends only on `F`, since `‖ρ_1(t⁻¹)A‖` is bounded from below for `‖A‖ = 1`. By (1) and as `d ≥ 2`, `μ(z_i)` and `μ(z_k⁻¹)` tend to infinity with `n`. ∎

Fix `n` so large that (2), (3) and Lemma 3 hold, that the `z_i` are different (their inverses are near to the `u_i`), and that no `z_i` lies in `F` (as `μ(z_i)` is large). So `|T| = m + L`.

## Step 5. The tiling

Choose a well-ordering of `G/K` in which `X` comes before `Y` if `⌊h⌋` is smaller on `X`. Go through the cosets in this order. At stage `X` let `X'` be the set of elements of `X` that are not yet covered. For every `x ∈ X'` choose an index `i(x)` that is good for `X`, such that

(C) if `x ≠ y` in `X'` and `i(x) = i(y) = i`, then `xz_i⁻¹F ∩ yz_i⁻¹F = ∅`.

This is possible by Haxell's theorem, since there are at least `max(1, 2Δ)` good indices, and for given `x` and `i` at most `Δ` elements `y ∈ X` are excluded; see Step 4 of the proof of `groups-with-hyperbolic-quotients-have-cheap-tiles`. Add the copies `c(x)T`, `c(x) = xz_{i(x)}⁻¹`, for `x ∈ X'`, and call `x` the *root* of its copy. In the end all of `G` is covered. By Lemma 3 every element of a copy other than its root has larger `h` than the root, by more than 1.

Let `x ≠ x'` be roots, `c = c(x)`, `c' = c(x')`, `i = i(x)`, `i' = i(x')`, and suppose `w = ct = c't'` with `t, t' ∈ T`.

- *`t = z_i`.* Then `w = x ≠ x'`, so `t' ≠ z_{i'}` and `h(x) > h(x') + 1`. So `x'` was treated at an earlier stage, and `x ∈ c'T` was covered before its stage, a contradiction. The case `t' = z_{i'}` is the same.
- *`t ≠ z_i`, `t' ≠ z_{i'}`, `i ≠ i'`.* By Lemma 2 `cK = c'K`. So `h(x) = h(cz_i) = h(c'z_i) > h(x') + 1` by Lemma 3 for `x'`. In the same way `h(x') > h(x) + 1`, a contradiction.
- *`t ≠ z_i`, `t' ≠ z_{i'}`, `i = i'`.* As `x ≠ x'`, `c ≠ c'`. By Lemma 2 `t, t' ∈ F` and `cK = c'K`, so `xK = x'K`. This contradicts (C).

So `T` is a tile. ∎

*`SL_d(Z)`, `d ≥ 3` odd.* Take `q = 1` and the action on `R^d`. A subgroup of finite index is Zariski dense in `SL_d`, so the action is strongly irreducible. Powers of a matrix with one eigenvalue of largest absolute value, which is simple, are contracting. The kernel consists of scalar matrices, so it is trivial. This gives `m + (d − 1) + 1 = m + d`. *`F_2 × SL_3(Z)`.* Embed `F_2` in `SL_2(Z)` without `−1`, and take the two actions on `R^2` and `R^3`. This gives `m + 1 + 2 + 1`.

# Part B. Linear groups

## Step 6. Infinite amenable normal subgroups

Let `A` be infinite. If `A` has an element of infinite order, use part 4 of `wreath-products-with-free-groups-have-cheap-tiles`. Otherwise `A` is a torsion group of matrices, so it is locally finite (Schur). Infinite locally finite groups contain infinite abelian subgroups (Hall and Kulatilaka; Kargapolov), and part 4 applies again. This proves statement 2.

## Step 7. Finite largest amenable normal subgroup: the semisimple group

Now let `A` be finite. If `G` is finite, statement 1 is clear, since `G` is a tile. Let `G` be infinite. We may assume that `K` is algebraically closed. (In this part `K` is the field of the matrices.)

For a finitely generated subgroup `Γ ≤ G` let `U_Γ` be the identity component of its Zariski closure. It grows with `Γ`. Choose `Γ_0` such that `U = U_{Γ_0}` has the largest dimension. Then `U_Γ = U` for all finitely generated `Γ ⊇ Γ_0`. So `G` normalizes `U`, and `Γ ∩ U` has finite index in every such `Γ` and is Zariski dense in `U`. Hence `G/(G ∩ U)` is locally finite.

Let `S` be the quotient of `U` by its solvable radical and then by the centre (as a group scheme, in positive characteristic). This is a semisimple group of adjoint type, `S = ∏_{a ∈ I} S_a` with simple `S_a`. The kernel of `U → S` is solvable. Conjugation gives a homomorphism `θ: G → Aut(S)` to the algebraic automorphisms. Let `K_1 = ker θ`. An element of `K_1 ∩ U` has central, hence trivial, image in `S`. So `K_1 ∩ U` is solvable, and `K_1/(K_1 ∩ U)` is locally finite. So `K_1` is amenable, `K_1 ≤ A`, and `K_1` is finite. As `G` is infinite, `S ≠ 1`.

We have `Aut(S) = S ⋊ Out`, where `Out` is the finite group of symmetries of the Dynkin diagram, realized by automorphisms that preserve a fixed maximal torus, Borel subgroup and pinning. `S` and `Out` are defined over the prime field, and `S` is split. Enlarge `Γ_0` such that `Γ_0` and `G` have the same image `Q` in `Out`. Let `O` be an orbit of `Q` on `I`, `S_O = ∏_{a ∈ O} S_a`, and `Δ_O` its set of simple roots. For `Θ ⊆ Δ_O` let `Λ_Θ` be the sum of the fundamental weights that belong to `Θ`, and `L(Λ_Θ)` the irreducible module with this highest weight, defined over the prime field. It gives a homomorphism `S_O → PGL(L(Λ_Θ))`. If `Θ` is invariant under `Q`, this extends to `S_O ⋊ Q`, since the twist of `L(Λ_Θ)` by `q ∈ Q` has the same highest weight, and an isomorphism is unique up to scalars.

## Step 8. A local field and a contracting representation

Let `Γ_1 = Γ_0 ∩ U`. It is finitely generated and Zariski dense in `U`. Let `K_0 ⊆ K` be a finitely generated field with `θ(Γ_0) ⊆ S(K_0) ⋊ Out`. The Zariski closure of a set of `K_0`-points is defined over `K_0`. So statements about density pass from `K` to every field that contains `K_0`. Fix an orbit `O` and `a ∈ O`.

*Some `g ∈ Γ_1` has an eigenvalue in the adjoint representation of `S_a` that is not a root of unity.* Otherwise all these eigenvalues are roots of unity of bounded degree over the finitely generated field `K_0`, and there are only finitely many of those. So there is `N` such that `Ad(g)^N` is unipotent for all `g` in the image of `Γ_1`. This is a closed condition, so it holds on all of `S_a`. But roots are nontrivial characters on the maximal torus, a contradiction.

By a lemma of Tits (*Free subgroups in linear groups*, J. Algebra 20 (1972), Lemma 4.1) there is a local field `k ⊇ K_0(λ)` in which this eigenvalue `λ` has absolute value different from 1. So the image of `Γ_1` in `S_a(k)` is unbounded. We keep this `k` for the orbit `O`.

*Cartan decomposition.* `S_O(k) = 𝒦T⁺𝒦` with a compact subgroup `𝒦` and `T⁺ = {t ∈ T(k) : |α(t)| ≥ 1 for all α ∈ Δ_O}`. In a basis of weight vectors of `L(Λ_Θ)` an element `t ∈ T⁺` acts, up to a scalar, by 1 on the highest weight vector, and by `∏_α α(t)^{−n_α}` on the weight space of `Λ_Θ − Σ_α n_αα`. For `α ∈ Θ`, `Λ_Θ − α` is a weight. If `n_α = 0` for all `α ∈ Θ`, then the weight is `Λ_Θ` itself, since the weight spaces of this kind form the irreducible module of a Levi subgroup with a highest weight orthogonal to all its roots, and this has dimension one (Jantzen, *Representations of algebraic groups*, II.2.11). As `𝒦` is compact, we get for sequences `g_n = κ_nt_nκ_n'` in `S_O(k)`:

(6) *A subsequence of `g_n` is contracting for `L(Λ_Θ)` if and only if, on a subsequence, `|α(t_n)| → ∞` for all `α ∈ Θ`.*

Let `𝒯` be the set of all `Θ ⊆ Δ_O` for which `Γ_1` contains a sequence that is contracting for `L(Λ_Θ)` over `k`.

- *`𝒯` contains a set that is not empty.* The image of `Γ_1` in `S_O(k)` is unbounded, so there is a sequence for which `|α(t_n)|` is unbounded for some `α`. Use (6).
- *`𝒯` is closed under unions.* Subgroups of finite index in `Γ_1` are Zariski dense in the connected group `S_O`, so `Γ_1` acts strongly irreducibly on all `L(Λ_Θ)`. The proof of Lemma 1 gives, for `Θ_1, Θ_2 ∈ 𝒯`, one sequence that is contracting for both modules. By (6) it is contracting for `L(Λ_{Θ_1 ∪ Θ_2})`, on a subsequence.
- *`𝒯` is invariant under `Q`.* Let `g_n ∈ Γ_1` be contracting for `L(Λ_Θ)`, and `γ ∈ Γ_0` with `θ(γ) = sq`, `s ∈ S(K_0)`, `q ∈ Q`. Then `γg_nγ⁻¹ ∈ Γ_1` acts on `L(Λ_{qΘ})` as `s q(g_n) s⁻¹`, and `L(Λ_{qΘ})` with the action of `q(g)` is isomorphic to `L(Λ_Θ)` with the action of `g`. So `γg_nγ⁻¹` is contracting for `L(Λ_{qΘ})`.

So `𝒯` has a largest element `Θ_O`. It is not empty and invariant under `Q`. As `Q` acts transitively on `O`, it contains simple roots of every `S_a`, `a ∈ O`. Let `W_O = L(Λ_{Θ_O})` and `d_O = dim W_O ≥ 2`. Every `S_a` acts nontrivially on the projective space of `W_O`. The kernel of `S_O → PGL(W_O)` is a normal subgroup of a product of simple nonabelian groups, so it is a product of some of them, so it is trivial.

## Step 9. End of the proof

Do this for every orbit `O` of `Q` on `I`. The modules `W_O` and their dimensions depend only on `G`, `Γ_0` and the local fields chosen in Step 8, and all of these are fixed before `F`. Let `F ⊂ G` have `m` elements, and let `Γ` be generated by `Γ_0` and `F`. Let `K_2 ⊇ K_0` be a finitely generated field with `θ(Γ) ⊆ S(K_2) ⋊ Out`. For each `O` the embedding of `K_0` into the local field `k` of `O` extends to an embedding of `K_2` into a finite extension `k'` of `k`: the field `k` is uncountable and `K_0` is countable, so a transcendence basis of `K_2` over `K_0` can be sent to algebraically independent elements of `k`, and the rest is a finite extension. So we get homomorphisms

    ρ_O: Γ → S_O(k') ⋊ Q → PGL(W_O(k')).

They are strongly irreducible, since subgroups of finite index in `Γ` contain subgroups of `Γ_1` that are Zariski dense in `S_O`. They have contracting sequences, already in `Γ_1`. Suppose that `γ ∈ Γ` lies in all kernels. For `s ∈ Γ_1` with image `s̄` in `S_O`, `γsγ⁻¹` and `s` have the same image under `ρ_O`, so `θ(γ)` fixes `s̄`. As these are dense, `θ(γ)` acts trivially on `S_O`, for all `O`. So `γ ∈ K_1`, and the common kernel has at most `|A|` elements. By Theorem A, `F` lies in a tile of `Γ`, hence of `G`, with at most

    m + Σ_O (d_O − 1) + max(1, 2|A| − 2)

elements. The constant does not depend on `F`. This proves statement 1. ∎

*The examples.* For `SL_d(Q)` and `SL_d(R)` every normal subgroup is central or everything, and the group is not amenable, since it contains free subgroups. So `A` is the finite centre. In `SL_2(Z) ⋉ Z^2` the subgroup `Z^2` is normal, infinite and amenable. The group of invertible upper triangular integer matrices of size at least 2 is infinite and solvable.
