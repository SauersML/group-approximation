---
rg: 2
id: outer-class-of-degree-three-excludes-mf-proof
kind: route
title: "A gap makes the blocks of a model sharp, a group without finite quotients can't permute them, and on one block it acts by inner automorphisms, so the class in degree three vanishes on the centre"
target: outer-class-of-degree-three-excludes-mf
requires:
  - ollivier-wise-kazhdan-rips-construction
---

Notation as in the claim. `S` is a finite symmetric generating set of `N`.

# Theorem A

## Step 0: a corner

Suppose the theorem fails. After a small change and passing to a subsequence, `φ_k(z)^m = 1`, and one fixed `ζ ≠ 1` is an eigenvalue of all `φ_k(z)`. Its eigenprojection is a fixed polynomial in `φ_k(z)`, and `z` is central in `G`, so it commutes with each `φ_k(g)` up to `o(1)` in operator norm. Cut to it and correct to unitaries. From now on `φ_k(z) = ζ`. We may also assume `φ_k(s^{-1}) = φ_k(s)*` for `s ∈ S`.

Write `u_x = φ_k(x)`, `M` for the `n_k × n_k` matrices, `|y|` for the Hilbert-Schmidt norm (not normalized) and `||y||` for the operator norm. For `y ∈ M` let `com(y) = max_{s∈S} |[y, φ_k(s)]|`. All errors below are relative to `|e|` for a projection `e`, and they are `o(1)` uniformly in `e`, because `|ab| ≤ ||a|| |b|`: **the operator norm of the defects controls every corner, however small.**

Fix a free ultrafilter; "almost all `k`" refers to it. For projections `e_k ≠ 0` with `com(e_k) = o(|e_k|)` let `M_e` be the tracial ultraproduct of the `e_k M e_k` with normalized traces, a finite factor. Compression gives a homomorphism `φ_e: N → U(M_e)`; we write `φ` for it when `e` is clear. Let `A_e` be its commutant in `M_e`, a von Neumann algebra. Call `(e_k)` *prime* if `A_e = C`.

## Step 1: the gap

By (T) there is `c > 0` with `dist(v, fixed vectors)² ≤ c^{-1} Σ_{s∈S} |sv - v|²` in every unitary representation of `N`. Conjugation by `φ_k` is a near-representation on `(M, |·|)` with a defect that tends to 0 in operator norm. So Hilbert space ultraproducts of these spaces carry true representations.

**(1a)** Let `D_k` be the positive operator on `(M, |·|)` with `⟨D_k y, y⟩ = Σ_{s∈S} |[y, φ_k(s)]|²`. Its spectrum lies in `[0, δ_k] ∪ [c - δ_k, ∞)` with `δ_k → 0`. Otherwise unit eigenvectors would give an eigenvector in the ultraproduct with an eigenvalue strictly between 0 and `c`.

**(1b)** There is a constant `C`, depending only on `N` and `S`, with the following property. Let `a` be an automorphism of `N`, and `(e_k)`, `(f_k)` sequences as above whose ranks have a bounded ratio. Let `w_k ∈ f_k M e_k` with `||w_k|| ≤ 1` and `|φ_k(a(s)) w_k - w_k φ_k(s)| ≤ d|e_k|` for `s ∈ S`. Then in the ultraproduct `w` is within `C d` (norm `|·|/|e_k|`) of an element `w_1`, again given by contractions in `f_k M e_k`, with `φ(a(n)) w_1 = w_1 φ(n)` for all `n ∈ N`.
*Proof.* `N` acts unitarily on the Hilbert space ultraproduct of all of `M` with norm `|·|/|e_k|` by `y ↦ φ_k(a(n)) y φ_k(n)*`, with the same `c`. Because `||w_k|| ≤ 1` and `e_k`, `f_k` nearly commute with `N`, the orbit of `w` stays in `f_k M e_k` up to `o(|e_k|)`. The projection `w_1` of `w` to the fixed vectors lies in the closed convex hull of the orbit, so it is given by contractions in `f_k M e_k`. ∎
For `a = id` and `e = f` this says: what nearly commutes is near `A_e`.

## Step 2: rounding

*There are `d_1 > 0`, a constant `C` and `ε_k → 0` such that for every projection `e ≠ 0` with `com(e) ≤ d|e|`, `d ≤ d_1`, there is a projection `e'` with `|e' - e| ≤ C d|e|` and `com(e') ≤ ε_k|e'|`.*

*Proof.* Let `y` be the image of `e` under the spectral projection of `D_k` for `[0, δ_k]`. This projection commutes with `*`, so `y = y*`; moreover `|y| ≤ |e|`, `|y - e| ≤ C'd|e|` and `com(y) ≤ δ_k^{1/2}|e|`. Let `f_t = 1_{(t,∞)}(y)`. For a unitary `u` consider the joint spectral measure of `y` and `u y u*`. The pairs with an entry above `1/4` have mass at most `2·16|y|²`, so by Cauchy-Schwarz

`∫_{1/4}^{3/4} |[f_t, u]|² dt ≤ √32 · |[y, u]| · |y|`.

So some `t ∈ [1/4, 3/4]` has `com(f_t)² ≤ C'' δ_k^{1/2}|e|²`. Since `|1_{(t,∞)}(α) - β| ≤ 4|α - β|` for `β ∈ {0,1}`, we have `|f_t - e| ≤ 4|y - e|`. Put `e' = f_t`, and choose `d_1` so that `|e'| ≥ |e|/2`. `ε_k` depends only on `δ_k`, not on `e`. ∎

## Step 3: a finite set

Fix `d_3 > 0` with `C d_3 < 1/100`. Let `E_k` be the set of projections `e ≠ 0` in `M` with `com(e) ≤ ε_k|e|` such that no projection `f ≤ e` with `com(f) ≤ d_3|e|` has `rank f / rank e` in `(0.1, 0.9)`.

**(3a)** *If `e_k ∈ E_k`, there is a smallest projection `g_e` among the projections of `A_e` with trace at least 0.9, and `g_e` is prime.* Projections of `A_e` lift to projections `f_k ≤ e_k` with `com(f_k) = o(|e_k|)`, so `A_e` has no projection with trace in `(0.1, 0.9)`. If `p, q ∈ A_e` have trace at least 0.9, their meet has trace at least 0.8, hence at least 0.9. So this family is directed downwards and contains its infimum `g_e`. If `0 < h < g_e` in `A_e`, then `h` and `g_e - h` have trace below 0.9, so at most 0.1, and `g_e` has trace at most 0.2, a contradiction. So `g_e` is minimal in `A_e`, and it lifts to a prime sequence.

**(3b)** *A prime sequence, rounded by step 2, lies in `E_k` for almost all `k`.* By (1b) a projection `f ≤ e` with `com(f) ≤ d_3|e|` is within `0.01|e|` of a multiple of `e`. If `t` is its relative rank, then `t(1-t) ≤ 10^{-4}`, so `t ∉ (0.1, 0.9)`.

**(3c)** *`E_k` is not empty for almost all `k`.* Let `d_1' ≤ d_1` be so small that `(1 + C d_1')² ≤ 1.2`. Let `e` have minimal rank `ρ_k` among the nonzero projections with `com(e) ≤ d_1'|e|` (1 is one of them), and let `e'` be its rounding, so `rank e' ≤ 1.2 ρ_k`. A projection `f ≠ 0` of `A_{e'}` lifts to `f_k` with `com(f_k) = o(|f_k|)`, so `rank f_k ≥ ρ_k`, and `f` has trace at least `1/1.2`. So `f` and `1 - f` can't both be nonzero, and `A_{e'} = C`. Now the proof of (3b) applies to `e'`, since `com(e') ≤ ε_k|e'|`.

**(3d) Arrows.** Let `a` be an automorphism of `N`. For `e, f ∈ E_k` write **`e →_a f`** if there is `w ∈ f M e` with `||w|| ≤ 1`, `|φ_k(a(s)) w - w φ_k(s)| ≤ d_3|e|` for `s ∈ S`, and `|w|² ≥ 0.7 max(rank e, rank f)`. This is defined for each single `k`. As `|w|² ≤ min(rank e, rank f)`, the ranks differ by a factor of at most `1/0.7`.

*Criterion.* For sequences `e_k, f_k ∈ E_k`: `e_k →_a f_k` for almost all `k` if and only if there is a unitary `v` from the corner `g_e` to the corner `g_f` with `v φ(n) v* = φ(a(n))` for all `n ∈ N`.
*Proof.* Given `w`, take `w_1` from (1b). In units of `max(rank e, rank f)^{1/2}` we have `|w_1| ≥ √0.7 - 0.01 > √0.6`, and the parts of `e` and `f` outside `g_e` and `g_f` have norm at most `√0.1` each. So `|g_f w_1 g_e| ≥ √0.6 - 2√0.1 > 0.14`. This is a nonzero intertwiner between two corners with trivial commutant (note `a(N) = N`), so a multiple of a unitary `v`. Conversely, `v` lifts to contractions `w_k ∈ f_k M e_k` with defect `o(|e_k|)`, and `|w_k|² = rank g_e = rank g_f` up to `o(1)` relatively, at least `0.89 max(rank e, rank f)`. ∎

*Uniformity.* Statements below of the form "for almost all `k`, for all `e, f, h ∈ E_k` …" are proved by contradiction: if one fails for almost all `k`, choose violating `e_k, f_k, h_k` and apply the criterion to these sequences. Only finitely many automorphisms occur: the identity, the `a_x` and their inverses, and the partial products along the relators. So one set of `k` serves for all.

*Classes.* Write `e ~ f` for `e →_{id} f`. The unitaries of the criterion can be composed and inverted, so for almost all `k` this is an equivalence relation on `E_k`. The set **`J_k = E_k/~` is finite**: among infinitely many projections in `M` two are as close as we like, and then `w = fe` shows `e ~ f`. Nothing is said about the size of `J_k` for growing `k`, and nothing is needed.

## Step 4: `Q` permutes `J_k`

For `x ∈ X ∪ X^{-1}` write `→_x` for the arrow of `a_x`.

*Every `e` in `E_k` has an arrow `e →_x e'`.* Let `g_k` be a prime lift of `g_e`, and `p = u_x g_k u_x*`. The matrix `u_x* φ_k(s) u_x` is `o(1)`-close in operator norm to `φ_k(a_x^{-1}(s))`, and `a_x^{-1}(s)` is a fixed word in `S`. So `com(p) = o(|p|)`. Conjugation by `u_x` carries `φ_g` to `φ_p`, with `φ_p(a_x(n)) = u_x φ_g(n) u_x*`. As `a_x(N) = N`, `p` is prime. Round `p` to `e'`; by (3b) `e' ∈ E_k`. The unitary of the criterion is given by `u_x`.

*This is a permutation of the classes.* If `e ~ f`, `e →_x e'` and `f →_x f'`, composing the unitaries gives `e' ~ f'`. And `e →_x e'` implies `e' →_{x^{-1}} e`. So `F` acts on `J_k` for almost all `k`.

*Relators act trivially.* Along `r` we get a unitary `v` from `g_e` to `g_{e'}` with `v φ(n) v* = φ(a_r(n)) = φ(n_r) φ(n) φ(n_r)*`. So `φ(n_r)* v` is an intertwiner for the identity, and `e' ~ e`.

So `Q` acts on the finite set `J_k`, hence trivially. (Thresholds don't drift along long words: the action is defined class by class, and each class contains rounded prime projections, where the tolerance starts anew.)

## Step 5: one block

Take `e_k ∈ E_k`, `g = g_e`, `L = M_g` and `φ = φ_g: N → U(L)`, with trivial commutant. By step 4, `e →_x e` for each `x ∈ X`. By the criterion there are unitaries `v_x ∈ L` with `v_x φ(n) v_x* = φ(a_x(n))` for all `n ∈ N`. For `w ∈ F` let `v_w` be the word in the `v_x`. For `r ∈ R` both `v_r` and `φ(n_r)` implement `a_r`, so `v_r = λ_r φ(n_r)` with `|λ_r| = 1`. For an identity `i`,

`1 = ∏_j v_{w_j} v_{r_j}^{e_j} v_{w_j}* = (∏_j λ_{r_j}^{e_j}) · φ(k(i))`.

Multiply over `ξ`. Every `r` has total exponent 0, so all `λ_r` cancel, and `φ(k(ξ)) = 1`. But `φ(z) = ζ ≠ 1`. This contradiction proves Theorem A. ∎

# Theorem B

`μ` is the group of all roots of unity, isomorphic to the rationals modulo 1, with trivial action of all groups below. It is divisible, so injective among abelian groups.

**The group `Q`.** Let `H = ⟨a, b, c, d | bab^{-1} = a², cbc^{-1} = b², dcd^{-1} = c², ada^{-1} = d²⟩` be Higman's group. It is nontrivial, has no nontrivial finite quotient, and its presentation complex is aspherical (Higman; Dyer and Vasquez, Section 4). It is acyclic: `H_1 = 0`, and the Euler characteristic of the complex is `1 - 4 + 4 = 1`, so the free group `H_2` is 0. `H` is torsion-free, since it has a finite-dimensional classifying space, and `a` has infinite order: if `a = 1`, the relations give `d = 1`, then `c = 1`, then `b = 1`. Let `B = H × H` and `Q = B *_{⟨a⟩×⟨a⟩} B`. `Q` is finitely presented with 16 generators, and it has no nontrivial finite quotient, since it is generated by two copies of `B`. `B` is acyclic (Künneth), so by Mayer-Vietoris `H_1(Q) = 0` and `H_3(Q; Z) = H_2(Z²; Z) = Z`. Let `ξ` be a generator.

**The group `K`.** There is an exact sequence `1 → K → E → Q → 1` with `E` finitely presented and torsion-free and `K` with property (T) (Ollivier and Wise, Theorem 1.1). `E` has a finite graphical `Gr'(1/6)` presentation, so it is hyperbolic and `cd E ≤ 2` (Gruber, Theorems 2.16 and 2.18, Corollary 2.19). `K ≠ 1`, since `Q` contains `Z²` and `E` doesn't. So `K` is infinite with (T), hence not elementary, and its centralizer in the torsion-free hyperbolic group `E` is trivial. In particular `Z(K) = 1`. `D = K^{ab}` is finite, so `Q` acts trivially on it.

**A class on `K`.** Take the Lyndon-Hochschild-Serre spectral sequence of `K → E → Q` in homology with coefficients `Z`. `E²_{1,1} = H_1(Q; D) = 0`, since `Q` is perfect and acts trivially on `D`; and `H_3(E) = 0`. So `d³: H_3(Q) → E³_{0,2}` is injective, where `E³_{0,2}` is the quotient of the coinvariants `H_2(K)_Q` by the image of `d²`. Let `b = d³(ξ)`, an element of infinite order, and `b̃ ∈ H_2(K)` an element over `b`. The kernel of `H_2(K)_Q → H_2(E)`, modulo the image of `d²`, is the infinite cyclic group generated by `b`; so we can choose `b̃` to go to 0 in `H_2(E)`. As `μ` is injective, there is a `Q`-invariant homomorphism `χ: H_2(K) → μ` that factors through `E³_{0,2}` and has `χ(b̃) = -1`. Since `Ext(D, μ) = 0`, `χ` is the class of a central extension `1 → μ → N̂ → K → 1`. `Z(N̂) = μ`, because `Z(K) = 1`.

**The outer action lifts to `N̂`.** Let `Λ` be the normal closure of `R` in `F`, and `P = E ×_Q F` the group of pairs with the same image in `Q`. It contains `K = K × 1` and `Λ = 1 × Λ`, which commute, and `P/Λ = E`, `P/K = F`. As `F` is free, `H_2(K)_Q → H_2(P)` is injective. Let `T` be the image of `D ⊗ Λ^{ab}` in `H_2(P)`, given by the tori of commuting pairs `(k, y)`. `T` goes to 0 in `H_2(E)`, and `|D|·T = 0`.
Let `I` be the intersection of `T` and `H_2(K)_Q`. It lies in the kernel of `H_2(K)_Q → H_2(E)`, which modulo the image of `d²` is infinite cyclic. As `I` is torsion, it lies in the image of `d²`, where `χ` is trivial. So `χ` on `H_2(K)_Q` and the trivial map on `T` fit together, and they extend to a homomorphism `χ̃: H_2(P) → μ`.
Let `W` be the central extension of `P` by `μ` with class `χ̃`. Over `K` it is `N̂`. The commutator of lifts of `k ∈ K` and `y ∈ Λ` is the value of `χ̃` on their torus, so it is 1: the preimage of `Λ` commutes with `N̂`.
For `x ∈ X` choose `e_x ∈ E` over the image of `x`, lift `(e_x, x)` to `W`, and let `a_x` be the conjugation by this lift on `N̂`. It is the identity on `μ`. For `r ∈ R` the same word in the pairs `(e_x, x)` is `(e_r, r) = (e_r, 1)(1, r)` with `e_r ∈ K`. The second factor acts trivially on `N̂`, so `a_r = Ad(n_r)` with a lift `n_r` of `e_r`. These are `a_x` and `n_r` as in the setting, for `N̂`, and they induce on `K` the outer action of `Q` that comes from `E`.

**The obstruction isn't zero.** The identities modulo the trivial ones (Peiffer) form the `Q`-module `π_2` of the presentation complex of `Q`, and `k: π_2 → μ` is a `Q`-invariant homomorphism. So it is defined on the coinvariants `(π_2)_Q`. The kernel of the map `(π_2)_Q → Z[R]` that takes total exponents is `H_3(Q) = Zξ`. Suppose `k(ξ) = 1`. Then `k` factors through the image in the free abelian group `Z[R]`, and it extends to a homomorphism `l: Z[R] → μ`. Replace `n_r` by `n_r l(r)^{-1}`. Now `k(i) = 1` for all identities. So `r ↦ n_r` extends to an `F`-equivariant homomorphism `τ: Λ → N̂` with `a_y = Ad(τ(y))`, and `Ĝ = (N̂ ⋊ F)/{τ(y)^{-1}y : y ∈ Λ}` is an extension of `Q` by `N̂` with the given outer action. `Ĝ/μ` is an extension of `Q` by `K` with the same outer action as `E`; since `Z(K) = 1`, it is `E`. So `Ĝ` is a central extension of `E` by `μ` that restricts to `N̂` over `K`, and `χ` factors through `H_2(K) → H_2(E)`. Then `χ(b̃) = 1`, a contradiction. So `z = k(ξ) ≠ 1`. It lies in `μ`, so it has finite order, and all `a_x` fix it.

**The group `N`.** Let `N ⊂ N̂` be generated by lifts of finitely many generators of `K`, together with the finitely many elements of `μ` that are needed so that all `a_x` and `a_x^{-1}` map `N` to itself. Choose the `n_r` in `N`. This is a central change and doesn't alter `k(ξ)`, as total exponents are 0. Then `z ∈ N`, and `N` is finitely generated and a central extension of `K`. The kernel of `N → K` may be infinite, but it is torsion, so `N^{ab}` is finitely generated and torsion, hence finite. So `N` has (T) (Serre; Bekka, de la Harpe and Valette, Theorem 1.7.11).

By Theorem A, `G = N ⋊ F_16` is not MF. ∎

# Sources

* Y. Ollivier, D. T. Wise, *Kazhdan groups with infinite outer automorphism group*, Trans. AMS 359 (2007), 1959-1976, arXiv:math/0409203. Theorem 1.1 doesn't state hyperbolicity or dimension 2; Section 2.1 does, with a reference to Ollivier's paper on Gromov's small cancellation theorem (arXiv:math/0310022).
* D. Gruber, arXiv:1210.0178, for these two properties. The conditions there are `C(6)` and `Gr(7)`. A piece in the sense of Ollivier and Wise is a path with more than one lift, with no exception for symmetries of the graph, so their `Gr'(1/6)` gives both.
* B. Bekka, P. de la Harpe, A. Valette, *Kazhdan's Property (T)*, Theorem 1.7.11.
* E. Dyer, A. T. Vasquez, *Some small aspherical spaces*, J. Austral. Math. Soc. 16 (1973), 332-352, Section 4, which cites G. Higman, *A finitely generated infinite simple group*, J. London Math. Soc. 26 (1951), 61-64. We read the first and not the second.

Taken on trust: the proofs in these papers, the lifting of projections and partial isometries from tracial ultraproducts, and the theorem that an extension with a centreless kernel is determined by its outer action.
