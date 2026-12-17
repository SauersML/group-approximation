---
rg: 2
id: two-commuting-actions-return-with-the-fourth-power-proof
kind: route
title: A sated extension, the mean on the algebra of correlations, and an ultraproduct of groups
target: two-commuting-actions-return-with-the-fourth-power
requires:
  - multiple-averages-converge-for-every-countable-group
---

Sections 1 to 6 follow Q. Chu and P. Zorin-Kranich (arXiv:1309.6095). Amenability is replaced by the mean of Theorem C of `multiple-averages-converge-for-every-countable-group`. Section 7 makes the result uniform. Section 8 shows that the exponent 4 cannot be improved.

## 0. Conventions

A *pair* is a probability space `(X, μ)` with two measure-preserving actions `T_1, T_2` of a group `Γ` such that `T_1^g T_2^h = T_2^h T_1^g` for all `g, h`. It is *ergodic* if only constants in `L²(X, μ)` are invariant under both. Functions: `T^g f = f ∘ (T^g)^{-1}`. Put `T_12^g = T_1^g T_2^g`; this is an action too. For real `f_0, f_1, f_2 ∈ L^∞(X)` let

    c(g) = ∫ f_0 · T_1^g f_1 · T_12^g f_2 dμ.

In Sections 1 to 6 `Γ` is countable and `X` is a standard probability space.

`I_1`, `I_2`, `I_12` are the σ-algebras of invariant sets of `T_1`, `T_2`, `T_12`. Each of the actions maps each of `I_1` and `I_2` to itself, because `T_1` and `T_2` commute. Let `K_12` be the closed span in `L²(X)` of all finite-dimensional `T_12`-invariant subspaces. If `E` is one of them, with orthonormal basis `b_1, ..., b_d`, then `q = Σ|b_j|²` is `T_12`-invariant, so the functions `1_{q <= C} b`, `b ∈ E`, form again such a subspace, now of bounded functions. Products of bounded functions of this kind are of this kind. So `K_12 = L²` of a σ-algebra, which we also call `K_12`, and the bounded functions in finite-dimensional invariant subspaces are dense in it.

**The mean.** Let `C(Γ)` be the uniform closure of the algebra of all correlations, as in Theorem C. It is closed under products, translations and inversion. It contains the coefficients `<π(g)v, w>` of the following unitary representations `π`:

- the representations `T_1`, `T_2`, `T_12` on `L²(X)`: for bounded `v`, `w` these are correlations, and the others are uniform limits of these;
- all representations `ρ` of finite dimension. We may take `ρ` irreducible, of dimension `d`. Let `K` be the closure of `ρ(Γ)`, a compact group on which `Γ` acts by left multiplication and preserves the Haar measure, and let `e` be a unit vector. By Schur's orthogonality relations `<ρ(g)v, w> = d ∫_K <ke, w> <v, ρ(g)^{-1}ke> dk`, and this is a correlation;
- the tensor products of these, whose coefficients are uniform limits of sums of products.

Let `m` be the invariant mean on `C(Γ)`. We use:

- (M1) `m` is linear, positive and invariant under translations from both sides; for the representations `π` just named the mean of `<π(g)v, w>` is `<Pv, w>`, where `P` is the projection onto the invariant vectors.
- (M2) If `φ ∈ C(Γ)` is real and `m(φ) > 0`, there is a finitely supported probability measure `ν` on `Γ` with `Σ_g ν(g)φ(hg) > 0` for **all** `h ∈ Γ`. This holds because the averages along a random walk tend to `m(φ)` uniformly in `h`; since `φ` is bounded, one can cut the measure off to a finite set.

Let `AP ⊂ C(Γ)` be the uniform closure of the set of coefficients of finite-dimensional unitary representations. It is an algebra, closed under `φ -> max(φ, 0)` for real `φ`. If `φ ∈ AP`, `φ >= 0` and `φ(1) > 0`, then `m(φ) > 0`: `φ` comes from a continuous function on a compact group in which the image of `Γ` is dense, so finitely many translates of `φ` have a sum that is at least `φ(1)/2` everywhere.

**Known fact (T).** Let `π`, `π'` be unitary representations of `Γ` on `H`, `H'`, and let `H_c`, `H'_c` be the closed spans of their finite-dimensional invariant subspaces. Every finite-dimensional invariant subspace of `H ⊗ H'` lies in `H_c ⊗ H'_c`. (An invariant vector of `H ⊗ H''` is a Hilbert-Schmidt operator `A` from the conjugate of `H` to `H''` that commutes with `Γ`. The eigenspaces of `A*A` for eigenvalues `> 0` have finite dimension and are invariant, so the vector is in `H_c ⊗ H''`. Take for `H''` the space `H' ⊗ Ē`, where `E` is the given subspace; then exchange `H` and `H'`.)

## 1. Sated extensions

For an ergodic pair `X` let `W(X) = L²(I_1 ∨ I_2)`, and let `E_W` be the projection onto it. An extension `Y -> X` is a pair `Y` with an equivariant measure-preserving map to `X`; then `L²(X) ⊂ L²(Y)` and `W(X) ⊂ W(Y)`. Call an ergodic pair `X` *sated* if `E_{W(Y)}f = E_{W(X)}f` for every ergodic extension `Y` and every `f ∈ L²(X)`.

**Lemma 1 (Austin).** Every ergodic pair `X` has a sated ergodic extension.

*Proof.* Let `X_1 = X`. We build ergodic extensions `X_1 <- X_2 <- ...`. In each `L²(X_n)` choose a dense sequence, and choose a list `f_1, f_2, ...` with `f_n ∈ L²(X_n)` in which each member of each of these sequences occurs infinitely often. Let `X_{n+1}` be an ergodic extension of `X_n` for which `‖E_{W(X_{n+1})}f_n‖` is within `1/n` of the supremum of `‖E_{W(Y)}f_n‖` over all ergodic extensions `Y` of `X_n`. Let `X'` be the inverse limit. It is ergodic, because the conditional expectation of an invariant function on each `X_n` is invariant, so constant. Let `Y` be an ergodic extension of `X'`, and `f` a member of the list. For infinitely many `n`,

    ‖E_{W(Y)}f‖ <= ‖E_{W(X_{n+1})}f‖ + 1/n <= ‖E_{W(X')}f‖ + 1/n.

So `‖E_{W(Y)}f‖ <= ‖E_{W(X')}f‖`. Since `W(X') ⊂ W(Y)`, the two projections are equal. These `f` are dense in `L²(X')`. ∎

## 2. The cube

**Lemma 2.** Let `X` be sated and `f ∈ L^∞(X)` real with `E_W f = 0`. Let `σ` be the measure on `X²` with `∫ a⊗b dσ = ∫ E(a|I_2)E(b|I_2) dμ`, and let `J` be the σ-algebra of the sets in `X²` that are invariant under `T_1 × T_1`. Then `E_σ(f⊗f | J) = 0`.

*Proof.* `T_1 × T_1` preserves `σ`, since `T_1` preserves `I_2`. Let `λ` be the measure on `X^4` with `∫ G⊗G' dλ = ∫ E_σ(G|J)E_σ(G'|J) dσ` for `G, G' ∈ L^∞(X²)`. We have to show that `∫ f(x_1)f(x_2)f(x_3)f(x_4) dλ = 0`. Consider on `X^4`

    S_1^g = id × id × T_1^g × T_1^g,        S_2^g = id × T_2^g × id × T_2^g.

They commute. `S_1` preserves `λ`, because `E_σ((T_1×T_1)^g G'|J) = E_σ(G'|J)`. The maps `id × T_2^g` preserve `σ`, because `E(T_2^g b|I_2) = E(b|I_2)`; they commute with `T_1 × T_1`, so they map `J` to itself and commute with `E_σ(·|J)`. So `S_2` preserves `λ`. The coordinate `x_4` has the distribution `μ`, and on it `S_1`, `S_2` act as `T_1`, `T_2`. So `(X^4, λ, S_1, S_2)` is an extension of `X`, perhaps not ergodic.

Let `λ = ∫ λ_t dt` be its decomposition into ergodic measures for the countable group `Γ × Γ`. The images of the `λ_t` under `x_4` are invariant under `T_1`, `T_2` and have the mean `μ`. Since `μ` is ergodic, almost all of them are equal to `μ`. So almost every `(X^4, λ_t)` is an ergodic extension of `X`. The function `f(x_1)f(x_2)` is invariant under `S_1`, and `f(x_3)` is invariant under `S_2`. Since `X` is sated, `f(x_4)` is orthogonal in `L²(λ_t)` to all products of an `S_1`-invariant and an `S_2`-invariant bounded function. So `∫ f(x_1)f(x_2)f(x_3)f(x_4) dλ_t = 0` for almost all `t`. ∎

## 3. Functions `f_1` that do not count

**Lemma 3.** Let `X` be sated, `E_W f_1 = 0`, and `χ ∈ AP`. Then `m(χc) = 0`.

*Proof.* We may assume that `χ(g) = <ρ(g)v, w>` for a unitary representation `ρ` of `Γ` on a space `V` of finite dimension. Let

    u(g) = (T_1^g f_1 · T_12^g f_2) ⊗ ρ(g)v  ∈ L²(X) ⊗ V.

All functions `g -> <u(g), ξ>` are in `C(Γ)`: for bounded `ξ` they are sums of products of correlations and coefficients, and the rest are uniform limits of these. So there is a vector `F` with `<F, ξ> = m(<u(g), ξ>)` for all `ξ`. We show `F = 0`. This is the claim, with `ξ = f_0 ⊗ w`.

Let `ν` be a finitely supported probability measure on `Γ`, and `u_ν(g) = Σ_h ν(h)u(gh)`. By invariance from the right, `<F, F> = m(<u_ν(g), F>)`. By the Cauchy-Schwarz inequality `‖F‖² <= m(‖u_ν(g)‖²)`. Let

    a = T_1^h f_1 · T_1^{h'} f_1,        b = T_12^h f_2 · T_12^{h'} f_2.

Then `<u(gh), u(gh')> = <ρ(h)v, ρ(h')v> ∫ T_1^g a · T_12^g b dμ = <ρ(h)v, ρ(h')v> ∫ a · T_2^g b dμ`. By (M1) for the unitary representation `T_2` the mean of this over `g` is `<ρ(h)v, ρ(h')v> ∫ E(a|I_2)E(b|I_2) dμ`. Here `E(a|I_2) = T_1^h E(f_1 · T_1^{h^{-1}h'} f_1 | I_2)`. So with `ψ(k) = ‖E(f_1 · T_1^k f_1|I_2)‖_2²` and `C = ‖v‖²‖f_2‖_∞²`

    ‖F‖² <= C Σ_{h,h'} ν(h)ν(h')ψ(h^{-1}h')^{1/2} <= C ( Σ_{h,h'} ν(h)ν(h')ψ(h^{-1}h') )^{1/2}.

With `ζ = f_1⊗f_1 ∈ L²(X², σ)` and `D = T_1 × T_1` we have `ψ(k) = <D^k ζ, ζ>`. So the last sum is `‖Σ_h ν(h)D^h ζ‖²`. Its infimum over all `ν` is `‖E_σ(ζ|J)‖²`, because the vector of least norm in the closed convex hull of an orbit is the projection onto the invariant vectors. By Lemma 2 this is 0. ∎

## 4. Only three factors count

**Lemma 4.** Let `X` be sated and `χ ∈ AP`. Let

    κ(g) = ∫ E(f_0|I_1 ∨ K_12) · T_1^g E(f_1|I_1 ∨ I_2) · T_12^g E(f_2|I_2 ∨ K_12) dμ.

Then `m(χc) = m(χκ)`.

*Proof.* By Lemma 3 we may replace `f_1` by `E(f_1|I_1 ∨ I_2)`. The functions `c` depend continuously on `f_1` in the norm of `L²(X)`, uniformly in `g`, if `f_0` and `f_2` are bounded. So we may assume that `f_1 = h_1h_2` with bounded `h_1`, `h_2` that are invariant under `T_1` and `T_2` respectively. Then `T_1^g f_1 = h_1 · T_1^g h_2 = h_1 · T_12^g h_2`, and for `χ(g) = <ρ(g)v, w>`

    χ(g)c(g) = <(T_12 ⊗ ρ)(g)(h_2f_2 ⊗ v), h_1f_0 ⊗ w>.

By (M1) the mean of this is `<P(h_2f_2 ⊗ v), h_1f_0 ⊗ w>`, where `P` projects onto the invariant vectors of `T_12 ⊗ ρ`. By (T) these are in `K_12 ⊗ V`. If `f_2` is orthogonal to `L²(I_2 ∨ K_12)`, then `h_2f_2` is orthogonal to `K_12`, and the mean is 0. If `f_0` is orthogonal to `L²(I_1 ∨ K_12)`, then `h_1f_0` is orthogonal to `K_12`, and the mean is 0. So we may replace first `f_2` and then `f_0` by the conditional expectations. ∎

## 5. The remaining correlation is almost periodic

**Lemma 5.** Let `X` be an ergodic pair. Then the function `κ` of Lemma 4 is in `AP`.

*Proof.* `κ` depends continuously on each of its three functions in the norm of `L²(X)`, uniformly in `g`, as long as the other two are bounded. So we may replace them, one after the other, by finite sums of products of bounded functions: `r_1r_12`, `s_1s_2` and `t_2t`, where the index says in which of `I_1`, `I_2`, `K_12` the function is measurable, and `t` lies in a finite-dimensional `T_12`-invariant space of bounded functions. Since `T_1^g s_1 = s_1` and `T_12^g t_2 = T_1^g t_2`,

    κ(g) = ∫ p · T_1^g q · r_12 · T_12^g t dμ,        p = r_1s_1 ∈ L^∞(I_1),   q = s_2t_2 ∈ L^∞(I_2).

*`I_1` and `I_2` are independent.* For `q ∈ L²(I_2)` the function `E(q|I_1)` is invariant under `T_1`, and also under `T_2`, because `T_2` maps `I_1` to itself and fixes `q`. So it is constant.

Therefore `L²(I_1 ∨ I_2) = L²(I_1) ⊗ L²(I_2)`. On this space `T_12^g` acts as `T_2^g ⊗ T_1^g`. Let `p'` be the projection of `p` to the closed span of the finite-dimensional `T_2`-invariant subspaces of `L²(I_1)`, and `q'` the projection of `q` to the closed span of the finite-dimensional `T_1`-invariant subspaces of `L²(I_2)`. As in Section 0 these projections are conditional expectations, so `p'` and `q'` are bounded. Let `k ∈ L^∞(K_12)`. Then `E(k|I_1 ∨ I_2)` is in the closed span of the finite-dimensional `T_12`-invariant subspaces of `L²(I_1) ⊗ L²(I_2)`, because the conditional expectation commutes with `T_12`. By (T)

    ∫ k p q dμ = ∫ k p' q' dμ.

Apply this to `k = r_12 · T_12^g t` and to `T_1^g q` in place of `q`. Since `(T_1^g q)' = T_1^g q'`,

    κ(g) = ∫ p' r_12 · T_1^g q' · T_12^g t dμ.

Approximate `q'` in `L²(X)` by functions `b` in finite-dimensional `T_1`-invariant subspaces. This changes `κ` uniformly little. For such `b`, `T_1^g b` and `T_12^g t` are finite sums `Σ_j β_j(g)b_j` and `Σ_l γ_l(g)t_l`, where `β_j`, `γ_l` are coefficients of finite-dimensional unitary representations. So `κ` is a uniform limit of finite sums of products `β_jγ_l`. ∎

## 6. The theorem for one countable group

**Proposition.** Let `Γ` be countable, `X` an ergodic pair, `f: X -> [0, 1]` measurable, `α = ∫ f dμ`, `c(g) = ∫ f · T_1^g f · T_12^g f dμ` and `ε > 0`. There is a finite set `F ⊂ Γ` such that for every `h ∈ Γ` there is a `g ∈ F` with `c(hg) > α^4 - ε`.

*Proof.* `c` does not change if we pass to an extension. So let `X` be sated, by Lemma 1. Let `κ` be as in Lemma 4 for `f_0 = f_1 = f_2 = f`, and let `e_1, e_2, e_3` be the three conditional expectations in it. They have values in `[0, 1]`.

*The value at 1* (Chu). `κ(1) = ∫ e_1e_2e_3 dμ >= ∫ f e_1e_2e_3 dμ >= α^4`. For the last step note that `f = 0` almost everywhere on `{e_i = 0}`, and that `∫_{e_i > 0} f/e_i dμ = μ(e_i > 0) <= 1`. By Hölder's inequality

    α = ∫ (f e_1e_2e_3)^{1/4} (f/e_1)^{1/4} (f/e_2)^{1/4} (f/e_3)^{1/4} dμ <= ( ∫ f e_1e_2e_3 dμ )^{1/4}.

*The weight.* Let `χ = max(κ - α^4 + ε, 0)`. By Lemma 5 `χ` is in `AP`, and `χ(1) >= ε`. By Lemma 4 for this `χ`,

    m( χ · (c - α^4 + ε) ) = m( χ · (κ - α^4 + ε) ) = m(χ²) > 0.

Let `φ = χ · (c - α^4 + ε) ∈ C(Γ)`. By (M2) there is a finitely supported `ν` with `Σ_g ν(g)φ(hg) > 0` for all `h`. Let `F` be the support of `ν`. For every `h` there is a `g ∈ F` with `φ(hg) > 0`. Since `χ >= 0`, this gives `c(hg) > α^4 - ε`. ∎

## 7. One constant for all groups

Let `Γ` now be any group and `X` any probability space. For an ergodic pair and `f: X -> [0, 1]` let `R = {g : c(g) > α^4 - ε}`.

*The two sides.* `T_12^g T_1^{g^{-1}} = T_2^g`, so `c(g^{-1}) = ∫ f · T_2^g f · T_12^g f dμ`. This is the function `c` for the pair `(T_2, T_1)`. So if `RF = Γ` can be reached with `K` elements for all pairs, then `F'R = Γ` can be too.

Suppose that for some `ε > 0` there is no constant. Then for each `n` there are a group `Γ_n`, an ergodic pair `X_n` of `Γ_n` and `f_n: X_n -> [0, 1]` such that `R_nF ≠ Γ_n` for all `F ⊂ Γ_n` with at most `n` elements. Let `ω` be a free ultrafilter on `N`.

*The limit.* Let `G` be the ultraproduct of the groups `Γ_n`: sequences `[g_n]`, where two sequences are equal if they agree on a set in `ω`. Let `M` be the algebra of bounded sequences `[a_n]`, `a_n ∈ L^∞(X_n)`, modulo those with `lim_ω ‖a_n‖_2 = 0`. This is a commutative von Neumann algebra with the faithful trace `τ[a_n] = lim_ω ∫ a_n dμ_n`. `G` acts on it by two commuting trace-preserving actions, `T_i^{[g_n]}[a_n] = [T_i^{g_n}a_n]`. Let `f = [f_n]`, `α = τ(f)` and `c(g) = τ(f · T_1^g f · T_12^g f) = lim_ω c_n(g_n)`.

*(a) Only the scalars in `M` are fixed by `T_1(G)` and `T_2(G)`.* Let `a = [a_n]` be fixed and self-adjoint, `τ(a) = 0`; we may take `∫ a_n dμ_n = 0`. Suppose that `s = ‖a‖_2² > 0`. Since `X_n` is ergodic, 0 is in the closed convex hull of the vectors `T_1^gT_2^h a_n`. So there are `g_n, h_n ∈ Γ_n` with `<T_1^{g_n}T_2^{h_n}a_n, a_n> <= s/2`. For `g = [g_n]`, `h = [h_n]` we get `s = <T_1^gT_2^h a, a> <= s/2`, a contradiction. The fixed vectors in `L²(M)` are the closure of the fixed elements of `M`, so they are scalars too.

*(b) For every finite `F ⊂ G` there is an `h ∈ G` with `c(hg) <= α^4 - ε` for all `g ∈ F`.* Let `F = {[g_{1,n}], ..., [g_{q,n}]}`. For `n >= q` there is an `h_n ∈ Γ_n` that is not in `R_n{g_{1,n}^{-1}, ..., g_{q,n}^{-1}}`. Then `h_ng_{j,n} ∉ R_n`, that is, `c_n(h_ng_{j,n}) <= (∫ f_n dμ_n)^4 - ε`, for `j = 1, ..., q`. Take the limit.

*(c) A countable part.* There are a countable subgroup `Δ ⊂ G` and a von Neumann subalgebra `N ⊂ M` with separable `L²(N)` that contains `f` and is invariant under `T_1(Δ)` and `T_2(Δ)`, such that only the scalars in `L²(N)` are fixed by both, and such that for every finite `F ⊂ Δ` the element `h` in (b) can be chosen in `Δ`. We build them in countably many steps. Let `Δ_0 = 1`, and let `N_0` be generated by `f`. Given `Δ_i` and `N_i`, choose a countable dense set `D_i` in `N_i` for `‖·‖_2`. By (a), for each `a ∈ D_i` the scalar `τ(a)` is in the closed convex hull of the vectors `T_1^gT_2^h a`, `g, h ∈ G`; countably many `g` and `h` are enough for this. Let `Δ_{i+1}` be generated by `Δ_i`, by these countably many elements for all `a ∈ D_i`, and by one `h` as in (b) for every finite `F ⊂ Δ_i`. Let `N_{i+1}` be generated by all `T_1^gT_2^h N_i` with `g, h ∈ Δ_{i+1}`. Let `Δ` be the union of the `Δ_i`, and `N` the von Neumann algebra generated by the `N_i`. Let `P` be the projection of `L²(N)` onto the vectors fixed by `T_1(Δ)` and `T_2(Δ)`. For `a ∈ D_i` we have `Pa = τ(a)`, because `P` has the same value on all vectors of the convex hull. The union of the `D_i` is dense in `L²(N)`, so `P` has only scalars in its range.

*(d) The end.* `N` is `L^∞(Y)` for a standard probability space `Y`, and the two commuting actions of the countable group `Δ` on `N` come from measure-preserving actions on `Y`. By (c) this is an ergodic pair. By the Proposition there is a finite `F ⊂ Δ` such that for every `h ∈ Δ` some `g ∈ F` has `c(hg) > α^4 - ε`. This contradicts (c). So there is a constant `K(ε)`. ∎

The theorem is the case `f = 1_A`.

## 8. The exponent 4 is best possible

For a set `W ⊂ [n]³`, `[n] = {1, ..., n}`, of density `δ = |W|/n³` let

    t(W) = E[ 1_W(y, z, w) · 1_W(y', z, w') · 1_W(y, z', w') ],

where `y, y', z, z', w, w'` are independent and uniform in `[n]`. This is the *triforce density*. J. Fox, A. Sah, M. Sawhney, D. Stoner and Y. Zhao (arXiv:1903.04863) prove that its minimum for given `δ` is `δ^{4-o(1)}` for `δ -> 0`. So for each `ℓ < 4` there are an `n` and a nonempty set `W ⊂ [n]³` with `t(W) < δ^ℓ`. Fix `ℓ`, `W` and an `ε > 0` with `t(W) < δ^ℓ - ε`.

**Infinite groups.** *For every infinite group `Γ` there are commuting, jointly ergodic actions and a set `A` with `μ(A) = δ` such that `μ(A ∩ T_1^gA ∩ T_1^gT_2^gA) = t(W)` for all `g ≠ 1`.* So `μ(A)^ℓ - ε` is exceeded at most for `g = 1`, and no finite number of translates of `{1}` covers `Γ`.

Take the example of Theorem B.1 of Chu and Zorin-Kranich. Let `Y = [n]^Γ` with the uniform product measure, `(L^gy)(h) = y(g^{-1}h)`, `(R^gy)(h) = y(hg)`, and `X = Y³` with

    T_1 = R × 1 × R,        T_2 = L × R × 1,        A = {(y, z, w) : (y(1), z(1), w(1)) ∈ W}.

The two actions commute, because `L` and `R` do. An infinite group moves each finite set of coordinates away from itself, so a function in `L²(X)` fixed by `T_1` depends only on `z`, and if it is fixed by `T_2` as well, it is constant. Finally `T_12 = LR × R × R`, and `L^{g^{-1}}R^{g^{-1}}` does not change `y(1)`. So a point `(y, z, w)` is in `A ∩ T_1^gA ∩ T_12^gA` if the three triples

    (y(1), z(1), w(1)),    (y(g^{-1}), z(1), w(g^{-1})),    (y(1), z(g^{-1}), w(g^{-1}))

are in `W`. For `g ≠ 1` this has the probability `t(W)`.

**Finite groups.** *For every `η > 0` and every finite group `G` with sufficiently many elements there is a set `B ⊂ G × G` whose density differs from `δ` by at most `η`, such that for each `g ≠ 1` there are at most `(t(W) + η)|G|²` pairs `(x, y)` with `(x, y), (gx, y), (gx, gy) ∈ B`.* For small `η` this is less than `(β^ℓ - ε/2)|G|²`, where `β` is the density of `B`. So here, too, only `g = 1` can be good.

This is the random set of M. Mandache (arXiv:1804.03972), with `a^{-1}b` as third coordinate. Choose `X_a, Y_b, Z_c`, for `a, b, c ∈ G`, independent and uniform in `[n]`, and let `(a, b) ∈ B` if `(X_a, Y_b, Z_{a^{-1}b}) ∈ W`. Then `|B|` has the expectation `δ|G|²`. The three pairs belong to the triples

    (X_x, Y_y, Z_{x^{-1}y}),    (X_{gx}, Y_y, Z_{x^{-1}g^{-1}y}),    (X_{gx}, Y_{gy}, Z_{x^{-1}y}).

The first two share `Y_y`, the last two share `X_{gx}`, the first and the third share `Z_{x^{-1}y}`, and for `g ≠ 1` the other three variables are different from these and from each other. So all three triples are in `W` with probability `t(W)`, and the expected number of pairs `(x, y)` is `t(W)|G|²`. Each of the `3|G|` variables changes this number by at most `2|G|`, and `|B|` by at most `|G|`. By McDiarmid's inequality the probability that the number for a given `g` exceeds its expectation by more than `η|G|²` is at most `exp(-η²|G|/6)`. The sum of these bounds over all `g` tends to 0 for `|G| -> ∞`, and the same inequality controls `|B|`. ∎
