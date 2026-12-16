---
rg: 2
id: relative-rokhlin-lemma-fails-for-co-induced-actions-proof
kind: route
title: Approximately equivariant maps from a power of the torus to the torus are integer combinations of the coordinates, and none of them is invariant under an infinite group of translations
target: relative-rokhlin-lemma-fails-for-co-induced-actions
requires: []
---

## 0. Setting

`T = R/Z`, `X = T^n` with Haar measure `μ`, `n >= 3`, and `e(r) = exp(2πir)`. For `k ∈ Z^n` let `χ_k(x) = e(k·x)`. An element `(g, t)` of `Δ = SL_n(Z) × A` acts on `X` by `x -> gx`.

*The co-induced action.* As in Bowen and Tucker-Drob, let `Z` be the space of all `z : Δ -> X` with `z(δh) = h^{-1}z(δ)` for `h ∈ Γ`, where `Δ` acts by `(δz)(δ') = z(δ^{-1}δ')`. Such a `z` is determined by the points `x_s = z(1, s)`, `s ∈ A`, and

    ((g, t)z)(1, s) = z(g^{-1}, t^{-1}s) = z((1, t^{-1}s)(g^{-1}, 1)) = g x_{t^{-1}s}.

So `b = CInd(a|Γ)` is the action of `Δ` on `Y = X^A`, with the product measure `ν`, by `((g, t)y)_s = g y_{t^{-1}s}`.

*Characters of `Y`.* They are `χ_κ(y) = e(Σ_s κ_s·y_s)` for functions `κ : A -> Z^n` with finite support. They are an orthonormal basis of `L²(Y)`. For `δ ∈ Δ` and a function `F` put `(δF)(y) = F(δ^{-1}y)`. For `δ = (g, t)` and `h = (g^{-1})^T`

    δχ_κ = χ_{κ'}  with  κ'_s = hκ_{t^{-1}s},        and        δχ_k = χ_{hk}  on X.        (1)

If `g` runs through `SL_n(Z)`, so does `h`. For `p : A -> Z` with finite support and `k ∈ Z^n` let `p ⊗ k` be the function `s -> p(s)k`.

## 1. If `A` is locally finite, `a` is weakly contained in `b`

Let a finite subset of `Δ` be given. The `A`-parts of its elements lie in a finite subgroup `A_0` of `A`. Let `θ(y) = Σ_{s ∈ A_0} y_s`. Then `θ` maps `ν` to `μ`, and `θ((g, t)y) = gθ(y)` for `t ∈ A_0`. So `a` restricted to `SL_n(Z) × A_0` is a factor of the restriction of `b`, and every partition of `X` is imitated exactly by its preimage under `θ`.

## 2. If `A` is not locally finite, `a` is not weakly contained in `b`

Let `t_1, ..., t_r ∈ A` generate an infinite subgroup. Suppose that `a` is weakly contained in `b`. We prove part 2 of the theorem at the same time. For this let `s_Δ` be the Bernoulli shift of `Δ` on `[0,1]^Δ` and suppose only that `a` is weakly contained in `b × c`, where either `c` is the trivial action on one point, or `c = CInd(s_Δ|Γ)`. Let `W` be the space of `c`.

*Why this gives part 2.* The action `a' = a × s_Δ` is essentially free. It is ergodic, even on `Γ`, since `a|Γ` is ergodic and `s_Δ|Γ` is a Bernoulli shift, hence mixing. If `a'` is weakly contained in `CInd(a'|Γ)`, so is its factor `a`; and `CInd(a'|Γ) = b × CInd(s_Δ|Γ)`.

**2.1. Approximately equivariant maps.** There are measurable maps `θ_m : Y × W -> X`, `m = 1, 2, ...`, such that for every `δ = (g, t) ∈ Δ`, every `k ∈ Z^n` and `F_{m,k} = χ_k ∘ θ_m`
- (i) `F_{m,k+l} = F_{m,k}F_{m,l}` and `|F_{m,k}| = 1`,
- (ii) `||δF_{m,k} - F_{m,hk}||_2 -> 0` with `h = (g^{-1})^T`,
- (iii) `∫ F_{m,k} -> 0` if `k ≠ 0`.

*Proof.* Cut `X` into cubes of side `1/m`, and choose a centre for each cube. Let `φ(x)` be the centre of the cube of `x`. Let `D_m` be finite subsets of `Δ` that contain 1 and increase to `Δ`. By weak containment (in the form of arXiv:1105.0648, page 2) there is a measurable map `θ_m` from `Y × W` to the set of centres such that the joint distributions of `(φ(δx))_{δ ∈ D_m}` and of `(θ_m(δy))_{δ ∈ D_m}` differ by at most `1/m` in total variation. (Values that are not centres are sent to a fixed centre; this does not increase the distance.) Now (i) is clear, since `θ_m(y)` is a point of `X`. The distribution of `θ_m` is close to that of `φ`, which converges to `μ`; this is (iii). For all `x` the distance from `φ(δx)` to `δφ(x)` is at most `C/m`, where `C` depends only on `δ` and `n`. So the distance from `θ_m(δy)` to `δθ_m(y)` is at most `C/m` outside a set of measure `1/m`. Apply this to `δ^{-1}`: `F_{m,k}(δ^{-1}y)` is close to `χ_k(δ^{-1}θ_m(y)) = χ_{hk}(θ_m(y))`. This is (ii). ∎

**2.2. The first coordinate.** Let `L = {h ∈ SL_n(Z) : he_1 = e_1}`. It is the semidirect product of `SL_{n-1}(Z)` and the group `U ≅ Z^{n-1}` of the matrices with first row `(1, v)` that agree with the identity in all other rows. For `n >= 3` the pair `(L, U)` has relative property (T) (Kazhdan; Margulis; Burger): for every `ε > 0` there are a finite `S ⊂ L` and `η > 0` such that in every unitary representation of `L` a unit vector that is moved by less than `η` by each element of `S` has distance less than `ε` from a `U`-invariant vector. This form follows from the usual definition: `U` is normal in `L`, so the complement of the `U`-invariant vectors is `L`-invariant, and one applies the definition there.

Let `L` act on `L²(Y × W)`, where `h ∈ L` acts through `g = (h^{-1})^T`. We claim that the `U`-invariant vectors are the closed span of the functions `χ_{p ⊗ e_1}`, `p : A -> Z` with finite support. For `L²(Y)`: `U` permutes the characters, so the invariant vectors live on finite orbits. The matrix with first row `(1, v)` sends `(k_1, k')` to `(k_1 + v·k', k')`. So the orbit of `κ` is finite if and only if all `κ_s` are in `Ze_1`, and then `χ_κ` is fixed. If `c = CInd(s_Δ|Γ)`, then `c|Γ` is a product of Bernoulli shifts of `Γ` over free `Γ`-sets. So the space `L²_0(W)` of functions with integral 0 is a multiple of the regular representation of `U`, which is infinite and torsion-free, and so is `L²(Y) ⊗ L²_0(W)`. It contains no nonzero `U`-invariant vector. This proves the claim.

Let `𝒜` be the σ-algebra generated by the first coordinates of all `y_s`, `s ∈ A`. The span above is the space of all `𝒜`-measurable functions in `L²(Y × W)`. Let `F_m = F_{m,e_1}` and let `G_m` be the conditional expectation of `F_m` on `𝒜`. By (ii), `||hF_m - F_m||_2 -> 0` for every `h ∈ L`. So by relative property (T)

    ||F_m - G_m||_2 -> 0,        |G_m| <= 1,        G_m = Σ_p c_m(p) χ_{p ⊗ e_1},        Σ_p |c_m(p)|² -> 1.        (2)

**2.3. One coefficient carries everything.** Choose `h_2, h_3 ∈ SL_n(Z)` with `h_2e_1 = e_2` and `h_3e_1 = e_1 + e_2`. By (1), (2) and (ii)

    F_{m,e_2} - G'_m -> 0,          G'_m = Σ_p c_m(p) χ_{p ⊗ e_2},
    F_{m,e_1+e_2} - G''_m -> 0,     G''_m = Σ_p c_m(p) χ_{p ⊗ (e_1+e_2)}

in `L²`. Since `|F_m| = 1` and `|G'_m| <= 1`,

    ||F_m F_{m,e_2} - G_mG'_m||_2 <= ||F_{m,e_2} - G'_m||_2 + ||F_m - G_m||_2 -> 0.

By (i), `F_mF_{m,e_2} = F_{m,e_1+e_2}`. So `G_mG'_m - G''_m -> 0` in `L²`. The functions `G_m` and `G'_m` depend on the first and on the second coordinates, so `G_mG'_m = Σ_{p,q} c_m(p)c_m(q) χ_{p⊗e_1 + q⊗e_2}`, a sum over different characters. In `G''_m` only the characters with `p = q` occur. Hence

    Σ_{p ≠ q} |c_m(p)|²|c_m(q)|² -> 0,    that is,    (Σ_p |c_m(p)|²)² - Σ_p |c_m(p)|⁴ -> 0.

With (2) we get `Σ_p |c_m(p)|⁴ -> 1`, and `max_p |c_m(p)|² >= Σ_p |c_m(p)|⁴ / Σ_p |c_m(p)|² -> 1`. Let `p_m` be a place where the maximum is attained. Then

    ||F_m - c_m(p_m)χ_{p_m ⊗ e_1}||_2 -> 0,        |c_m(p_m)| -> 1.        (3)

By (iii), `c_m(0) = ∫ G_m = ∫ F_m -> 0`. So `p_m ≠ 0` for large `m`.

**2.4. The end.** The elements `(1, t_j)` act trivially on `X`. So `||(1, t_j)F_m - F_m||_2 -> 0` by (ii). By (1), `(1, t_j)χ_{p_m ⊗ e_1} = χ_{t_jp_m ⊗ e_1}`, where `(t_jp)(s) = p(t_j^{-1}s)`. Two different characters have distance `√2`. So by (3), `t_jp_m = p_m` for `j = 1, ..., r` and all large `m`. Then the support of `p_m` is invariant under left translation by the infinite group generated by `t_1, ..., t_r`. But it is finite and not empty. This is a contradiction. ∎

## 3. The question of Kechris

If `A` is amenable, the action of `Δ` on `Δ/Γ = A` is amenable. Take `A = Z`. By Section 2 the actions `a` and `a'` are not weakly contained in the actions that are co-induced from their restrictions to `Γ`.

*Test against the known theorem.* Bowen and Tucker-Drob prove that `b × b_0` weakly contains `a` if `b_0` is a free action of `Z`, made into an action of `Δ`. The proof above does not contradict this: `U` acts trivially on the space of `b_0`, so `L²(Y) ⊗ L²(b_0)` has many more `U`-invariant vectors, and the coefficients `c_m(p)` in (2) become functions on the space of `b_0`. The conclusion is then that `p_m` is a function of the point of `b_0`, and it can be the indicator function of one element of `Z` that moves with the point.

## 4. Normal subgroups: when the containment can fail

This section is due to the reviewer of this page. Let `Γ` be a normal subgroup of `Δ` with infinite amenable quotient `Q`, and let `a` be an action of `Δ` on `(X, μ)` such that `a|Γ` is not strongly ergodic. Then `a` is weakly contained in `CInd(a|Γ)`.

*If `a|Γ` is ergodic,* then by Abért and Weiss (*Bernoulli actions are weakly contained in any free action*, arXiv:1103.1063) `a|Γ` weakly contains its product with a trivial action, and the statement is Corollary 5.3 of arXiv:1105.0648.

*If `a|Γ` is not ergodic,* let `X_1` be a `Γ`-invariant set with `0 < μ(X_1) < 1`. We use the space `Z` of Section 0, with `z(δh) = h^{-1}z(δ)`. Whether `z(δ)` is in `X_1` depends only on the coset `δΓ`. This gives a factor map `z -> ω(z)` onto the Bernoulli shift of `Q` on `{0,1}^Q`, which is essentially free. Let finitely many elements of `Δ` and `ε > 0` be given. By the Rokhlin lemma for the amenable group `Q` there is a measurable map `J : {0,1}^Q -> Q` such that `J(qω) = qJ(ω)` outside a set of measure `ε`, for the images `q` of the given elements (compare arXiv:1105.0648, Theorem 3.1). For `c ∈ Q` the map `J_c(ω) = J(ω)c` has the same property. Put

    θ_c(z) = δz(δ)    for any δ with δΓ = J_c(ω(z)).

This does not depend on the choice of `δ`, since `δh·z(δh) = δz(δ)`. If `J_c(ω(δ_1z)) = δ_1J_c(ω(z))`, then `θ_c(δ_1z) = δ_1δ·z(δ_1^{-1}δ_1δ) = δ_1θ_c(z)`. The law of `θ_c` tends to `μ` if `c` leaves all finite sets: `J` depends, up to a small error, on finitely many coordinates and has finitely many values, so for most `c` the point `z(δ)` is almost independent of `J`, and `δz(δ)` has the law `μ` for fixed `δ`. So `a` is weakly contained in `CInd(a|Γ)`. ∎
