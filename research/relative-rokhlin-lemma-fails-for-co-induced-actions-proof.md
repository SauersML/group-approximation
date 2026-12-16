---
rg: 2
id: relative-rokhlin-lemma-fails-for-co-induced-actions-proof
kind: route
title: Approximately equivariant maps from a power of the torus to the torus are integer combinations of the coordinates, and none of them is invariant under an infinite group of translations
target: relative-rokhlin-lemma-fails-for-co-induced-actions
requires: []
---

## 0. Setting

`T = R/Z`, `X = T^n` with Haar measure `μ`, `n >= 3`, and `e(r) = exp(2πir)`. We fix the homomorphism from `Γ` onto `SL_n(Z)`, and for `g ∈ Γ` we write `gx`, `g^{-1}`, `(g^{-1})^T` for the action of its image, the inverse of its image, and so on. For `k ∈ Z^n` let `χ_k(x) = e(k·x)`. An element `(g, t)` of `Δ = Γ × A` acts on `X` by `x -> gx`.

*The co-induced action.* As in Bowen and Tucker-Drob, let `Z` be the space of all `z : Δ -> X` with `z(δh) = h^{-1}z(δ)` for `h ∈ Γ`, where `Δ` acts by `(δz)(δ') = z(δ^{-1}δ')`. Such a `z` is determined by the points `x_s = z(1, s)`, `s ∈ A`, and

    ((g, t)z)(1, s) = z(g^{-1}, t^{-1}s) = z((1, t^{-1}s)(g^{-1}, 1)) = g x_{t^{-1}s}.

So `b = CInd(a|Γ)` is the action of `Δ` on `Y = X^A`, with the product measure `ν`, by `((g, t)y)_s = g y_{t^{-1}s}`.

*Characters of `Y`.* They are `χ_κ(y) = e(Σ_s κ_s·y_s)` for functions `κ : A -> Z^n` with finite support. They are an orthonormal basis of `L²(Y)`. For `δ ∈ Δ` and a function `F` put `(δF)(y) = F(δ^{-1}y)`. For `δ = (g, t)` and `h = (g^{-1})^T`

    δχ_κ = χ_{κ'}  with  κ'_s = hκ_{t^{-1}s},        and        δχ_k = χ_{hk}  on X.        (1)

If `g` runs through `Γ`, then `h` runs through `SL_n(Z)`. For `p : A -> Z` with finite support and `k ∈ Z^n` let `p ⊗ k` be the function `s -> p(s)k`.

## 1. If `A` is locally finite, `a` is weakly contained in `b`

Let a finite subset of `Δ` be given. The `A`-parts of its elements lie in a finite subgroup `A_0` of `A`. Let `θ(y) = Σ_{s ∈ A_0} y_s`. Then `θ` maps `ν` to `μ`, and `θ((g, t)y) = gθ(y)` for `t ∈ A_0`. So `a` restricted to `Γ × A_0` is a factor of the restriction of `b`, and every partition of `X` is imitated exactly by its preimage under `θ`.

## 2. If `A` is not locally finite, `a` is not weakly contained in `b`

Let `t_1, ..., t_r ∈ A` generate an infinite subgroup. Suppose that `a` is weakly contained in `b`. We prove part 2 of the theorem at the same time. For this let `s_Δ` be the Bernoulli shift of `Δ` on `[0,1]^Δ` and suppose only that `a` is weakly contained in `b × c`, where either `c` is the trivial action on one point, or `c = CInd(s_Δ|Γ)`. Let `W` be the space of `c`.

*Why this gives part 2.* The action `a' = a × s_Δ` is essentially free. It is ergodic, even on `Γ`, since `a|Γ` is ergodic and `s_Δ|Γ` is a Bernoulli shift of the infinite group `Γ`, hence mixing. If `a'` is weakly contained in `CInd(a'|Γ)`, so is its factor `a`; and `CInd(a'|Γ) = b × CInd(s_Δ|Γ)`.

**2.1. Approximately equivariant maps.** There are measurable maps `θ_m : Y × W -> X`, `m = 1, 2, ...`, such that for every `δ = (g, t) ∈ Δ`, every `k ∈ Z^n` and `F_{m,k} = χ_k ∘ θ_m`
- (i) `F_{m,k+l} = F_{m,k}F_{m,l}` and `|F_{m,k}| = 1`,
- (ii) `||δF_{m,k} - F_{m,hk}||_2 -> 0` with `h = (g^{-1})^T`,
- (iii) `∫ F_{m,k} -> 0` if `k ≠ 0`.

*Proof.* Cut `X` into cubes of side `1/m`, and choose a centre for each cube. Let `φ(x)` be the centre of the cube of `x`. Let `D_m` be finite subsets of `Δ` that contain 1 and increase to `Δ`. By weak containment (in the form of arXiv:1105.0648, page 2) there is a measurable map `θ_m` from `Y × W` to the set of centres such that the joint distributions of `(φ(δx))_{δ ∈ D_m}` and of `(θ_m(δy))_{δ ∈ D_m}` differ by at most `1/m` in total variation. (Values that are not centres are sent to a fixed centre; this does not increase the distance.) Now (i) is clear, since `θ_m(y)` is a point of `X`. The distribution of `θ_m` is close to that of `φ`, which converges to `μ`; this is (iii). For all `x` the distance from `φ(δx)` to `δφ(x)` is at most `C/m`, where `C` depends only on `δ` and `n`. So the distance from `θ_m(δy)` to `δθ_m(y)` is at most `C/m` outside a set of measure `1/m`. Apply this to `δ^{-1}`: `F_{m,k}(δ^{-1}y)` is close to `χ_k(δ^{-1}θ_m(y)) = χ_{hk}(θ_m(y))`. This is (ii). ∎

**2.2. The first coordinate.** For `i = 1, ..., n-1` let `H_i ≅ SL_2(Z)` be the group of the matrices in `SL_n(Z)` that act on the coordinates `i` and `i+1` and are the identity on the others. It is closed under inverse transposes. Let `K_i ⊂ Γ` be its preimage. Let `Ω_i` be the set of all `κ` such that for some `s ∈ A` the coordinates `i` and `i+1` of `κ_s` are not both 0.

**Lemma.** `K_i` has no almost invariant unit vectors in the closed span of the `χ_κ`, `κ ∈ Ω_i`, and none in `L²(Y) ⊗ L²_0(W)`, where `L²_0(W)` is the space of functions with integral 0.

*Proof.* On the first space `K_i` acts through `H_i`, by permutations of the characters. An element of `H_i` that fixes `κ ∈ Ω_i` fixes a nonzero vector of `Z^2`. The stabilizer of such a vector in `SL_2(Z)` is infinite cyclic. So the space is a direct sum of representations `ℓ²(H_i/C)` with amenable `C`, and it is weakly contained in the regular representation of `H_i`. Since `SL_2(Z)` is not amenable, there are no almost invariant vectors. If `c` is trivial, `L²_0(W) = 0`. If `c = CInd(s_Δ|Γ)`, then `c|Γ` is a product of Bernoulli shifts of `Γ`. Such a shift permutes an orthonormal basis of its `L²_0` with finite stabilizers `E`, and `ℓ²(Γ/E) ⊂ ℓ²(Γ)`. So `L²_0(W)` is contained in a multiple of the regular representation of `Γ`, and also of `K_i`. By Fell's absorption principle the same is true for `L²(Y) ⊗ L²_0(W)`. Since `K_i` is not amenable, there are no almost invariant vectors. ∎

Now let `i >= 2`. For `g ∈ K_i` we have `h = (g^{-1})^T ∈ H_i`, so `he_1 = e_1`, and `||(g,1)F_{m,e_1} - F_{m,e_1}||_2 -> 0` by (ii). By the lemma, the projections of `F_m = F_{m,e_1}` to the two spaces of the lemma tend to 0, for `i = 2, ..., n-1`. The characters `χ_κ` that lie in no `Ω_i` with `i >= 2` are the `χ_{p ⊗ e_1}`, where `p : A -> Z` has finite support.

Let `𝒜` be the σ-algebra generated by the first coordinates of all `y_s`, `s ∈ A`. The closed span of the `χ_{p ⊗ e_1}` is the space of all `𝒜`-measurable functions in `L²(Y × W)`. Let `G_m` be the conditional expectation of `F_m` on `𝒜`. We have shown

    ||F_m - G_m||_2 -> 0,        |G_m| <= 1,        G_m = Σ_p c_m(p) χ_{p ⊗ e_1},        Σ_p |c_m(p)|² -> 1.        (2)

**2.3. One coefficient carries everything.** Choose elements of `Γ` for which the matrices `h_2, h_3` in (1) satisfy `h_2e_1 = e_2` and `h_3e_1 = e_1 + e_2`. By (1), (2) and (ii)

    F_{m,e_2} - G'_m -> 0,          G'_m = Σ_p c_m(p) χ_{p ⊗ e_2},
    F_{m,e_1+e_2} - G''_m -> 0,     G''_m = Σ_p c_m(p) χ_{p ⊗ (e_1+e_2)}

in `L²`. Since `|F_m| = 1` and `|G'_m| <= 1`,

    ||F_m F_{m,e_2} - G_mG'_m||_2 <= ||F_{m,e_2} - G'_m||_2 + ||F_m - G_m||_2 -> 0.

By (i), `F_mF_{m,e_2} = F_{m,e_1+e_2}`. So `G_mG'_m - G''_m -> 0` in `L²`. We have `G_mG'_m = Σ_{p,q} c_m(p)c_m(q) χ_{p⊗e_1 + q⊗e_2}`, a sum over different characters, and in `G''_m` only the characters with `p = q` occur. So the inner product of `G_mG'_m` with `G''_m` is `Σ_p c_m(p)²·conj(c_m(p))`. It tends to 1, since `||G''_m||_2² = Σ_p |c_m(p)|² -> 1`. Hence

    1 <- |Σ_p c_m(p)²·conj(c_m(p))| <= max_p |c_m(p)| · Σ_p |c_m(p)|²,

and `max_p |c_m(p)| -> 1`. Let `p_m` be a place where the maximum is attained. Then

    ||F_m - c_m(p_m)χ_{p_m ⊗ e_1}||_2 -> 0,        |c_m(p_m)| -> 1.        (3)

By (iii), `c_m(0) = ∫ G_m = ∫ F_m -> 0`. So `p_m ≠ 0` for large `m`. (Also `c_m(p_m) -> 1`, since `|c_m(p_m)|²c_m(p_m)` has the same limit 1 as the sum above. With (ii) it follows that `θ_m` is close in measure to `y -> Σ_s p_m(s)y_s`. We do not need this.)

**2.4. The end.** The elements `(1, t_j)` act trivially on `X`. So `||(1, t_j)F_m - F_m||_2 -> 0` by (ii). By (1), `(1, t_j)χ_{p_m ⊗ e_1} = χ_{t_jp_m ⊗ e_1}`, where `(t_jp)(s) = p(t_j^{-1}s)`. Two different characters have distance `√2`. So by (3), `t_jp_m = p_m` for `j = 1, ..., r` and all large `m`. Then the support of `p_m` is invariant under left translation by the infinite group generated by `t_1, ..., t_r`. But it is finite and not empty. This is a contradiction. ∎

**2.5. Strong ergodicity.** `a|Γ` and `a'|Γ` are strongly ergodic. The argument of the lemma shows that `K_i` has no almost invariant unit vectors in the span of the characters `χ_k` of `X` for which `k_i, k_{i+1}` are not both 0, `i = 1, ..., n-1`. Each `k ≠ 0` is of this kind for some `i`. So `Γ` has no almost invariant unit vectors in `L²_0(X)`. For `a'` one adds `L²(X) ⊗ L²_0(s_Δ)`, which is contained in a multiple of the regular representation of `Γ`.

## 3. The question of Kechris

If `A` is amenable, the action of `Δ` on `Δ/Γ = A` is amenable. Take `A = Z`. By Section 2 the actions `a` and `a'` are not weakly contained in the actions that are co-induced from their restrictions to `Γ`.

*Test against the known theorem.* Bowen and Tucker-Drob prove that `b × b_0` weakly contains `a` if `b_0` is a free action of `Z`, made into an action of `Δ`. The proof above does not contradict this: `Γ` acts trivially on the space of `b_0`, so `L²(Y) ⊗ L²(b_0)` has many more vectors that are invariant under all `K_i`, `i >= 2`, and the coefficients `c_m(p)` in (2) become functions on the space of `b_0`. The conclusion is then that `p_m` is a function of the point of `b_0`, and it can be the indicator function of one element of `Z` that moves with the point.

## 4. Normal subgroups: when the containment can fail

This section is due to the first reviewer of this page. Let `Γ` be a normal subgroup of `Δ` with infinite amenable quotient `Q`, and let `a` be an action of `Δ` on `(X, μ)` such that `a|Γ` is not strongly ergodic. Then `a` is weakly contained in `CInd(a|Γ)`.

*If `a|Γ` is ergodic,* then by Abért and Weiss (*Bernoulli actions are weakly contained in any free action*, arXiv:1103.1063) `a|Γ` weakly contains its product with a trivial action, and the statement is Corollary 5.3 of arXiv:1105.0648.

*If `a|Γ` is not ergodic,* let `X_1` be a `Γ`-invariant set with `0 < μ(X_1) < 1`. We use the space `Z` of Section 0, with `z(δh) = h^{-1}z(δ)`. Whether `z(δ)` is in `X_1` depends only on the coset `δΓ`. This gives a factor map `z -> ω(z)` onto the Bernoulli shift of `Q` on `{0,1}^Q`, which is essentially free. Let finitely many elements of `Δ` and `ε > 0` be given. By the Rokhlin lemma for the amenable group `Q` there is a measurable map `J : {0,1}^Q -> Q` such that `J(qω) = qJ(ω)` outside a set of measure `ε`, for the images `q` of the given elements (compare arXiv:1105.0648, Theorem 3.1). For `c ∈ Q` the map `J_c(ω) = J(ω)c` has the same property. Put

    θ_c(z) = δz(δ)    for any δ with δΓ = J_c(ω(z)).

This does not depend on the choice of `δ`, since `δh·z(δh) = δz(δ)`. If `J_c(ω(δ_1z)) = δ_1J_c(ω(z))`, then `θ_c(δ_1z) = δ_1δ·z(δ_1^{-1}δ_1δ) = δ_1θ_c(z)`. The law of `θ_c` tends to `μ` if `c` leaves all finite sets: for `η > 0` there is a map `J'` that depends only on the coordinates in a finite set `S`, has values in a finite set `P`, and differs from `J` with probability at most `η`. If `Pc ∩ S = ∅`, then, given `J' = p`, the point `z(δ)` with `δΓ = pc` still has the law `μ`, and so has `δz(δ)`. So the law of `θ_c` differs from `μ` by at most `η`. So `a` is weakly contained in `CInd(a|Γ)`. ∎
