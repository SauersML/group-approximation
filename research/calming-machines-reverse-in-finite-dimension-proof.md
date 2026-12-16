---
rg: 2
id: calming-machines-reverse-in-finite-dimension-proof
kind: route
title: Count the slow vectors; the machine cannot lose any, a finite number cannot grow for ever, and a square matrix and its adjoint have the same smallest singular value
target: calming-machines-reverse-in-finite-dimension
requires:
  - sofic-non-mf-witness
---

**Conventions.** `(S, g)` is a calming machine with `Λ, θ, K`, and `π_n` is as in the theorem. `o(1)` denotes numbers that tend to `0` with `n` and do not depend on the vector considered. `π_n` is extended linearly to finite combinations of group elements. `E^n_S(v)^2 = Σ_(s ∈ S) |π_n(s)v - v|^2 = ⟨Δ_n v, v⟩`.

**Step 0. The inequalities pass to `π_n`.** The maps `π_n` define a representation of `G` in the C*-algebra `∏ B(H_n)/⊕ B(H_n)`, hence a `*`-homomorphism from the full group C*-algebra `C*(G)`. The two inequalities of the definition say that the elements `K^2 Δ - (1-Λ)^*(1-Λ)` and `θ^2 Δ - Φ^* Δ Φ` of `C*(G)` are positive, where `Δ = Σ_(s∈S) (s-1)^*(s-1)` and `Φ = g^(-1)Λ`. So for all `v ∈ H_n`

    |π_n(Λ)v - v| ≤ K E^n_S(v) + o(1)|v|,      E^n_S(π_n(Φ)v) ≤ θ E^n_S(v) + o(1)|v|.      (1)

(Use `√(a + b) ≤ √a + √b`.) Also `|π_n(Φ)v| = |π_n(Λ)v| + o(1)|v|`.

**Step 1. Counting.** For `α > 0` let `N_n(α)` be the number of eigenvalues of `Δ_n` in `[0, α^2]`, with multiplicity. This is the largest dimension of a subspace `V ⊆ H_n` with `E^n_S(v) ≤ α|v|` for all `v ∈ V`. Choose `θ'` with `θ < θ' < 1`, and `α_0 > 0` with `Kα_0 < 1` and `θ/(1 - Kα_0) < θ'`. Fix `α ∈ (0, α_0]`, and let `V` be such a subspace of dimension `N_n(α)`. By (1), for `v ∈ V`

    |π_n(Φ)v| ≥ (1 - Kα - o(1))|v|,      E^n_S(π_n(Φ)v) ≤ (θα + o(1))|v| ≤ θ'α |π_n(Φ)v|

for all large `n`. So `π_n(Φ)` is injective on `V`, and `N_n(θ'α) ≥ N_n(α)`. The opposite inequality is clear. So `Δ_n` has no eigenvalue in `((θ'α)^2, α^2]` for all large `n`. Apply this to `α = α_0, θ'α_0, ..., θ'^k α_0`: for every `k` and all large `n` there is no eigenvalue in `((θ'^(k+1) α_0)^2, α_0^2]`. This is part 1.

**Step 2. The slow space.** By part 1 there are `β_n -> 0` such that `Δ_n` has no eigenvalue in `(β_n^2, α_0^2]` for all large `n`. Let `Q_n` be the spectral projection of `Δ_n` for `[0, β_n^2]`. Then for all `v`

    E^n_S(Q_n v) ≤ β_n |v|,      |(1 - Q_n)v| ≤ E^n_S(v)/α_0.      (2)

So unit vectors `v_n` are asymptotically fixed by `A` if and only if `E^n_S(v_n) -> 0`, if and only if `|(1 - Q_n)v_n| -> 0`.

**Step 3. The machine keeps the slow space.** Let `U_n = π_n(g)`; then `‖π_n(g^(-1)) - U_n^*‖ -> 0`. For a unit vector `v` in the range of `Q_n`, by (1) and (2) `|π_n(Λ)v - v| ≤ Kβ_n + o(1) = o(1)`, so `E^n_S(U_n^* v) ≤ E^n_S(π_n(Φ)v) + o(1) ≤ θβ_n + o(1) = o(1)`, and by (2) `|(1 - Q_n)U_n^* v| = o(1)`. So `‖(1 - Q_n)U_n^* Q_n‖ -> 0`.

*Here, and in Step 1, the finite dimension is used.* Let `T_n = Q_n U_n^* Q_n`, an operator on the finite-dimensional range of `Q_n`. If this range is `0` for some `n`, there is nothing to prove for these `n`. Since `|T_n v|^2 = |v|^2 - |(1 - Q_n)U_n^* v|^2` for `v` in the range, the smallest singular value of `T_n` tends to `1`. The adjoint `T_n^* = Q_n U_n Q_n` has the same smallest singular value, because `T_n` is a square matrix. So `‖(1 - Q_n)U_n Q_n‖ -> 0`.

Let `v_n` be asymptotically fixed by `A`. Then `|v_n - Q_n v_n| -> 0`, so `|(1 - Q_n)U_n v_n| -> 0` and `|(1 - Q_n)U_n^* v_n| -> 0`, and by Step 2 both sequences are asymptotically fixed by `A`. This is part 2. ∎

## The corollary

Let `ρ` be a homomorphism from `G` to an MF group. By composing it with an embedding we may assume that `ρ` maps `G` to the unitary group of `∏ M_(k_n)/⊕ M_(k_n)`. Choose unitary lifts `u_n(h)` of `ρ(h)`. Then `‖u_n(h)u_n(k) - u_n(hk)‖ -> 0`. On `H_n = M_(k_n)` with the norm `|m|^2 = Tr(m^*m)` let `π_n(h)m = u_n(h) m u_n(h)^*`. Since `‖π_n(h)π_n(k) - π_n(hk)‖ ≤ 2‖u_n(h)u_n(k) - u_n(hk)‖`, the theorem applies to `π_n`.

**1.** Suppose `ρ(z) ≠ 1`. As `z` is central of finite order, some eigenvalue `ζ ≠ 1` of `ρ(z)` has a spectral projection `e ≠ 0` that commutes with `ρ(G)`. Lift `e` to projections `e_n`, pass to the subsequence where `e_n ≠ 0`, and replace `M_(k_n)` by `e_n M_(k_n) e_n` and `u_n(h)` by the unitary part of `e_n u_n(h) e_n`; from now on `k_n` is the rank of `e_n`. So we may assume `‖u_n(z) - ζ‖ -> 0`. Let `v_n = u_n(x)/|u_n(x)|`. Since `|u_n(x)| = √k_n` and `|m| ≤ √k_n ‖m‖`, and `x` commutes with `A`, the `v_n` are asymptotically fixed by `A`.
By the theorem so are the `π_n(g)v_n`, that is, up to `o(1)`, the vectors `u_n(y)/√k_n`. Hence `|u_n(h)u_n(y)u_n(h)^* - u_n(y)|/√k_n -> 0`. If `z = [h, y] = hyh^(-1)y^(-1)`, the left side tends to `|ζ - 1| ≠ 0`, a contradiction. If `z = [y, y']` with `y' = hyh^(-1)`, then `u_n(y')` and `u_n(y)` differ by `o(1)` in the norm `|·|/√k_n`; so `u_n(y)u_n(y')u_n(y)^* u_n(y')^*` differs from `1` by `o(1)` in this norm, while it differs from `ζ` by `o(1)`. Again a contradiction.

**2.** Let `q` be the order of `y`, and suppose `ρ(y) ≠ 1`. Move the eigenvalues of `u_n(y)` to the nearest `q`-th roots of unity: there are unitaries `B_n` with `B_n^q = 1` and `‖B_n - u_n(y)‖ -> 0`, and `B_n ≠ 1` for infinitely many `n`; pass to these. Let `X_n = B_n - B_n^*` and let `r_n` be its rank. Since `q` is odd, `|ζ - ζ̄| ≥ 2 sin(π/q)` for every `q`-th root of unity `ζ ≠ 1`. So `r_n > 0` and `|X_n| ≥ 2 sin(π/q) √r_n`.

*Small rank does no harm.* If `‖u_n(k)X_n u_n(k)^* - ± X_n‖ -> 0`, then this matrix has rank at most `2r_n`, so its norm `|·|` is at most `√(2r_n) o(1) = o(1)|X_n|`.

Let `w_n = X_n/|X_n|`. As `y = gxg^(-1)` commutes with `gAg^(-1)`, the `w_n` are asymptotically fixed by `gAg^(-1)`, so the `π_n(g)^(-1)w_n` are asymptotically fixed by `A`, and by the theorem the `w_n` are asymptotically fixed by `A`. But `‖u_n(h)B_n u_n(h)^* - B_n^*‖ -> 0`, so `|π_n(h)w_n + w_n| -> 0`. This contradicts `|w_n| = 1`. ∎

## The special case and the first limit

*Kazhdan subgroups.* Let `A = ⟨S⟩` have property (T) and `gAg^(-1) ≤ A`. Let `κ > 0` with `E_S(v) ≥ κ|v - Pv|` in every unitary representation, where `P` is the projection to the `A`-fixed vectors, and let `M = (1/(2|S| + 1))(1 + Σ_(s∈S)(s + s^(-1)))`. There is `δ > 0` with `|M^k v - Pv| ≤ (1 - δ)^k |v - Pv|` in every unitary representation. Put `Λ = M^k`. The first inequality holds for every `k`, because `|av - v| ≤ ℓE_S(v)` for a product `a` of `ℓ` elements of `S ∪ S^(-1)`.
If `L` bounds the lengths of the elements `gsg^(-1)`, `s ∈ S`, as words in `S`, then `E_S(g^(-1)Λv)^2 = Σ_s |gsg^(-1)Λv - Λv|^2 ≤ |S| L^2 E_S(Λv)^2`, and `E_S(Λv) ≤ 2√|S| |Λv - Pv| ≤ 2√|S| (1 - δ)^k κ^(-1) E_S(v)`. For large `k` this gives the second inequality.

*The sofic group `W`.* It is `Cl(X) ⋊ V`, where `Γ = Z^3 ⋊ SL_3(Z)` and `α(v, B) = (2v, B)`, an injective endomorphism whose image has index 8. (What follows uses only that `Γ` is a Kazhdan group and `α` is injective and not surjective; the soficity of `W` also uses that `Γ` is residually finite and the index is finite.) Further, `V` is its ascending HNN extension with `tγt^(-1) = α(γ)`, `X = V/Γ`, and `Cl(X)` is generated by a central involution `ε ≠ 1` and involutions `c_p`, `p ∈ X`, with `[c_p, c_q] = ε` for `p ≠ q`. By the special case `(S, t)` is a calming machine for a finite generating set `S` of `Γ`. The lamp `x = c_Γ` commutes with `Γ`, `y = txt^(-1) = c_(tΓ)`, and for `h ∈ Γ \ α(Γ)` we have `hyh^(-1) = c_(htΓ) ≠ y`, so `[y, hyh^(-1)] = ε`. By `sofic-non-mf-witness` the group `W` is sofic. ∎
