---
rg: 2
id: a-t-menable-groups-have-no-one-way-machine-proof
kind: route
title: Running the machine moves a vector only a bounded distance in total, so all conjugates of S by powers of g move it little; a proper function of negative type then allows only finitely many conjugates, so a power of g commutes with S and the machine contracts to vectors fixed by a finite group
target: a-t-menable-groups-have-no-one-way-machine
requires:
  - calming-machines-reverse-in-finite-dimension
---

Let `Λ, θ, K` belong to the machine `(S, g)`.

**1.** Let `v` be a vector in a unitary representation of `G`, `E = E_S(v)`, `w_0 = v` and `w_(i+1) = g^(-1)Λw_i`. Then `E_S(w_i) ≤ θ^i E`, and `|gw_(i+1) - w_i| = |Λw_i - w_i| ≤ Kθ^i E`. So

    |g^k w_k - v| ≤ Σ_(i<k) |g^i(gw_(i+1) - w_i)| ≤ KE/(1 - θ).

For `s ∈ S` we have `|g^k s g^(-k)(g^k w_k) - g^k w_k| = |sw_k - w_k| ≤ θ^k E ≤ E`. Hence `|g^k s g^(-k)v - v| ≤ (2K/(1 - θ) + 1)E`. Put `C = 2K/(1 - θ) + 1`.

**2.** Let `ψ : G -> [0, ∞)` be a proper function that is conditionally of negative type, with `ψ(1) = 0`. For `t > 0` the function `e^(-tψ)` is positive definite (Schoenberg), so there are a unitary representation and a unit vector `v_t` with `⟨hv_t, v_t⟩ = e^(-tψ(h))` for `h ∈ G`. Then `|hv_t - v_t|^2 = 2(1 - e^(-tψ(h)))`. By part 1, for `h = g^k s g^(-k)`,

    1 - e^(-tψ(h)) ≤ C^2 Σ_(s' ∈ S) (1 - e^(-tψ(s'))).

Divide by `t` and let `t -> 0`: `ψ(g^k s g^(-k)) ≤ C^2 Σ_(s'∈S) ψ(s')` for all `k ≥ 0`. As `ψ` is proper, for each `s ∈ S` only finitely many elements `g^k s g^(-k)` are different, so some power `g^(m_s)`, `m_s ≥ 1`, commutes with `s`. Let `m` be the product of the `m_s`. Then `g^m` commutes with `A`.

*`A` is finite.* We have `w_m = g^(-m)Λ_m v` with `Λ_m = (g^(m-1)Λg^(-(m-1))) ... (gΛg^(-1))Λ`, a finite real combination of elements of `G` with coefficient sum `1`. By the proof of part 1, `|Λ_m v - v| = |g^m w_m - v| ≤ KE/(1 - θ)`. As `g^m` commutes with `S`, `E_S(Λ_m v) = E_S(g^(-m)Λ_m v) ≤ θ^m E`. So the vectors `Λ_m^i v`, `i = 0, 1, 2, ...`, converge to a vector `v'` with `E_S(v') = 0` and `|v - v'| ≤ C'E`, where `C' = K/((1 - θ)(1 - θ^m))`.
As `v'` is fixed by `A`, `|av - v| ≤ 2C'E_S(v)` for all `a ∈ A`, in every unitary representation of `G`. Apply this to the vectors `v_t` and let `t -> 0`: `ψ(a) ≤ 4C'^2 Σ_(s'∈S) ψ(s')` for all `a ∈ A`. As `ψ` is proper, `A` is finite.

*`gAg^(-1) = A`.* In `ℓ²(G/A)` the vector `δ_A` is fixed by `A`, so `g^(-1)δ_A` is too, that is, `gAg^(-1) ≤ A`; and `A` is finite.

*The converse.* A finite group has property (T), so this is the special case of Kazhdan subgroups in `calming-machines-reverse-in-finite-dimension`. The statement on the centralizer is clear. ∎
