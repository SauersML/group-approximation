---
rg: 2
id: yes-no-games-that-need-infinity-have-a-gap-proof
kind: route
title: Cut a finite piece out of a best strategy on a small projection in free position; what is left cannot be better than the best
target: yes-no-games-that-need-infinity-have-a-gap
requires: []
---

`|x|^2 = τ(x*x)` in a tracial algebra, and `|.|_HS` is the Hilbert-Schmidt norm for operators on a Hilbert space. For selfadjoint `T` let `sgn(T)` be 1 on the spectral subspace of `[0, ∞)` and -1 on the rest. For a selfadjoint contraction `T`

`|sgn(T) - T| ≤ |1 - T^2|`,   (1)

because `1 - |t| ≤ 1 - t^2` for `|t| ≤ 1`. The same holds in the Hilbert-Schmidt norm on a finite-dimensional space.

Best strategies exist: the traces on the full group C*-algebra of the free product of `n` copies of `Z_2` form a compact set, and `F` is continuous on it.

## 1. A best strategy loses only quadratically

Let `X` be a best strategy in a finite von Neumann algebra `M` with trace `τ`, and let `G_i = b_i + Σ_j r_ijX_j`. As `X_i` is a best choice when the others are fixed, `τ(X_iG_i) = τ(|G_i|)`. By the equality case of the Cauchy-Schwarz inequality `X_iG_i = |G_i|`. So `X_i` and `G_i` commute. Also `‖G_i‖ ≤ R_i`.

**Lemma 1.** *For all symmetries `Y_1, ..., Y_n` in `M`: `F(Y) ≥ F(X) - Σ_i R_i |Y_i - X_i|^2`.*

*Proof.* Let `D_i = Y_i - X_i`. Then `F(Y) - F(X) = Σ_i τ(D_iG_i) + Σ_{ij} r_ijτ(D_iD_j)`, where the last sum is over the edges. From `Y_i^2 = 1` we get `X_iD_i + D_iX_i = -D_i^2`. As `G_i` commutes with `X_i`,

`τ(D_iG_i) = (1/2) τ((X_iD_i + D_iX_i) X_iG_i) = -(1/2) τ(D_i^2 X_iG_i) ≥ -(1/2) R_i|D_i|^2`.

The last sum is at least `-(1/2) Σ_{ij} |r_ij| (|D_i|^2 + |D_j|^2) ≥ -(1/2) Σ_i R_i|D_i|^2`. ∎

## 2. Finite pieces on a small free projection

Let `X, N` be as in the claim, and let `e` be a projection of rank `r ≥ 1` on `L^2(N, τ)`. As `N` is dense in `L^2(N, τ)`, we can approximate `e` in the Hilbert-Schmidt norm by projections of rank `r` whose range lies in `N`, and both sides of the claimed inequality depend continuously on `e`. So let `η_1, ..., η_r` in `N` be an orthonormal basis of the range of `e`, that is, `τ(η_k*η_l) = δ_kl`.

Let `M = N * L(F_2)` with the free product trace. It is a II_1 factor. For each `ε` in `(0, 1)` there is a projection `p` in `L(F_2)` with `τ(p) = ε`. It is free from `N`. So for `y` in `N`

`|yp|^2 = ε|y|^2`,  and  `|pyp|^2 = ε^2|y|^2` if `τ(y) = 0`.   (2)

Fix `e` and let `ε -> 0`. All constants in `O(.)` may depend on `e` and `X`. On matrices over `M` we use the trace `Tr ⊗ τ`.

Let `V_0 = (η_1p, ..., η_rp)`, a row over `M`. The entries of `V_0*V_0 - 1_r ⊗ p` are `p(η_k*η_l - δ_kl)p`, so its norm `|.|` is `O(ε)` by (2). Let `V_0 = V|V_0|` be the polar decomposition. If `rε < 1`, we can extend `V` in the finite factor `M_{r+1}(M)` to a partial isometry with `V*V = 1_r ⊗ p` and `VV* = q ≤ 1` in `M`. As `|1 - t| ≤ |1 - t^2|` for `t ≥ 0`,

`|V - V_0| = |1_r ⊗ p - |V_0|| ≤ |1_r ⊗ p - V_0*V_0| = O(ε)`.

So `q` is a projection in `M` with `τ(q) = rε`.

Let `X` be one of the `X_i`, and let `x = eXe`, an `r × r` matrix with the entries `x_kl = τ(η_k*Xη_l)`. The `l`-th entry of `XV_0 - V_0(x ⊗ p)` is `((1 - e)Xη_l)p`, where `(1 - e)Xη_l = Xη_l - Σ_k x_klη_k` is in `N`. By (2)

`|XV_0 - V_0(x ⊗ p)|^2 = ε t`,  `t = |(1 - e)Xe|_HS^2`.

Multiply on the left by `V_0*`: the entries of `V_0*(XV_0 - V_0(x ⊗ p))` are `pη_k*((1 - e)Xη_l)p` with `τ(η_k*(1 - e)Xη_l) = 0`, so its norm is `O(ε)`. Replacing `V_0` by `V` changes these expressions by `O(ε)`. Hence

`|(1 - q)Xq|^2 ≤ ε t + O(ε^{3/2})`,  `|qXq - V(x ⊗ p)V*| = O(ε)`.   (3)

## 3. Cutting

For each `i` let `Z_i = sgn(eX_ie)`, a symmetry in the `r × r` matrices, and

`Y_i = Y'_i + Y''_i`,  `Y'_i = sgn((1 - q)X_i(1 - q))` in `(1 - q)M(1 - q)`,  `Y''_i = V(Z_i ⊗ p)V*` in `qMq`.

This is a symmetry in `M`. Write `X = X_i` and `t = t_i`.

*The part outside `q`.* Let `a = (1 - q)Xq` and `T = (1 - q)X(1 - q)`. In the corner `1 - T^2 = aa*`. As `‖a‖ ≤ 1`, (1) gives `|Y' - T| ≤ |aa*| ≤ |a|`.

*The part inside `q`.* On the range of `e`, `1 - (eXe)^2 = eX(1 - e)Xe`, so (1) gives `|Z - eXe|_HS ≤ |(1 - e)Xe|_HS = t^{1/2}`. By (3) `|Y'' - qXq| ≤ (εt)^{1/2} + O(ε)`.

*Together.* The blocks are orthogonal, so by (3)

`|Y - X|^2 = |Y' - T|^2 + |Y'' - qXq|^2 + 2|a|^2 ≤ 4εt + O(ε^{3/2})`.

By Lemma 1

`F(Y) ≥ v_inf - 4ε Σ_i R_it_i - O(ε^{3/2})`.

On the other hand `Y` is a direct sum. With normalized traces on both parts, `F(Y) = (1 - rε)F(Y') + rεF(Y'')`. Here `F(Y') ≤ v_inf`, and `F(Y'') = F(Z) ≤ v_fin`. So

`v_inf - 4ε Σ_i R_it_i - O(ε^{3/2}) ≤ (1 - rε)v_inf + rε v_fin`.

Subtract, divide by `rε`, and let `ε -> 0`:

`v_inf - v_fin ≤ (4/r) Σ_i R_it_i`. ∎

## 4. The consequences

The first is clear. For the second let `e_k` be the projection onto `V_k`, which is a finite-dimensional subspace of `N` and so of `L^2(N, τ)`. Since `X_iV_k` lies in `V_{k+1}`, the operator `(1 - e_k)X_ie_k` has rank at most `dim V_{k+1} - dim V_k` and norm at most 1. So its Hilbert-Schmidt norm squared, divided by the rank of `e_k`, is at most `dim V_{k+1}/dim V_k - 1`. If the growth is slower than exponential, the lower limit of this is 0. ∎

*Remark.* The same holds if `V_k` is the span of the words of length at most `k` in some of the `X_i` and all other `X_i` are polynomials in these: then `X_iV_k` lies in `V_{k+m}` for a fixed `m`, and we use `dim V_{k+m}/dim V_k`.
