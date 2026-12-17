---
rg: 2
id: no-update-order-beats-the-relaxation-time-proof
kind: route
title: "Each update is an orthogonal projection: the slowest function of random updates loses little under any order, by telescoping, Pythagoras and Cauchy-Schwarz"
target: no-update-order-beats-the-relaxation-time
requires: []
---

Notation as on the page of the claim.

`P_v` is the orthogonal projection of `L^2(μ)` onto the functions that do not depend on the coordinate `v`. Put `Q_v = 1 - P_v`, also a projection. `P` is self-adjoint with eigenvalues in `[0,1]`. Let `γ` be its gap and `f` an eigenfunction with `P f = (1-γ) f`, `||f|| = 1` and mean 0. If `γ = 0`, neither chain converges. Let `γ > 0`. Then

`(1)  Σ_v ||Q_v f||^2 = Σ_v <f, Q_v f> = n <f, (1-P) f> = n γ`.

Apply the `kn` projections that make up `(P_α)^k` to `f` one after the other: `f_0 = f`, `f_j = P_(v_j) f_(j-1)`. Each coordinate occurs `k` times. By Pythagoras `||Q_(v_j) f_(j-1)||^2 = ||f_(j-1)||^2 - ||f_j||^2`, so the sum of these numbers is at most 1. So, by Cauchy-Schwarz and (1),

`<f, f - (P_α)^k f> = Σ_j <f, Q_(v_j) f_(j-1)> = Σ_j <Q_(v_j) f, Q_(v_j) f_(j-1)> <= (k n γ)^(1/2)`.

If `k n γ <= 1/4`, then `<f, (P_α)^k f> >= 1/2`, so `||(P_α)^k - μ|| >= 1/2` as an operator on `L^2(μ)`, where `μ` stands for the operator "take the mean".

Let `d(k)` be the largest total variation distance to `μ` after `k` sweeps. The operator `(P_α)^k - μ` has norm `2 d(k)` on `L^∞` and at most `2` on `L^1(μ)`. By interpolation its norm on `L^2(μ)` is at most `2 d(k)^(1/2)`. So `d(k) >= 1/16` whenever `k n γ <= 1/4`.

Let `t = t_mix(P_α)`. Then `d(5t) <= (2 d(t))^5 <= 1/32 < 1/16`. So `5 t n γ > 1/4`. QED

The corollary follows from `t_mix(P) <= t_rel(P) log(4/μ_min)`.
