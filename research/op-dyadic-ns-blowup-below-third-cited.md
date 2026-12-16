---
rg: 2
id: op-dyadic-ns-blowup-below-third-cited
kind: claim
title: Cheskidov's theorem says that the viscous dyadic model has no global strong solution for large non-negative data when the dissipation exponent is below 1/3
---
Cheskidov, "Blow-up in finite time for the dyadic model of the Navier-Stokes equations", Trans. Amer. Math. Soc. 360 (2008), 5101-5120, preprint https://arxiv.org/abs/math/0601074.

**Model there** (3.1): u_n' + νλ^{2αn}u_n − λ^n u_{n−1}² + λ^{n+1}u_nu_{n+1} = g_n, n ≥ 1, u_0 = 0, λ > 1, ν > 0, α > 0, g_n ≥ 0 time-independent in ℓ². With g = 0 this is the model of [[op-dyadic-ns-thin-shell-block-decay]] for Λ = λ, after shifting the index by one and changing N_0 and ν.

**Statement (Theorem 5.3, α < 1/3).** For every γ > 0 there is M(γ) such that for every solution with u_n(0) ≥ 0 and ‖u(0)‖_γ > M(γ), the function ‖u(t)‖³_{1/3+γ} is not locally integrable on [0,∞). Here ‖u‖_s² = Σ λ^{2sn}u_n².

In particular, for every λ > 1, ν > 0 and 0 < α < 1/3 there are smooth non-negative data (even with one non-zero shell) whose smooth solution does not exist for all time.

**Also there (Theorem 4.4, α ≥ 1/2).** Every initial value in H^α has a global strong solution.
