---
rg: 2
id: op-dyadic-ns-thin-shells-regular-above-third
kind: claim
title: For every dissipation exponent above 1/3 the viscous Katz-Pavlovic dyadic model with non-negative smooth data is globally regular once the shell ratio is close enough to 1
---
Model and smooth solutions as in [[op-dyadic-ns-thin-shell-block-decay]]: u_k' = N_{k−1}u_{k−1}² − N_k u_k u_{k+1} − νN_k^{2α}u_k, N_k = N_0Λ^k, k ≥ 0, non-negative data with sup_k N_k^s h_k < ∞ for all s.

**Statement.** For every α_1 ∈ (1/3,1/2] there is Λ(α_1) > 1 such that for all 1 < Λ < Λ(α_1), all α ∈ [α_1,1/2], all ν > 0, N_0 > 0 and all such data the smooth solution exists for all time.

The energy-critical exponent is 1/2, so for α < 1/2 this is regularity of arbitrarily large data in the supercritical range. The exponent α = 2/5, which has the scaling of the three-dimensional Navier-Stokes equations, is included. Λ(α_1) is not explicit.

**What was known (checked 2026-12-15, search not exhaustive).** See [[op-dyadic-ns-supercritical-gap-every-ratio]] for sources. For Λ ≤ 2^{1/2} we found no earlier regularity result with a power α < 1/2.

**What does not follow.** Nothing about the Navier-Stokes or Euler equations. The proof needs non-negative amplitudes and transfer between neighbouring shells in one direction only. The result shows that supercritical scaling together with the energy identity does not by itself decide between blow-up and regularity, even inside one family of models.
