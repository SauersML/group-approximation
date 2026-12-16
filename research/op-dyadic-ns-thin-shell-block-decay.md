---
rg: 2
id: op-dyadic-ns-thin-shell-block-decay
kind: claim
title: In the viscous Katz-Pavlovic dyadic model with thin shells, the largest energy beyond a frequency drops by the factor 300 R^(-2/3) when the frequency grows by R
---
**Model.** Λ > 1, N_0 > 0, ν ≥ 0, α ∈ (0,1/2], N_k = N_0Λ^k, and for k ≥ 0

  u_k' = N_{k−1}u_{k−1}² − N_k u_k u_{k+1} − νN_k^{2α}u_k (no term with u_{−1}), u(0) = h, h_k ≥ 0, sup_k N_k^s h_k < ∞ for all s.

Let [0,T*) be the maximal interval of the smooth solution (all norms sup_k N_k^s u_k bounded on compact subintervals), E_m(t) = Σ_{i≥m} u_i(t)², e_m = sup_{0≤t<T*} E_m(t).

**Statement.** For every R ≥ 100 there are Λ_R > 1 and η_R > 0 such that for all 1 < Λ < Λ_R, all α ∈ (0,1/2], ν ≥ 0, N_0 > 0, all such h and all m ≥ 0, with K = ⌈log R / log Λ⌉,

  e_{m+K} ≤ max( 300 R^{−2/3} e_m , η_R^{−1} E_m(0) ).

The numbers Λ_R, η_R come from a compactness argument and are not explicit. For R ≤ 300^{3/2} the first bound is trivial. The power 2/3 is the one of the constant-flux state u_k ~ N_k^{−1/3}; we do not claim a matching lower bound.
