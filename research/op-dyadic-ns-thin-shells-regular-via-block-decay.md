---
rg: 2
id: op-dyadic-ns-thin-shells-regular-via-block-decay
kind: route
title: The block decay beats the supercritical growth for every exponent above 1/3, and a Duhamel bootstrap finishes
target: op-dyadic-ns-thin-shells-regular-above-third
requires: [op-dyadic-ns-thin-shell-block-decay]
---
Let α_1 > 1/3. Choose δ with 1 − 2α_1 < δ < 1/3 and δ > 0. For R ≥ 100 and 1 < Λ ≤ 2 let K = ⌈log R/log Λ⌉, so R ≤ N_{m+K}/N_m = Λ^K < 2R. Since 2δ < 2/3 we can fix R ≥ 100 with 300R^{−2/3}(2R)^{2δ} ≤ 1. Put Λ(α_1) = min(2,Λ_R) with Λ_R from [[op-dyadic-ns-thin-shell-block-decay]].

Let 1 < Λ < Λ(α_1), α ∈ [α_1,1/2], ν > 0, and let u be a smooth solution on its maximal interval [0,T*). Put X_m = e_mN_m^{2δ}. The required claim gives
 X_{m+K} ≤ max( X_m, η_R^{−1}(2R)^{2δ}N_m^{2δ}E_m(0) ).
The last expression is bounded in m because the data are smooth, and X_0,…,X_{K−1} are finite because e_m ≤ e_0 = E_0(0). So sup_m X_m < ∞, that is u_k(t) ≤ C N_k^{−δ} for all k and all t < T*.

*Bootstrap.* Put c = 1 − 2α ≤ 1 − 2α_1 < δ. If u_k ≤ CN_k^{−γ} on [0,T*) with γ > c, Duhamel's formula without the negative term gives
 u_k(t) ≤ h_k + C²N_{k−1}^{1−2γ}/(νN_k^{2α}) ≤ C'N_k^{−(2γ−c)}, with C' independent of t (the term h_k is absorbed because the data are smooth).
Then 2γ−c > c and (2γ−c)−c = 2(γ−c), so after finitely many steps from γ = δ we get sup_{t<T*}sup_k N_k²u_k(t) < ∞.

*Continuation.* With ‖u‖_s = sup_k N_k^s|u_k|, the quadratic terms are bounded on {‖u‖_1 < ∞} (N_k²u_ku_{k+1} ≤ ‖u‖_1² and N_kN_{k−1}u_{k−1}² ≤ Λ‖u‖_1²), so the integral equation is solvable from any time on an interval whose length is bounded below in terms of ‖u‖_1; and (N_k^su_k)' ≤ Λ^s‖u‖_1‖u‖_s for s > 1, so all norms stay finite while ‖u‖_1 is bounded; more precisely, for fixed n and k ≤ n, (N_k^su_k)' ≤ Λ^s‖u‖_1 max_{i<n}N_i^su_i, so Gronwall's inequality for the finite maximum over k ≤ n gives a bound that does not depend on n, and n → ∞ gives the bound for ‖u‖_s. Hence T* = ∞. ∎
