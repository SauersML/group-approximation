---
rg: 2
id: op-dyadic-ns-threshold-tends-to-third-route
kind: route
title: Blow-up below 1/3, a supercritical gap at every ratio, and thin-shell regularity above 1/3 together locate the limit of the threshold
target: op-dyadic-ns-threshold-tends-to-one-third
requires: [op-dyadic-ns-blowup-below-third-cited, op-dyadic-ns-supercritical-gap-every-ratio, op-dyadic-ns-thin-shells-regular-above-third]
---
*Lower bound.* Let a < 1/3 and α ∈ [a,1/3). By [[op-dyadic-ns-blowup-below-third-cited]] some non-negative smooth datum has no global smooth solution: for a global smooth solution ‖u(t)‖_{1/3+γ} would be bounded on compact time intervals. So a is not admissible in the definition, and α_c(Λ) ≥ 1/3.

*Upper bound for each Λ.* By [[op-dyadic-ns-supercritical-gap-every-ratio]] every a ∈ ((1−δ(Λ))/2, 1/2] is admissible, so α_c(Λ) ≤ (1−δ(Λ))/2 < 1/2.

*Limit.* Let 1/3 < α_1 ≤ 1/2. By [[op-dyadic-ns-thin-shells-regular-above-third]] a = α_1 is admissible for 1 < Λ < Λ(α_1), so 1/3 ≤ α_c(Λ) ≤ α_1 there. As α_1 > 1/3 was arbitrary, α_c(Λ) → 1/3 as Λ → 1. ∎
