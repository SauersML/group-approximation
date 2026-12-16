---
rg: 2
id: op-homogeneous-dyadic-spikes-decay
kind: claim
title: In the inviscid dyadic model with equal shell speeds, the largest energy that one shell can hold at time T, over all non-negative solutions of total energy at most 1, tends to zero as T grows
---
**Model.** For all integers k,

  u_k'(t) = u_{k−1}(t)² − u_k(t) u_{k+1}(t).  (1)

This is the Katz-Pavlovic type dyadic model with all shell speeds equal to 1 and no viscosity.

**Solutions.** A solution on a time interval I is a family of functions u_k ∈ C¹(I), k ∈ Z, with u_k ≥ 0, equation (1) for all k, and *finite energy*: sup_{t∈I'} Σ_k u_k(t)² < ∞ for every compact I' ⊂ I. Finite energy at all times is part of the definition; it is what excludes energy entering from k = −∞. For such solutions the energy Σ_k u_k² is constant in time (proved in the route).

**Statement.**

(L) For every w > 0 there is T(w) such that every solution on [0, T(w)] with Σ_k u_k(0)² ≤ 1 satisfies u_k(T(w))² ≤ w for every k.

(W) Stronger, for blocks of shells: for every w > 0 there are δ > 0 and T_0 such that for every T ≥ T_0, every solution on [0,T] with Σ_k u_k(0)² ≤ 1 and every block B of at most max(1, δT^{2/3}) consecutive shells, Σ_{k∈B} u_k(T)² ≤ w.

(A) The only solution on (−∞, 0] with Σ_k u_k² ≤ 1 is u = 0.

For energy at most E instead of 1, (L) holds with the time E^{−1/2} T(w/E), because E^{−1/2}u_k(E^{−1/2}t) is again a solution.

**What is not claimed.** T(w), δ and T_0 are not explicit: the proof is by compactness and gives no rate. The formal continuum limit u_t + 3uu_x = 0 suggests sup_k u_k(T) ≤ C T^{−1/3}, that is T(w) of order w^{−3/2}; this is not proved here. The proof uses u_k ≥ 0 throughout. No literature search for this statement was made.

## Attempts
The proof is complete but gives no rate. An explicit rate was tried through a local functional of degree p > 2 that does not increase; a linear-programming search for its coefficients gave no output and decides nothing. A functional of this kind for one p ∈ (2,4], combined with the bound ∫_0^TΣu_k⁴dt ≤ CT^{1/3}, would give an explicit T(w).
