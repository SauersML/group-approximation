---
rg: 2
id: op-dyadic-ns-supercritical-gap-every-ratio-proof
kind: route
title: Energy cannot pass a shell without leaving a fixed fraction behind, because high shells empty in a bounded number of turnover times
target: op-dyadic-ns-supercritical-gap-every-ratio
requires: []
---
Replacing u by N_0 u and ν by ν N_0^{2α} we may take N_0 = 1, N_k = Λ^k. Let α ≤ 1/2.

**0. Local theory.** Write ‖u‖_s = sup_k N_k^s |u_k|. For s ≥ 1 the quadratic terms map {‖u‖_s < ∞} to itself with norm ≤ C_s‖u‖_s², since N_k^{s+1} u_k u_{k+1} ≤ N_k^{1−s}‖u‖_s². So the integral equation with the contraction factors e^{−νN_k^{2α}t} has a unique local solution for data with ‖h‖_1 < ∞, on a time interval bounded below in terms of ‖h‖_1. Non-negativity is preserved (integrating factor). For u ≥ 0 and s > 1, (N_k^s u_k)' ≤ N_k^s N_{k-1}u_{k-1}^2 ≤ Λ^s ‖u‖_1‖u‖_s, so all norms stay finite while ‖u‖_1 is bounded; more precisely, for fixed n and k ≤ n, (N_k^su_k)' ≤ Λ^s‖u‖_1 max_{i<n}N_i^su_i, so Gronwall's inequality for the finite maximum over k ≤ n gives a bound that does not depend on n, and n → ∞ gives the bound for ‖u‖_s. Hence there is a maximal smooth solution on [0,T*), and T* < ∞ implies sup_{t<T*}‖u(t)‖_1 = ∞.

Put E_k = Σ_{i≥k} u_i², F_k = 2N_k u_k² u_{k+1} ≥ 0, e_k = sup_{[0,T*)} E_k ≤ ‖h‖²_{ℓ²}. For smooth solutions and k ≥ 1,

  E_k' = F_{k−1} − 2ν Σ_{i≥k} N_i^{2α} u_i².   (1)

Let A = Λ/(Λ^{1/2} − 1); then A ≥ 4.

**1. Occupation lemma.** Let k ≥ 1, let J ⊂ [0,T*) be an interval of length τ, let ⟨·⟩ be the time average over J, let E_k ≤ e on J, ⟨F_{k−1}⟩ ≤ P, and Π = P + e/τ. Then

  ⟨E_k⟩ ≤ A [ (Π/2)^{1/2} e^{1/4} N_k^{−1/2} + (νΠ/2)^{1/2} N_k^{α−1} + e^{1/2}/(τN_k) ].   (2)

Proof. By (1), 2ν⟨Σ_{i≥k}N_i^{2α}u_i²⟩ ≤ P + e/τ = Π. For i ≥ k the energy of the shells k,…,i changes by ∫F_{k−1} − ∫F_i − (dissipation) ≥ −e, so ⟨F_i⟩ ≤ Π. Integrate the equation of u_i, i ≥ k+1:

  N_{i−1}⟨u_{i−1}²⟩ ≤ N_i⟨u_i u_{i+1}⟩ + νN_i^{2α}⟨u_i⟩ + e^{1/2}/τ.

Here N_i⟨u_iu_{i+1}⟩ ≤ N_i⟨u_i²u_{i+1}⟩^{1/2}⟨u_{i+1}⟩^{1/2} ≤ (N_iΠ/2)^{1/2}e^{1/4}, and νN_i^{2α}⟨u_i⟩ ≤ νN_i^{2α}⟨u_i²⟩^{1/2} ≤ (νN_i^{2α}Π/2)^{1/2}. Divide by N_{i−1} = N_i/Λ and sum over i ≥ k+1. The three geometric sums Σ_{i>k}N_i^{−1/2}, Σ_{i>k}N_i^{α−1}, Σ_{i>k}N_i^{−1} are at most N_k^{−1/2}, N_k^{α−1}, N_k^{−1} divided by Λ^{1/2} − 1, because α ≤ 1/2. ∎

**2. Proposition.** There is q = q(Λ) < 1 with e_k ≤ max( q e_{k−1}, 2E_{k−1}(0) ) for all k ≥ 1.

Proof. If e_{k−1} = 0 or E_{k−1}(0) > e_{k−1}/2 there is nothing to prove (e_k ≤ e_{k−1}). Set ε = 1/(64A²) ≤ 1/1024, p = 1 − ε, ε' = ε/(1 + 64A²e^{96A²}), q = 1 − ε'; since ε' < ε we have p < q. Let e = e_{k−1} > 0, assume E_{k−1}(0) ≤ e/2, and suppose E_k(t) > qe for some t. Since E_k(0) ≤ e/2 < pe there is a last time s < t with E_k(s) = pe. Let τ = t − s. On [s,t]: E_k ≥ pe, hence u_{k−1}² ≤ E_{k-1} − E_k ≤ εe, and u_k ≤ e^{1/2}, so F_{k−1} ≤ 2N_{k−1}·εe·e^{1/2} ≤ 2εN_k e^{3/2} (here and below N_{k−1} ≤ N_k is used).

*Viscosity is weak.* As E_k(t) ≥ E_k(s), (1) gives 2νN_k^{2α}·pe·τ ≤ ∫F_{k−1} ≤ 2εN_ke^{3/2}τ, so νN_k^{2α−1} ≤ (ε/p)e^{1/2} ≤ e^{1/2}/2.   (3)

*The time is short:* τ < 1/(2εN_ke^{1/2}) = 32A²/(N_ke^{1/2}). Otherwise P = 2εN_ke^{3/2} and e/τ ≤ 2εN_ke^{3/2}, so Π/2 ≤ 2εN_ke^{3/2}, and (2), (3) give
  ⟨E_k⟩ ≤ Ae[ (2ε)^{1/2} + (2ε)^{1/2}(1/2)^{1/2} + 2ε ] ≤ 4Aε^{1/2}e = e/2 < pe,
contradicting E_k ≥ pe on [s,t].

*Something is left behind.* By (3) and u_k ≤ e^{1/2}, u_{k−1}' ≥ −(N_{k−1}u_k + νN_{k−1}^{2α})u_{k−1} ≥ −(3/2)N_ke^{1/2}u_{k−1} on [s,t], so u_{k−1}(σ)² ≤ e^{3N_ke^{1/2}τ}u_{k−1}(t)² ≤ e^{96A²}u_{k−1}(t)² for σ ∈ [s,t]. Therefore
  (ε − ε')e < E_k(t) − E_k(s) ≤ ∫_s^t F_{k−1} ≤ 2N_ke^{1/2}τ e^{96A²}u_{k−1}(t)² ≤ 64A²e^{96A²}u_{k−1}(t)²,
while u_{k−1}(t)² = E_{k−1}(t) − E_k(t) < (1−q)e = ε'e. So ε − ε' < 64A²e^{96A²}ε', contrary to the choice of ε'. ∎

**3. Decay uniform up to T*.** Let δ = log(1/q)/(2 log Λ). Since E_k(0) decays faster than every power of N_k, step 2 gives by induction e_k N_k^{2δ} ≤ C(h), so u_k(t) ≤ C(h)^{1/2} N_k^{−δ} for all k and all t < T*.

**4. Bootstrap.** Let c = 1 − 2α, and assume α > (1−δ)/2, that is c < δ. If u_k ≤ CN_k^{−γ} on [0,T*) with γ > c, then Duhamel's formula, dropping the negative term, gives
  u_k(t) ≤ h_k + N_{k−1}·C²N_{k−1}^{−2γ}/(νN_k^{2α}) ≤ C'N_k^{−(2γ−c)},
where h_k is absorbed because h is smooth, and C' depends on h, ν, α, Λ, C but not on t.
So γ − c doubles at each step. Starting from γ = δ we reach every exponent, with constants independent of t < T*. In particular ‖u‖_1 is bounded on [0,T*), and step 0 gives T* = ∞. ∎

Remark. Steps 1 to 3 hold for ν = 0 as well: up to its first blow-up time an inviscid non-negative smooth solution satisfies sup_k N_k^{δ}u_k ≤ C(h)^{1/2}. Size of δ: with x = Λ^{1/2} we have 1/log x ≤ x/(x−1) ≤ A, so δ = −log(1−ε')/(4 log x) ≤ (A/4)ε'/(1−ε') ≤ e^{−96A²}/(16384A³(1−ε')) < 10^{−673}, because A ≥ 4.
