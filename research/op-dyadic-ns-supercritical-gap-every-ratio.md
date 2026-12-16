---
rg: 2
id: op-dyadic-ns-supercritical-gap-every-ratio
kind: claim
title: For every shell ratio the viscous Katz-Pavlovic dyadic model with non-negative smooth data is globally regular on a whole interval of supercritical dissipation exponents below 1/2
---
**Model.** Fix a shell ratio Λ > 1, N_0 > 0, ν > 0, α > 0 and put N_k = N_0 Λ^k (k ≥ 0). The system is

  u_k' = N_{k-1} u_{k-1}^2 − N_k u_k u_{k+1} − ν N_k^{2α} u_k  (k ≥ 0, the term with u_{-1} is zero), u(0) = h.

Data: h_k ≥ 0 and sup_k N_k^s h_k < ∞ for every s ("smooth"). A smooth solution on [0,T) is one with sup_{t ≤ T'} sup_k N_k^s |u_k(t)| < ∞ for every s and every T' < T. Energy is Σ u_k²; the energy-critical exponent is α = 1/2, so α < 1/2 is supercritical.

**Statement.** For every Λ > 1 there is δ = δ(Λ) > 0, depending only on Λ (explicit in the proof, and extremely small: below 10^{-600} for every Λ), such that for every α with (1 − δ)/2 < α ≤ 1/2, every N_0, ν > 0 and every smooth h ≥ 0, the smooth solution exists for all time.

**What was known (checked 2026-12-15; the search was not exhaustive).** Regularity for α ≥ 1/2 and blow-up for α < 1/3 with large data: Cheskidov, Trans. AMS 360 (2008), https://arxiv.org/abs/math/0601074. Barbato, Morandin and Romito, https://arxiv.org/abs/1007.3401, treat 2/5 ≤ α < 1/2 for λ = 2 in their normalization, that is Λ = 2^{1/α}. The same authors, https://arxiv.org/abs/1403.2852, Theorem 5, treat every shell ratio with a logarithmic weakening of the dissipation at α = 1/2. Zhang, https://arxiv.org/abs/2609.21312 (preprint, not refereed), has regularity for α ≥ 1/3 with 4α − 1 > log 2 / (2 log Λ); for Λ > 2^{1/2} this allows an interval below 1/2 which, unless Λ is within about 10^{−2300} of 2^{1/2}, is much larger than the one here; for Λ ≤ 2^{1/2} it allows no α < 1/2. So the result is new essentially for 1 < Λ ≤ 2^{1/2}, where we found no earlier result with a power α below 1/2.

**What does not follow.** Nothing about the Navier-Stokes equations: the proof uses that all u_k stay non-negative, which forces a one-way cascade and has no counterpart there.
