---
rg: 2
id: op-dyadic-ns-threshold-tends-to-one-third
kind: claim
title: The dissipation threshold for global regularity of non-negative smooth data in the viscous Katz-Pavlovic dyadic model tends to 1/3 as the shell ratio tends to 1
---
For Λ > 1 let α_c(Λ) be the infimum of all a ∈ (0,1/2] such that for every α ∈ [a,1/2], ν > 0, N_0 > 0 and every non-negative smooth datum the smooth solution of
 u_k' = N_{k−1}u_{k−1}² − N_ku_ku_{k+1} − νN_k^{2α}u_k, N_k = N_0Λ^k, k ≥ 0,
exists for all time.

**Statement.** 1/3 ≤ α_c(Λ) < 1/2 for every Λ > 1, and lim_{Λ→1} α_c(Λ) = 1/3.

**Meaning.** The model has two natural guesses for the threshold: the energy-critical exponent 1/2, and 1/3, where dissipation balances the constant-flux state u_k ~ N_k^{−1/3}. For thin shells the second guess is right. For wide shells the preprint https://arxiv.org/abs/2609.21312 (not refereed) gives α_c = 1/3 when Λ > 2^{3/2}. For some intermediate ratios a computer-assisted preprint, https://doi.org/10.5281/zenodo.23247974 (not refereed; we read only its abstract), announces blow-up above 1/3. So the threshold may exceed 1/3 at intermediate ratios while both ends give 1/3. Open: the exact α_c(Λ) in between, and whether α = 2/5 is regular for every Λ.

**What does not follow.** Nothing about the Navier-Stokes or Euler equations.

## Attempts
The route is complete. The harder question, the exact α_c(Λ) for every Λ, was not solved. What was tried:
- **Weighted sums Σ N_k^{−b}u_k as Lyapunov functions.** They break with viscosity: Σ u_k really drains at the viscous cut-off, so the derivative has no sign. A functional that sees only shells below the cut-off would revive this.
- **Emptying of a single shell** (the argument of [[op-dyadic-ns-supercritical-gap-every-ratio]]). It works for every Λ, but its gain is exponentially small, and it loses powers of 1/log Λ as Λ → 1.
- **Local functionals Σ g(u_k,…,u_{k+r}) of degree p > 2 that do not increase.** Σu_k^p fails at a sharp front, which overshoots by a factor of about 1.4 (numerical). Corrections in two neighbouring shells fail on states like (…,1.2,1.2,1,0,0,…). Three or more shells were not decided. One such functional for each p, with weights N_k^{(p−2)/3}, would give explicit constants and replace the compactness argument.
- **Exponential weights in the energy beyond a shell, directly on the lattice.** They break when one shell holds a fixed share of the energy; the loss is then of the same size as the gain. Passing to the continuum limit first avoids this.
- **What would settle intermediate Λ:** a quantitative form of [[op-dyadic-ns-thin-shell-block-decay]], or a computer-assisted study of the inviscid front. Heuristically α_c = max(1/3,(1−g)/2), where N_k^{−g} is the decay of the front maximum; numerics are in research/artifacts/op-fluids/dyadic-front-exponents.txt.

No further work is planned here.
