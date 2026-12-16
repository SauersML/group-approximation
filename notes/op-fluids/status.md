# Navier-Stokes and Euler regularity: what is known, and by what kind of proof

Checked 2026-12-15. The search was careful but not exhaustive. "Refereed" means published in a refereed journal. We did not check any proof or formal code in the last two groups.

## Refereed theorems
| Result | Node |
|---|---|
| Bounded L³ norm implies smoothness (Escauriaza, Seregin, Šverák 2003) | `op-ns-ess-l3-criterion` |
| Prodi-Serrin-Ladyzhenskaya criterion | `op-ns-prodi-serrin-criterion` |
| Small BMO^{-1} data (Koch, Tataru 2001) | `op-ns-small-bmo-inverse-data` |
| Partial regularity (Caffarelli, Kohn, Nirenberg 1982) | `op-ns-partial-regularity-ckn` |
| No exact self-similar blow-up (Nečas, Růžička, Šverák 1996; Tsai 1998) | `op-ns-no-self-similar-blowup` |
| Barrier: blow-up for an averaged equation (Tao 2016) | `op-ns-averaged-equation-blowup` |
| Vorticity criterion for Euler (Beale, Kato, Majda 1984) | `op-euler-bkm-criterion` |
| C^{1,α} Euler blow-up (Elgindi 2021) | `op-euler-c1alpha-blowup` |
| Blow-up of the dyadic model below 1/3 (Cheskidov 2008) | `op-dyadic-ns-blowup-below-third-cited` |

## Computer-assisted
- Euler with a wall, smooth data (Chen, Hou): numerics part refereed, analysis part not published as far as we found. `op-euler-boundary-blowup-smooth-data`.
- Unforced Navier-Stokes blow-up (Alpöge, Buckmaster): conditional on a certificate that is not public. `op-ns-backward-dss-profile-exists`, `op-ns-dss-profile-gives-blowup`.
- Non-uniqueness of Leray-Hopf solutions without force (Hou, Wang, Yang, https://arxiv.org/abs/2509.25116, preprint). This is about weak solutions and does not decide regularity.
- Dyadic model, blow-up above 1/3 at some intermediate shell ratios (https://doi.org/10.5281/zenodo.23247974, preprint; only the abstract was read).

## Announced, not refereed, some with formal code reported
- Navier-Stokes with a smooth force (announced 8 September 2026): `op-ns-3d-forced-blowup`.
- Euler without force, smooth data: `op-euler-3d-smooth-unforced-blowup`.

If these hold, the forced Navier-Stokes problem and the smooth Euler problem are settled by blow-up. The unforced Navier-Stokes problem then depends on the unreleased certificate.

## The model problem of this lane
The smallest model that keeps positive energy transfer to high frequency, an exact energy identity and supercritical scaling is the viscous Katz-Pavlovic system
u_k' = N_{k-1}u_{k-1}² − N_k u_k u_{k+1} − νN_k^{2α}u_k, N_k = N_0Λ^k, with non-negative data.

Proved here, each with an independent review:
- for every ratio Λ > 1 some supercritical range α < 1/2 is globally regular (`op-dyadic-ns-supercritical-gap-every-ratio`);
- the threshold for global regularity tends to 1/3 as Λ → 1 (`op-dyadic-ns-threshold-tends-to-one-third`), through a block decay estimate with the exponent of the constant-flux state (`op-dyadic-ns-thin-shell-block-decay`);
- with equal shell speeds and no viscosity, energy cannot stay concentrated in single shells (`op-homogeneous-dyadic-spikes-decay`).

The full problem, the exact threshold α_c(Λ) for every Λ, is **not** solved. Open in particular: α_c at intermediate ratios, regularity at α = 2/5 for every Λ, and explicit constants (the thin-shell results come from a compactness argument).

Numerical evidence for a hump of α_c near Λ = 1.25: `research/artifacts/op-fluids/dyadic-front-exponents.txt`.

## What carries over to the real equations
Nothing is implied for Navier-Stokes or Euler. The model proofs use that all amplitudes are non-negative and that energy moves one way between neighbouring shells. The real equations have neither property. The model shows only that supercritical scaling plus the energy identity is compatible with regularity of all (non-negative) smooth data and also with blow-up, depending on α and on Λ.

## Attempts
Where each attempt breaks, and what would revive it, is written on the claims themselves: `op-dyadic-ns-threshold-tends-to-one-third` (weighted sums, one-shell emptying, local functionals of degree p > 2, exponential weights), `op-homogeneous-dyadic-spikes-decay` (no explicit rate) and `op-ns-3d-smooth-global-regularity` (nothing was attempted on the equations themselves). This lane is closed; no further work is planned.
