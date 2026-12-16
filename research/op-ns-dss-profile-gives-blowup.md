---
rg: 2
id: op-ns-dss-profile-gives-blowup
kind: claim
title: "If a decaying smooth backward discretely self-similar Navier-Stokes profile exists, then some smooth compactly supported field on R^3 has no global smooth bounded-energy solution of the unforced equations"
---
**Statement.** If [[op-ns-backward-dss-profile-exists]] holds, then there is a divergence-free u° ∈ C_c^∞(R³) for which the unforced Navier-Stokes equations with viscosity 1 have no smooth solution with bounded energy on R³×[0,∞).

**Status on 2026-12-15: OPEN here, announced.** Alpöge and Buckmaster, "Finite-time blow-up for the Navier-Stokes equations", manuscript of 20 November 2026, not refereed, https://raw.githubusercontent.com/tristanbuckmaster/navier-stokes/main/paper/finite-time-blow-up-navier-stokes.pdf, Theorem 1.1: given a profile (W,q) there are a divergence-free u° ∈ C_c^∞(R³) and a smooth finite-energy solution on [0,1)×R³ with c(1−t)^{−1/4} ≤ ‖∇u(t)‖_{L²} ≤ C(1−t)^{−1/4}; there is a version on the torus. The authors report a Lean formalization of an earlier form of Theorems 1.1 and 7.1. The theorem in the paper constructs one solution that blows up; that no other smooth bounded-energy solution exists is the form stated in the formalization (Section 1.5), and by the repository's notes this step uses uniqueness results of Tao and is not written out in the paper. We have checked neither the proof nor the code, so there is no route.
