---
rg: 2
id: op-ns-l3-bound-at-blowup-time
kind: claim
title: "For smooth rapidly decaying data the L^3 norm of the unforced Navier-Stokes solution does not become unbounded at a finite blow-up time"
---
**Statement.** Let ν > 0 and u° be as in [[op-ns-3d-smooth-global-regularity]], and let u be the smooth bounded-energy solution on its maximal interval [0,T*). If T* < ∞, then limsup_{t→T*} ‖u(t)‖_{L³(R³)} < ∞.

**Status on 2026-12-15: OPEN here; its negation is announced, see [[op-ns-3d-smooth-unforced-blowup]].** Given [[op-ns-ess-l3-criterion]] it is equivalent to global regularity, so it is the critical a priori bound that a proof must supply, not an easier statement. The energy identity bounds only sup_t‖u‖_{L²} and ∫‖∇u‖²_{L²}dt, and both are weaker than the L³ norm by a power of the length scale (supercritical). [[op-ns-averaged-equation-blowup]] shows that the energy identity and the standard harmonic-analysis bounds for the nonlinear term cannot suffice.
