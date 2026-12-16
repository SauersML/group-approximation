---
rg: 2
id: op-ns-ess-l3-criterion
kind: claim
title: "A Leray-Hopf solution of the unforced Navier-Stokes equations on R^3 that stays bounded in L^3 is smooth, so at a finite blow-up time the L^3 norm is unbounded"
---
Escauriaza, Seregin and Šverák, "L_{3,∞}-solutions of the Navier-Stokes equations and backward uniqueness", Russian Math. Surveys 58:2 (2003), 211-250.

**Statement (Theorem 1.3; viscosity 1, force zero, R³).** Let v be a weak Leray-Hopf solution in Q_T = R³×(0,T) with initial field a in the L² closure of the smooth compactly supported solenoidal fields. If v ∈ L^∞(0,T; L³(R³)), then v ∈ L⁵(Q_T), and hence v is smooth and unique in Q_T.

**Consequence stated there** (for smooth, sufficiently fast decaying a). If (0,T*) is the maximal interval of existence of the smooth solution and T* < ∞, then limsup_{t→T*} ∫|v(x,t)|³dx = ∞.

Later: Seregin, Comm. Math. Phys. 312 (2012), 833-845, https://arxiv.org/abs/1104.3615, Theorem 1.1, has lim instead of limsup for divergence-free data in C_0^∞(R³).
