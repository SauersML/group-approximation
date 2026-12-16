---
rg: 2
id: op-euler-3d-smooth-unforced-blowup
kind: claim
title: "Some smooth, rapidly decaying, divergence-free velocity field on R^3 has no global smooth bounded-energy solution of the unforced Euler equations"
---
This is the negation of [[op-euler-3d-smooth-global-regularity]].

**Status on 2026-12-15: OPEN here, announced, none of it refereed as far as we found.**
- https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf claims blow-up from C_c^∞ data on R³; formal (Lean) code is reported at https://openai.com/index/navier-stokes-solution/.
- https://arxiv.org/abs/2610.02509 is an exposition for C_c^∞ data on R³.
- Shao, Wei and Zhang, https://arxiv.org/abs/2612.10322, claims blow-up on R³; Theorem 1.1 with zero background field gives data in C_c^∞(R³).
- https://arxiv.org/abs/2611.26772 (listed as formalized in Lean) claims blow-up on the torus with bounded velocity and vorticity unbounded at one point.
- https://arxiv.org/abs/2612.15260 claims interior blow-up in an annular cylinder with smooth axisymmetric data.
We checked neither the proofs nor the code. Only the first three concern R³. They show that the maximal smooth (Sobolev-class) solution has a finite lifespan. The statement above excludes every smooth bounded-energy solution, which needs in addition a uniqueness step in that larger class; we did not find that step written out.
