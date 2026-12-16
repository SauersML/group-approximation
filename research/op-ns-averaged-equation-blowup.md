---
rg: 2
id: op-ns-averaged-equation-blowup
kind: claim
title: "An averaged Navier-Stokes equation on R^3 with the same energy identity and the same type of nonlinear estimates has Schwartz data without a global solution"
---
Tao, "Finite time blowup for an averaged three-dimensional Navier-Stokes equation", J. Amer. Math. Soc. 29 (2016), 601-674.

**Statement (Theorem 1.5 in the arXiv version; viscosity 1, force zero).** Write the Navier-Stokes equations as u_t = Δu + B(u,u) with the Euler bilinear operator B. There are a symmetric averaged operator B̃ : H^{10}_df(R³)×H^{10}_df(R³) → H^{10}_df(R³)*, an average of B over rotations, dilations by bounded factors and Fourier multipliers of order 0, with ⟨B̃(u,u),u⟩ = 0 for all u, and a Schwartz divergence-free u°, such that u_t = Δu + B̃(u,u), u(0) = u° has no global mild solution [0,∞) → H^{10}_df(R³).

**Barrier.** A proof of global regularity for the true equations must use a property of B that its averages lack. The energy identity and function-space bounds that hold for all averages are not enough. The paper points out that arguments using finer structure are not excluded, with [[op-ns-ess-l3-criterion]] as one of its examples. This is not blow-up for the Navier-Stokes equations.
