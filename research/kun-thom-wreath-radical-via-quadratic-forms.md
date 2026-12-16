---
rg: 2
id: kun-thom-wreath-radical-via-quadratic-forms
kind: route
title: "Every fibre pair of lamps dies, and what is left is residually finite"
target: kun-thom-wreath-hyperlinear-radical-is-fibre-parity
requires:
  - kun-thom-commutant-is-that-of-the-laurent-group
  - kun-thom-wreath-sofic-radical-is-fibre-parity-kernel
---

This route does not use `kazhdan-commutants-are-internal`. Notation of the target.

Let `σ` be a homomorphism from `W` to the unitary group of a tracial ultraproduct `M` of matrix algebras. The lamp at the coset `Γ` commutes with `Γ`, so by the first required claim, applied to `σ` on `G`, its image commutes with `σ(N)`. So the lamps at `Γ` and at `nΓ` have the same image for `n` in `N`. Conjugating by elements of `G`, and because `N` is normal, any two lamps in one fibre of `G/Γ -> G/N` have the same image. A lamp configuration with even parity in every fibre is a product of such pairs. So `K` is in the kernel of `σ`. As `W` is countable, every hyperlinear quotient of `W` embeds in the unitary group of such an `M`. So `K <= Rad_hyp(W)`.

By the second required claim `Rad_sof(W) = K`, and `W/K = (⊕_(G/N) C_2) ⋊ G` is residually finite. So `K` is the intersection of the kernels of finite quotients of `W/K`, pulled back to `W`, and finite groups are hyperlinear and sofic, so they embed in the unitary group of such an `M` as well. Hence `Rad_hyp(W) <= Rad_sof(W) <= Res_fin(W) <= K <= Rad_hyp(W)`, and all are equal. In particular every homomorphism from `W` to a hyperlinear group factors through `W/K`. ∎
