---
rg: 2
id: kt-intermediate-wreaths-via-quadratic-forms
kind: route
title: "A lamp fixed by the polynomial group is fixed by the Laurent group"
target: kt-intermediate-wreaths-missing-normal-core-not-hl
requires:
  - kun-thom-commutant-is-that-of-the-laurent-group
  - kun-thom-wreath-sofic-radical-is-fibre-parity-kernel
---

This route does not use `kazhdan-commutants-are-internal`. `N`, the normal closure of `Γ` in `G`, is `EL_r(R)`: see the required claim on fibre parity.

Let `ρ` be a homomorphism from `W_K` to the unitary group of a tracial ultraproduct `M` of matrix algebras. The lamp `a_K` commutes with `Γ`, because `Γ <= K`. By the first required claim, applied to `ρ` on `G`, `ρ(a_K)` commutes with `ρ(N)`. So `ρ(a_(nK)) = ρ(a_K)` for `n` in `N`. Conjugating by `g` in `G`, and because `N` is normal, `ρ(a_(nx)) = ρ(a_x)` for all `n` in `N` and all `x` in `G/K`. So `ρ` kills all lamp pairs `a_(nx) a_x`.

Choose `n` in `N` and not in `K`, and `x = K`. The two places differ, so the lamp pair is not 1. A homomorphism to a hyperlinear group can be composed with an embedding of the image in such a unitary group; so it kills the same lamp pairs, and `W_K` is not hyperlinear. ∎
