---
rg: 2
id: hs-uniform-compression-via-quadratic-forms
kind: route
title: "Normalization at the Theorem E pair, in finitary form"
target: hs-uniform-compression-stability-at-the-theorem-e-pair
requires:
  - kun-thom-commutant-is-that-of-the-laurent-group
  - kazhdan-commutant-compression-stability-is-finitary
  - kun-thom-nonsofic-wreath
  - kt-two-positive-compressors-generate-full-obstruction
---

This route does not use `kazhdan-commutants-are-internal`.

By the first required claim, for the pair of the target and for every homomorphism `σ` from `G` to the unitary group of a tracial ultraproduct of matrix algebras, `σ(G)` normalizes the algebra `σ(Γ)' ∩ M`. So it normalizes the group of unitaries of this algebra, that is, the centralizer of `σ(Γ)` in the unitary group. `Γ` and `G` have property (T) by `kun-thom-nonsofic-wreath`, and `A`, `B` are compressors with `G = <Γ, A, B>` by `kt-two-positive-compressors-generate-full-obstruction`. So this is condition (NORM) of the second required claim for the unitary groups `U(n)` with the normalized Hilbert--Schmidt norm. By that claim it is equivalent to condition (UCS), with the generating set `F` of `Γ` and the two compressors of the target, which is the statement of the target. ∎
