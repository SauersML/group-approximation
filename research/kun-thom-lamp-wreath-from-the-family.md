---
rg: 2
id: kun-thom-lamp-wreath-from-the-family
kind: route
title: "The case q = 2, r = d = 3, with the named lamp pair and the finite obstruction"
target: kun-thom-lamp-wreath-is-not-hyperlinear
requires:
  - kun-thom-wreath-family-is-not-hyperlinear
  - kun-thom-commutant-is-that-of-the-laurent-group
---

This route does not use `kazhdan-commutants-are-internal`. Notation of the target.

**Not hyperlinear.** The group of the target is `W_(2,3,3)` in the notation of the first required claim.

**The named element.** Let `ρ` be a homomorphism from `W` to the unitary group of a tracial ultraproduct of matrix algebras. The base lamp commutes with `Γ`. By the second required claim, applied to `ρ` on `G`, its image commutes with `ρ(N)`. As `N` is normal, the lamps at `tΓ` and at `gamma_0 tΓ` have the same image, because `gamma_0` is in `N`. So `ρ(b) = I`. And `b` is not 1, because `x_2` is not in `F_2[x_1, x_1x_2, x_3]`.

**The finite obstruction.** `W` is countable. Write it as an increasing union of finite symmetric sets `F_k` that contain `e`. Suppose that no pair `F, η` works. Then for each `k` there are `d_k` and `φ_k : F_k -> U(d_k)` with `φ_k(e) = I` such that all defects in (i) and all deviations in (ii) are smaller than `1/k`. Put `ρ(g) = [φ_k(g)]`, with `I` for the finitely many `k` for which `g` is not in `F_k`. This is a homomorphism from `W` to the unitary group of the tracial ultraproduct of the `M_(d_k)(C)`, and `‖ρ(b) - I‖_2 = √2`. This contradicts `ρ(b) = I`. ∎
