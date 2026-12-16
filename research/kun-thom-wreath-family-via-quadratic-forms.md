---
rg: 2
id: kun-thom-wreath-family-via-quadratic-forms
kind: route
title: "The lamp at the base point commutes with the Laurent group in every model"
target: kun-thom-wreath-family-is-not-hyperlinear
requires:
  - kun-thom-commutant-is-that-of-the-laurent-group
---

This route does not use `kazhdan-commutants-are-internal`. Notation of the target; `N = EL_r(R)`, and `a_x` is the lamp at the coset `x` in `G/Γ`.

Let `ρ` be a homomorphism from `W_(q,r,d)` to the unitary group of a tracial ultraproduct `M` of matrix algebras. `Γ` fixes the coset `Γ`, so `ρ(a_Γ)` commutes with `ρ(Γ)`. By the required claim, applied to `ρ` on `G`, it commutes with `ρ(N)`. So `ρ(a_(nΓ)) = ρ(a_Γ)` for all `n` in `N`. Conjugating by `g` in `G`, and since `N` is normal, `ρ(a_(ngΓ)) = ρ(a_(gΓ))` for all `n` in `N` and `g` in `G`.

*The elements named in the target.* Let `t` be the element `x_1 -> x_1`, `x_2 -> x_1 x_2`, `x_l -> x_l` for `l >= 3`, of `SL_d(Z)`. It maps monomials with exponents `>= 0` to such monomials, so `tΓt^(-1) <= Γ`. The monomials in `tΓt^(-1)` have an exponent of `x_1` at least that of `x_2`, so `γ = e_12(x_2)` is in `Γ` and not in `tΓt^(-1)`. So the cosets `γtΓ` and `tΓ` differ, and `b = a_(γtΓ) a_(tΓ)` is not 1. As `γ` is in `N`, `ρ(b) = 1`. So no `ρ` is injective. ∎
