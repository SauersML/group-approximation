/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Singular.AlexanderWhitneyChainMapMore
public import K1Injectivity.Singular.AlexanderWhitneyFaceMapsMore
public import K1Injectivity.Singular.Chains
public import K1Injectivity.Singular.CupProductMore

/-! # Cochain cup Leibniz identity and its descent consequences -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular.AlexanderWhitney

namespace K1Injectivity.Singular

/-! ## 0. Cast lemmas for the cochain degree cast -/

/-- The degree cast of the zero cochain is zero. -/
@[simp] theorem cochainCast_zero {R : Type} [CommRing R] {Z : TopCat.{0}} {m m' : ℕ}
    (h : m = m') :
    cochainCast (R := R) (Z := Z) h (0 : singularCochainGroup R Z m) = 0 := by
  unfold cochainCast; simp

/-- The degree cast along `h` followed by the cast along `h.symm` is the identity. -/
@[simp] theorem cochainCast_cast {R : Type} [CommRing R] {Z : TopCat.{0}} {m m' : ℕ}
    (h : m = m') (φ : singularCochainGroup R Z m) :
    cochainCast h.symm (cochainCast h φ) = φ := by
  unfold cochainCast
  rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-! ## 1. The Leibniz / coboundary identity (restated) -/

/-- **Cochain cup Leibniz identity over `ZMod 2`** (restatement of
`aw_cochain_leibniz_zmod2`). The cochain coboundary is a derivation for the cup
product:

```text
δ(φ ⌣ ψ) = δφ ⌣ ψ + φ ⌣ δψ.
```

The two right-hand terms, of degrees `(p+1)+q` and `p+(q+1)`, are transported to
the common degree `(p+q)+1` via the cochain degree cast. -/
theorem cochainCupZMod2_differential {X : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X p) (ψ : singularCochainGroup (ZMod 2) X q) :
    cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q φ ψ)
      = cochainCast (aw_degree_left_succ p q)
          (cochainCup (p + 1) q (cochainCoboundary (ZMod 2) X p φ) ψ)
        + cochainCast (aw_degree_right_succ p q)
            (cochainCup p (q + 1) φ (cochainCoboundary (ZMod 2) X q ψ)) :=
  aw_cochain_leibniz_zmod2 p q φ ψ

/-! ## 2. Cup of cocycles is a cocycle -/

/-- **The cup of two cocycles is a cocycle.** If `δφ = 0` and `δψ = 0` then
`δ(φ ⌣ ψ) = 0`. This is what makes the cup product defined on cocycle
representatives. -/
theorem cochainCupZMod2_respects_cocycles {X : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X p) (ψ : singularCochainGroup (ZMod 2) X q)
    (hφ : cochainCoboundary (ZMod 2) X p φ = 0)
    (hψ : cochainCoboundary (ZMod 2) X q ψ = 0) :
    cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q φ ψ) = 0 := by
  rw [cochainCupZMod2_differential, hφ, hψ, cochainCup_zero_left, cochainCup_zero_right,
    cochainCast_zero, cochainCast_zero, add_zero]

/-! ## 3. Cup with a coboundary is a coboundary -/

/-- **Coboundary of a cup, left factor a cocycle.** If `δa = 0` then
`δ(a ⌣ ψ) = cast (a ⌣ δψ)`. Equivalently, the cup of the cocycle `a` with the
coboundary `δψ` is itself a coboundary. -/
theorem cochainCupZMod2_coboundary_right {X : TopCat.{0}} (p q : ℕ)
    (a : singularCochainGroup (ZMod 2) X p) (ψ : singularCochainGroup (ZMod 2) X q)
    (ha : cochainCoboundary (ZMod 2) X p a = 0) :
    cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q a ψ)
      = cochainCast (aw_degree_right_succ p q)
          (cochainCup p (q + 1) a (cochainCoboundary (ZMod 2) X q ψ)) := by
  rw [cochainCupZMod2_differential, ha, cochainCup_zero_left, cochainCast_zero, zero_add]

/-- **Coboundary of a cup, right factor a cocycle.** If `δψ = 0` then
`δ(η ⌣ ψ) = cast (δη ⌣ ψ)`. Equivalently, the cup of the coboundary `δη` with the
cocycle `ψ` is itself a coboundary. -/
theorem cochainCupZMod2_coboundary_left {X : TopCat.{0}} (p q : ℕ)
    (η : singularCochainGroup (ZMod 2) X p) (ψ : singularCochainGroup (ZMod 2) X q)
    (hψ : cochainCoboundary (ZMod 2) X q ψ = 0) :
    cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q η ψ)
      = cochainCast (aw_degree_left_succ p q)
          (cochainCup (p + 1) q (cochainCoboundary (ZMod 2) X p η) ψ) := by
  rw [cochainCupZMod2_differential, hψ, cochainCup_zero_right, cochainCast_zero, add_zero]

/-- **`δη ⌣ ψ` is a coboundary (explicit form).** When `ψ` is a cocycle,
`δη ⌣ ψ` equals the degree-relabelled coboundary `cast (δ(η ⌣ ψ))`, exhibiting it
explicitly as a coboundary. -/
theorem cochainCupZMod2_coboundary_left' {X : TopCat.{0}} (p q : ℕ)
    (η : singularCochainGroup (ZMod 2) X p) (ψ : singularCochainGroup (ZMod 2) X q)
    (hψ : cochainCoboundary (ZMod 2) X q ψ = 0) :
    cochainCup (p + 1) q (cochainCoboundary (ZMod 2) X p η) ψ
      = cochainCast (aw_degree_left_succ p q).symm
          (cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q η ψ)) := by
  rw [cochainCupZMod2_coboundary_left p q η ψ hψ, cochainCast_cast]

/-- **`a ⌣ δη` is a coboundary (explicit form).** When `a` is a cocycle,
`a ⌣ δη` equals the degree-relabelled coboundary `cast (δ(a ⌣ η))`, exhibiting it
explicitly as a coboundary. -/
theorem cochainCupZMod2_coboundary_right' {X : TopCat.{0}} (p q : ℕ)
    (a : singularCochainGroup (ZMod 2) X p) (η : singularCochainGroup (ZMod 2) X q)
    (ha : cochainCoboundary (ZMod 2) X p a = 0) :
    cochainCup p (q + 1) a (cochainCoboundary (ZMod 2) X q η)
      = cochainCast (aw_degree_right_succ p q).symm
          (cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q a η)) := by
  rw [cochainCupZMod2_coboundary_right p q a η ha, cochainCast_cast]

end K1Injectivity.Singular
