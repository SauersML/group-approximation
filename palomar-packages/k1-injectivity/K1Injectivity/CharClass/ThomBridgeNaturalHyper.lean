/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.RelativeFunctorial
public import K1Injectivity.CharClass.ThomBridgeNatural

/-! # The hyperplane step is natural in the base -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace K1Injectivity.CharClass

noncomputable section

variable {X Y : TopCat.{0}}

/-- **Shrinking the subspace commutes with pulling back.**  Both routes are
`relPullback` along `f`; the identity composes away on either side. -/
theorem relPullback_id_comm (f : Y ⟶ X) {A B : Set X} {A' B' : Set Y}
    (hAB : ∀ x ∈ A, (ConcreteCategory.hom (𝟙 X)) x ∈ B)
    (hA'B' : ∀ y ∈ A', (ConcreteCategory.hom (𝟙 Y)) y ∈ B')
    (hA : ∀ y ∈ A', (ConcreteCategory.hom f) y ∈ A)
    (hB : ∀ y ∈ B', (ConcreteCategory.hom f) y ∈ B)
    (hfid : ∀ y ∈ A', (ConcreteCategory.hom (f ≫ 𝟙 X)) y ∈ B)
    (hidf : ∀ y ∈ A', (ConcreteCategory.hom (𝟙 Y ≫ f)) y ∈ B)
    (n : ℕ) :
    relPullback (ZMod 2) (𝟙 X) hAB n ≫ relPullback (ZMod 2) f hA n
      = relPullback (ZMod 2) f hB n ≫ relPullback (ZMod 2) (𝟙 Y) hA'B' n := by
  have hL := relPullback_comp (ZMod 2) f (𝟙 X) hA hAB hfid n
  have hR := relPullback_comp (ZMod 2) (𝟙 Y) f hA'B' hB hidf n
  rw [← hL, ← hR]
  exact relPullback_eq_of_eq (ZMod 2)
    ((Category.comp_id f).trans (Category.id_comp f).symm) hfid n

end

end K1Injectivity.CharClass
