/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ThomBridgeNaturalHyper

/-! # A commuting square of spaces gives a commuting square of relative pullbacks -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace K1Injectivity.CharClass

noncomputable section

variable {W X Y Z : TopCat.{0}}

/-- **A commuting square of spaces gives a commuting square of relative
pullbacks.**  The six map-of-pairs conditions are arguments, so the statement
holds of whatever supplies them; only `hcomm` carries content. -/
theorem relPullback_comm_of_map_eq (a : Y ⟶ X) (b : W ⟶ Y) (c : Z ⟶ X) (d : W ⟶ Z)
    (hcomm : b ≫ a = d ≫ c)
    {A : Set X} {B : Set Y} {C : Set Z} {D : Set W}
    (ha : ∀ x ∈ B, (ConcreteCategory.hom a) x ∈ A)
    (hb : ∀ x ∈ D, (ConcreteCategory.hom b) x ∈ B)
    (hc : ∀ x ∈ C, (ConcreteCategory.hom c) x ∈ A)
    (hd : ∀ x ∈ D, (ConcreteCategory.hom d) x ∈ C)
    (hba : ∀ x ∈ D, (ConcreteCategory.hom (b ≫ a)) x ∈ A)
    (hdc : ∀ x ∈ D, (ConcreteCategory.hom (d ≫ c)) x ∈ A)
    (n : ℕ) :
    relPullback (ZMod 2) a ha n ≫ relPullback (ZMod 2) b hb n
      = relPullback (ZMod 2) c hc n ≫ relPullback (ZMod 2) d hd n := by
  rw [← relPullback_comp (ZMod 2) b a hb ha hba n,
    ← relPullback_comp (ZMod 2) d c hd hc hdc n]
  exact relPullback_eq_of_eq (ZMod 2) hcomm hba n

end

end K1Injectivity.CharClass
