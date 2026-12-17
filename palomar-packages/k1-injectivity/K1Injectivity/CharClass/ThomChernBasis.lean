/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ChernClasses

/-! # The Chern relation in the Leray–Hirsch basis -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Polynomial

namespace K1Injectivity.CharClass

namespace ThomChern

noncomputable section

/-! ## 1. The Chern relation, solved for the top power -/

variable {A B : Type*} [CommRing A] [Ring B] [Algebra A B]

/-! ## 2. Functoriality of the total pullback -/

/-- `TotalH.map` is contravariantly functorial. -/
theorem totalMap_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (a : TotalH Z) :
    TotalH.map f (TotalH.map g a) = TotalH.map (f ≫ g) a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n a =>
      show TotalH.map f (TotalH.map g (TotalH.of Z n a)) = TotalH.map (f ≫ g) (TotalH.of Z n a)
      rw [TotalH.map_of, TotalH.map_of, TotalH.map_of, pull_comp]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The identity pulls back to the identity. -/
theorem totalMap_id {X : TopCat.{0}} (a : TotalH X) : TotalH.map (𝟙 X) a = a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n a =>
      show TotalH.map (𝟙 X) (TotalH.of X n a) = TotalH.of X n a
      rw [TotalH.map_of, pull_id]
  | add x y hx hy => rw [map_add, hx, hy]

end

end ThomChern

end K1Injectivity.CharClass
