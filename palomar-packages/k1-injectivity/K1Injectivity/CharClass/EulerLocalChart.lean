/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-! # Charts around an isolated zero: homeomorphisms of punctured pairs -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A homeomorphism restricts to the punctured spaces.**  If `e : X ≃ₜ Y` then
`X ∖ {a} ≃ₜ Y ∖ {e a}`. -/
def homeomorphCompl (e : X ≃ₜ Y) (a : X) :
    ↥({a}ᶜ : Set X) ≃ₜ ↥({e a}ᶜ : Set Y) where
  toFun x := ⟨e x, fun h => x.2 (e.injective h)⟩
  invFun y := ⟨e.symm y, fun h =>
    y.2 ((e.apply_symm_apply (y : Y)).symm.trans (congrArg (e : X → Y) h))⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem homeomorphCompl_apply_coe (e : X ≃ₜ Y) (a : X) (x : ↥({a}ᶜ : Set X)) :
    ((homeomorphCompl e a x : ↥({e a}ᶜ : Set Y)) : Y) = e x := rfl

end K1Injectivity.CharClass
