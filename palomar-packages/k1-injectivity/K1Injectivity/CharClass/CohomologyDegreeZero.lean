/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyBasic
public import K1Injectivity.Singular.AlexanderWhitneyChainMapMore
public import K1Injectivity.Singular.AlexanderWhitneyFaceMapsMore
public import K1Injectivity.Singular.CupProductMore
public import K1Injectivity.Singular.Degree0
public import K1Injectivity.Singular.SmallChainsMore

/-! # Degree zero: the class map is injective, and the unit is nonzero -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

/-- **In degree zero the class map is injective.**  The differential into degree
`0` is zero, so `homologyπ` is an isomorphism there. -/
theorem cocycleClass_zero_injective (X : TopCat.{0})
    (φ : singularCochainGroup (ZMod 2) X 0) (hφ : cochainCoboundary (ZMod 2) X 0 φ = 0)
    (h : cocycleClass X 0 φ hφ = 0) : φ = 0 := by
  have : IsIso ((cochainCxZMod2 X).homologyπ 0) :=
    (cochainCxZMod2 X).isIso_homologyπ 0 0 (by simp [ComplexShape.prev])
      ((cochainCxZMod2 X).shape 0 0 (by simp))
  have hinj : Function.Injective ((cochainCxZMod2 X).homologyπ 0).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hcyc : (cochainCxZMod2 X).cyclesMk φ 1 (ComplexShape.next_eq' _ rfl) hφ = 0 :=
    hinj (by rw [map_zero]; exact h)
  have h2 : ((cochainCxZMod2 X).iCycles 0).hom
      ((cochainCxZMod2 X).cyclesMk φ 1 (ComplexShape.next_eq' _ rfl) hφ) = φ :=
    iCycles_cyclesMk X 0 φ hφ
  rw [hcyc, map_zero] at h2
  exact h2.symm

/-- **The unit class is nonzero.**  For a nonempty space the class
`1 ∈ H^0(X; F₂)` does not vanish. -/
theorem one_ne_zero_cohZero (X : TopCat.{0}) [Nonempty X] : one X ≠ (0 : Hmod2 X 0) := by
  intro h
  rw [one_eq_cocycleClass] at h
  have h0 := cocycleClass_zero_injective X _ (cochainCoboundary_cochainOne X) h
  have hev : cochainEval 0 (cochainOne (R := ZMod 2) (Z := X))
      (pointSimplex X (Classical.arbitrary X)) = 0 := by
    rw [h0]
    exact cochainEval_zero 0 _
  rw [cochainOne_eval] at hev
  exact one_ne_zero hev

end

end K1Injectivity.CharClass
