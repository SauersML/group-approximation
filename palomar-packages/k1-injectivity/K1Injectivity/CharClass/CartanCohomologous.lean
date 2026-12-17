/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodCupOne

/-! # Cohomologous cocycles have the same class -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits AlgebraicTopology Simplicial SimplexCategory
open K1Injectivity.Singular
open K1Injectivity.Singular.AlexanderWhitney

namespace K1Injectivity.CharClass

noncomputable section

/-- **Adding a coboundary does not change the cohomology class.** -/
theorem cocycleClass_add_coboundary (X : TopCat.{0}) (m : ℕ)
    (ψ : singularCochainGroup (ZMod 2) X (m + 1))
    (hψ : cochainCoboundary (ZMod 2) X (m + 1) ψ = 0)
    (η : singularCochainGroup (ZMod 2) X m)
    (hsum : cochainCoboundary (ZMod 2) X (m + 1)
      (ψ + cochainCoboundary (ZMod 2) X m η) = 0) :
    cocycleClass X (m + 1) (ψ + cochainCoboundary (ZMod 2) X m η) hsum
      = cocycleClass X (m + 1) ψ hψ := by
  rw [cocycleClass_add X (m + 1) ψ (cochainCoboundary (ZMod 2) X m η) hψ
      (cochainCoboundary_cochainCoboundary X m η) hsum,
    cocycleClass_coboundary_zero, add_zero]

/-- **Cohomologous cocycles have the same class.** -/
theorem cocycleClass_eq_of_add_coboundary (X : TopCat.{0}) (m : ℕ)
    (φ ψ : singularCochainGroup (ZMod 2) X (m + 1))
    (hφ : cochainCoboundary (ZMod 2) X (m + 1) φ = 0)
    (hψ : cochainCoboundary (ZMod 2) X (m + 1) ψ = 0)
    (η : singularCochainGroup (ZMod 2) X m)
    (h : φ = ψ + cochainCoboundary (ZMod 2) X m η) :
    cocycleClass X (m + 1) φ hφ = cocycleClass X (m + 1) ψ hψ := by
  subst h
  exact cocycleClass_add_coboundary X m ψ hψ η hφ

end

end K1Injectivity.CharClass
