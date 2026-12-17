/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyParitySlice
public import K1Injectivity.CharClass.LemmaTwoStepCAbsEquiv

/-! # The slice, across the two models -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.STW59
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

variable {ℓ : ℕ}

/-- **The slice of `lixN`** at a point of the circle and a point of the sphere of
unit vectors: `y ↦ (p₁, (q₅, y))`. -/
def lixSlice (dd : Fin ℓ → ℕ) (p1 : ↥sphereOne) (q5 : ↥(unitVectors (Fin 3))) :
    KnTwo.YTop (baseY dd) ⟶ lixN dd :=
  cmap ⟨fun y => (p1, (q5, y)),
    continuous_const.prodMk (continuous_const.prodMk continuous_id)⟩

/-- **The two slices agree across the model homeomorphism.**  Both maps are
explicit, so this is pointwise. -/
theorem nSlice_comp_lixIso_inv (dd : Fin ℓ → ℕ) (p1 : ↥sphereOne) (p5 : Sphere 5) :
    KnTwo.nSlice (baseY dd) p5 p1 ≫ (Wu.lixIso dd).inv
      = lixSlice dd p1 (unitVectorsThreeHomeoSphere.symm p5) := by
  apply TopCat.Hom.ext
  ext y
  rfl

/-- **Hence the two restrictions agree.**  Restricting a class of `lixN` along its
own slice is the same as transporting it to the other model and restricting along
`nSlice`, which is the form `ChernSliceNatural` is stated in. -/
theorem pull_nSlice_lixIso (dd : Fin ℓ → ℕ) (p1 : ↥sphereOne) (p5 : Sphere 5)
    (k : ℕ) (z : Hmod2 (lixN dd) k) :
    pull (KnTwo.nSlice (baseY dd) p5 p1) k (pull (Wu.lixIso dd).inv k z)
      = pull (lixSlice dd p1 (unitVectorsThreeHomeoSphere.symm p5)) k z := by
  rw [← pull_comp, nSlice_comp_lixIso_inv]

end

end K1Injectivity.CharClass
