/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXChernSlice

/-! # `ChernSliceNatural` for `lixChern`, in the shape `hslice` asks for -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open CategoryTheory
open K1Injectivity.STW59
open K1Injectivity.CharClass.Bundle

noncomputable section

set_option linter.unusedSectionVars false

variable {ℓ : ℕ}

/-- **`hnat`, discharged.**  For a family of constant positive rank on `N`, the
class transported to `KnTwo`'s model and restricted along `nSlice` is the class of
the family restricted along the slice of `lixN` itself.

The proof is `pull_nSlice_lixIso` composed with `pull_lixChern_lixSlice`: the
first identifies the two restrictions, the second is naturality at `lixN`.  The
bundle never crosses `Wu.lixIso`. -/
theorem chernSliceNatural_lixChern (dd : Fin ℓ → ℕ)
    (p5 : Singular.Sphere 5) (p1 : ↥sphereOne)
    (P : LixFamily dd) (hcont : Continuous P)
    (hproj : ∀ p, IsStarProjection (P p)) (s : ℕ) (hs1 : 1 ≤ s)
    (hs : ∀ x, (⟨P, hcont, hproj⟩ :
      Bundle (↥sphereOne × baseM dd) (VIdx dd ⊕ VIdx dd)).rank x = s) :
    KnTwo.ChernSliceNatural (baseY dd) p5 p1
      (fun k => pull (Wu.lixIso dd).inv (2 * k) (lixChern dd P hcont hproj k))
      (LH.chernOf
        (comap (lixSliceMap dd p1 (unitVectorsThreeHomeoSphere.symm p5))
          (⟨P, hcont, hproj⟩ :
            Bundle (↥sphereOne × baseM dd) (VIdx dd ⊕ VIdx dd))) s
        (fun y => hs (lixSliceMap dd p1
          (unitVectorsThreeHomeoSphere.symm p5) y)) hs1) :=
  fun k =>
    (pull_nSlice_lixIso dd p1 p5 (2 * k) (lixChern dd P hcont hproj k)).trans
      (pull_lixChern_lixSlice dd p1 (unitVectorsThreeHomeoSphere.symm p5) P hcont
        hproj s hs1 hs k)

end

end CharClass
end K1Injectivity
