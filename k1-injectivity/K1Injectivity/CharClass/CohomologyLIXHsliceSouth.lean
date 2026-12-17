/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyLIXHsliceClosed

/-! # The slice identification at the south pole -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.STW59

namespace K1Injectivity.CharClass

noncomputable section

variable {ℓ : ℕ}

/-- **`hslice` at the south pole.**  The sphere coordinate stays free, since the
slice equation quantifies over the whole base point; only the circle coordinate is
constrained, and of the two poles this is the one `lixZero` takes. -/
theorem hslice_of_chernSliceValue_south (dd : Fin ℓ → ℕ)
    (p5 : Singular.Sphere 5)
    (P : LixFamily dd) (hcont : Continuous P)
    (hproj : ∀ p, IsStarProjection (P p)) (s : ℕ) (hs1 : 1 ≤ s)
    (hs : ∀ x, (⟨P, hcont, hproj⟩ :
      Bundle (↥sphereOne × baseM dd) (VIdx dd ⊕ VIdx dd)).rank x = s)
    (γ : ℕ → TotalH (lixN dd))
    (hg : ∀ k : ℕ, γ k = TotalH.of (lixN dd) (2 * k) (lixChern dd P hcont hproj k))
    (gen : Fin ℓ → TotalH (KnTwo.YTop (baseY dd)))
    (hval : KnTwo.ChernSliceValue (baseY dd)
      (LH.chernOf
        (Bundle.comap (lixSliceMap dd _root_.K1Injectivity.CharClass.southPole
            (unitVectorsThreeHomeoSphere.symm p5))
          (⟨P, hcont, hproj⟩ :
            Bundle (↥sphereOne × baseM dd) (VIdx dd ⊕ VIdx dd))) s
        (fun y => hs (lixSliceMap dd _root_.K1Injectivity.CharClass.southPole
          (unitVectorsThreeHomeoSphere.symm p5) y)) hs1) gen dd) :
    ∀ q : ℕ, Wu.splitA dd
        (Wu.chernSplitOfGraded dd γ (fun k => lixChern dd P hcont hproj k) hg) q
      = (sliceClass (Finset.univ : Finset (Fin ℓ)) gen dd).coeff q :=
  hslice_of_chernSliceValue dd p5 _root_.K1Injectivity.CharClass.southPole
    P hcont hproj s hs1 hs γ hg gen hval

end

end K1Injectivity.CharClass
