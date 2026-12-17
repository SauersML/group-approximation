/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyLIXHslice
public import K1Injectivity.CharClass.LIXChernSliceNatural

/-! # The slice identification, from one value -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.STW59
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

variable {ℓ : ℕ}

/-- **`hslice` over `ChernSliceValue` alone.**  The naturality half is discharged,
so the only property of the Chern class still asked for is its value on the
restricted family. -/
theorem hslice_of_chernSliceValue (dd : Fin ℓ → ℕ) (p5 : Sphere 5) (p1 : ↥sphereOne)
    (P : LixFamily dd) (hcont : Continuous P)
    (hproj : ∀ p, IsStarProjection (P p)) (s : ℕ) (hs1 : 1 ≤ s)
    (hs : ∀ x, (⟨P, hcont, hproj⟩ :
      Bundle (↥sphereOne × baseM dd) (VIdx dd ⊕ VIdx dd)).rank x = s)
    (γ : ℕ → TotalH (lixN dd))
    (hg : ∀ k : ℕ, γ k = TotalH.of (lixN dd) (2 * k) (lixChern dd P hcont hproj k))
    (gen : Fin ℓ → TotalH (KnTwo.YTop (baseY dd)))
    (hval : KnTwo.ChernSliceValue (baseY dd)
      (LH.chernOf
        (Bundle.comap (lixSliceMap dd p1 (unitVectorsThreeHomeoSphere.symm p5))
          (⟨P, hcont, hproj⟩ :
            Bundle (↥sphereOne × baseM dd) (VIdx dd ⊕ VIdx dd))) s
        (fun y => hs (lixSliceMap dd p1 (unitVectorsThreeHomeoSphere.symm p5) y))
        hs1) gen dd) :
    ∀ q : ℕ, Wu.splitA dd
        (Wu.chernSplitOfGraded dd γ (fun k => lixChern dd P hcont hproj k) hg) q
      = (sliceClass (Finset.univ : Finset (Fin ℓ)) gen dd).coeff q :=
  hslice_of_props dd p5 p1 γ (fun k => lixChern dd P hcont hproj k) hg _ gen
    (chernSliceNatural_lixChern dd p5 p1 P hcont hproj s hs1 hs) hval

end

end K1Injectivity.CharClass
