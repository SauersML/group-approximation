/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyLIXSliceBridge

/-! # The slice identification, from naturality and one value -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.STW59
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

variable {ℓ : ℕ}

/-- **`hslice` from the two properties of the Chern class.**  Nothing else about
the class enters, and the two properties are the ones stated at `KnTwo`: the class
restricts along the slice to the class of the restricted family, and that class is
the slice polynomial. -/
theorem hslice_of_props (dd : Fin ℓ → ℕ) (p5 : Sphere 5) (p1 : Sphere 1)
    (γ : ℕ → TotalH (lixN dd)) (g : ∀ k : ℕ, Hmod2 (lixN dd) (2 * k))
    (hg : ∀ k : ℕ, γ k = TotalH.of (lixN dd) (2 * k) (g k))
    (v : ∀ k : ℕ, Hmod2 (KnTwo.YTop (baseY dd)) (2 * k))
    (gen : Fin ℓ → TotalH (KnTwo.YTop (baseY dd)))
    (hnat : KnTwo.ChernSliceNatural (baseY dd) p5 p1
      (fun k => pull (Wu.lixIso dd).inv (2 * k) (g k)) v)
    (hval : KnTwo.ChernSliceValue (baseY dd) v gen dd) :
    ∀ q : ℕ, Wu.splitA dd (Wu.chernSplitOfGraded dd γ g hg) q
      = (sliceClass (Finset.univ : Finset (Fin ℓ)) gen dd).coeff q :=
  fun q => KnTwo.totalH_alpha_eq_sliceClass (baseY dd) p5 p1
    (fun k => TotalH.map (Wu.lixIso dd).inv (γ k))
    (Wu.chernSplitOfGraded dd γ g hg)
    (fun k => pull (Wu.lixIso dd).inv (2 * k) (g k))
    (fun k => by rw [hg k, TotalH.map_of])
    v gen dd hnat hval q

end

end K1Injectivity.CharClass
