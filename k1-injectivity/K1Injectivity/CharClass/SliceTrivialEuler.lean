/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ChernSplitFactor
public import K1Injectivity.CharClass.CohomologyContractible

/-! # A constant line has vanishing Euler class -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open scoped Matrix
open K1Injectivity.CharClass.Bundle
open K1Injectivity.CharClass.CPn
open K1Injectivity.CharClass.LH

noncomputable section

/-- **A constant line has vanishing Euler class.**  Its classifying map is
constant, so it factors through a point. -/
theorem lineEulerOf_const {X : Type} [TopologicalSpace X] [Nonempty X] {ι : Type}
    [Fintype ι] [DecidableEq ι] (L : Bundle X ι) (hL : ∀ x, (L x).trace = 1)
    (hconst : ∀ x y : X, L x = L y) : lineEulerOf L hL = 0 := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  set P := pushforward (tautEmbOf ι) (tautEmbOf_injective ι) L with hPdef
  set hPtr := trace_pushforward_one (tautEmbOf ι) (tautEmbOf_injective ι) L hL with hPtrdef
  have hPconst : ∀ x : X, P x = P x₀ := by
    intro x
    show coordIncl (tautEmbOf ι) * L x * (coordIncl (tautEmbOf ι))ᴴ
      = coordIncl (tautEmbOf ι) * L x₀ * (coordIncl (tautEmbOf ι))ᴴ
    rw [hconst x x₀]
  show eulerOfBundle (show 1 ≤ 1 + tautCardOf ι by omega) P hPtr = 0
  refine eulerOfBundle_eq_zero_of_factors (show 1 ≤ 1 + tautCardOf ι by omega) P hPtr
    (TopCat.ofHom ⟨fun _ => (), continuous_const⟩)
    (TopCat.ofHom ⟨fun _ => classifyOne P hPtr x₀, continuous_const⟩) ?_
    (fun a => cohomology_eq_zero_of_contractible Unit 2 (by omega) a)
  exact TopCat.hom_ext (ContinuousMap.ext fun x => Subtype.ext (hPconst x))

end

end CharClass
end K1Injectivity
