/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyChartSurj
public import K1Injectivity.CharClass.ProjectiveSpaceInterVanish

/-! # Classes pulled back from the projective factor die on the intersection -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular
open K1Injectivity.STW59
open K1Injectivity.CharClass.CPn

namespace K1Injectivity.CharClass

noncomputable section

namespace KnCP

variable (U : Type) [TopologicalSpace U] (d : ℕ)

/-- The membership proof is the one the point already carries, because
the product intersection is the preimage of theirs under the second projection. -/
def interToInterSpace : TopCat.of ↥(interUSet U d) ⟶ interSpace d :=
  cmap ⟨fun p => ⟨(p : U × CP (d + 1)).2, p.2⟩,
    (continuous_snd.comp continuous_subtypeVal).subtype_mk _⟩

/-- The projection of the whole product to the projective factor. -/
abbrev cpPrCP : cpProdTop U d ⟶ CPtop (d + 1) := cmap ContinuousMap.snd

end KnCP

end

end K1Injectivity.CharClass
