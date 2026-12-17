/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleLocal

/-! # Complex vector bundles in the projection model: the total space over an open set -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open scoped Matrix
open K1Injectivity.STW59

namespace Bundle

section TotalOver

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

theorem totalInclOn_mem (p : Bundle X ι) (U : Set X) (w : Total (p.restrictTo U)) :
    ((((w : ↥U × (ι → ℂ)).1 : X), (w : ↥U × (ι → ℂ)).2) : X × (ι → ℂ)) ∈ totalSet p :=
  w.2

/-- **The inclusion of the restricted total space**, forgetting that the base
point lies in `U`. -/
def totalInclOn (p : Bundle X ι) (U : Set X) : C(Total (p.restrictTo U), Total p) where
  toFun w := ⟨(((w : ↥U × (ι → ℂ)).1 : X), (w : ↥U × (ι → ℂ)).2), totalInclOn_mem p U w⟩
  continuous_toFun :=
    (((continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal))).prodMk
      (continuous_snd.comp continuous_subtypeVal)).subtype_mk _

/-- **The inclusion is a map of punctured pairs**, in both directions. -/
theorem totalInclOn_mem_puncturedSet_iff (p : Bundle X ι) (U : Set X)
    (w : Total (p.restrictTo U)) :
    ((totalInclOn p U w : Total p) : X × (ι → ℂ)) ∈ puncturedSet p
      ↔ (w : ↥U × (ι → ℂ)) ∈ puncturedSet (p.restrictTo U) :=
  ⟨fun h => ⟨w.2, h.2⟩, fun h => ⟨totalInclOn_mem p U w, h.2⟩⟩

end TotalOver

end Bundle

end CharClass
end K1Injectivity
