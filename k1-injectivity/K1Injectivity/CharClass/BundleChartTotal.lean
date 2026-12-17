/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleGysinPieces

/-! # Complex vector bundles in the projection model: the chart open set is the total space -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open scoped Matrix
open K1Injectivity.STW59

namespace Bundle

section ChartTotal

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The chart open of `P(p ⊕ 1)` is the total space of `p`.** -/
noncomputable def chartOpensHomeoTotal (p : Bundle X ι) :
    ↥(chartOpensSet p) ≃ₜ Total p :=
  (chartHomeoOpens p).symm.trans (totalHomeoChart p).symm

/-- **It is a map of pairs.**  A point of the chart lies off the zero section
exactly when its total-space image does. -/
theorem chartOpensHomeoTotal_mem_puncturedSet (p : Bundle X ι) (z : ↥(chartOpensSet p)) :
    ((chartOpensHomeoTotal p z : Total p) : X × (ι → ℂ)) ∈ puncturedSet p
      ↔ (z : Proj p.plusOne) ∈ notZeroOpensSet p := by
  set c : Chart p := (chartHomeoOpens p).symm z with hc
  have hv : chartOpensHomeoTotal p z = totalOf p c := rfl
  constructor
  · intro h
    have h2 := (chartOf_mem_notZeroSet_iff p (totalOf p c)).mpr (by
      rw [← hv]; exact h.2)
    rw [chartOf_totalOf] at h2
    exact h2.2
  · intro h
    refine ⟨(totalOf p c).2, ?_⟩
    have h2 : (chartOf p (totalOf p c) : X × Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ)
        ∈ notZeroSet p := by
      rw [chartOf_totalOf]
      exact ⟨(z : Proj p.plusOne).2, h⟩
    have h3 := (chartOf_mem_notZeroSet_iff p (totalOf p c)).mp h2
    rw [hv]
    exact h3

end ChartTotal

end Bundle

end CharClass
end K1Injectivity
