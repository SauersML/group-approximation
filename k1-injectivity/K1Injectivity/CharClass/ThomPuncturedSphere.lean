/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-! # A punctured sphere is contractible -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The source of the stereographic projection centred at `v` is the complement of `v`.
(Mathlib states it with the point spelled `⟨↑v, _⟩`; `Subtype.coe_eta` closes the gap.) -/
theorem stereographic_source_eq_compl (v : sphere (0 : E) 1) :
    (stereographic (norm_eq_of_mem_sphere v)).source
      = ({v}ᶜ : Set ↥(sphere (0 : E) 1)) := by
  simp

/-- **Stereographic projection identifies a punctured sphere with a real vector space.**
The vector space is the orthogonal complement of the puncture. -/
noncomputable def spherePuncturedHomeo (v : sphere (0 : E) 1) :
    ↥({v}ᶜ : Set ↥(sphere (0 : E) 1)) ≃ₜ ↥((ℝ ∙ (v : E))ᗮ) :=
  (Homeomorph.setCongr (stereographic_source_eq_compl v).symm).trans
    ((stereographic (norm_eq_of_mem_sphere v)).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic_target (norm_eq_of_mem_sphere v))).trans
        (Homeomorph.Set.univ _)))

/-- **A punctured sphere is contractible.**  This is the base case `S^n ∖ pt ≃ pt` of the
punctured-product recursion; combined with `H^k(S^n; F₂) = 0` for `k > n` it gives
`PuncturedAcyclic ↥(sphere (0 : E) 1) n v` through
`puncturedAcyclic_of_contractible`. -/
instance contractibleSpace_sphere_compl (v : sphere (0 : E) 1) :
    ContractibleSpace ↥({v}ᶜ : Set ↥(sphere (0 : E) 1)) :=
  (spherePuncturedHomeo v).contractibleSpace

end K1Injectivity.CharClass
