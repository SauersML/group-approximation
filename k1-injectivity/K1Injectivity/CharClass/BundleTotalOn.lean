/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundlePairs

/-! # Complex vector bundles in the projection model, XXX: the total space over a -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open scoped Matrix
open K1Injectivity.STW59

namespace Bundle

section TotalOn

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem totalTrivOn_toFun_mem (p : Bundle X ι) (x₀ : X) (V : Set X)
    (w : Total (p.restrictTo V)) :
    intert p x₀ ((w : ↥V × (ι → ℂ)).1 : X) *ᵥ (w : ↥V × (ι → ℂ)).2 ∈ fibreSet (p x₀) := by
  show p x₀ *ᵥ (intert p x₀ _ *ᵥ _) = intert p x₀ _ *ᵥ _
  have hw := mem_totalSet_iff.mp w.2
  rw [restrictTo_apply] at hw
  rw [Matrix.mulVec_mulVec, ← intert_mul, ← Matrix.mulVec_mulVec, hw]

theorem totalTrivOn_invFun_mem (p : Bundle X ι) (x₀ : X) (V : Set X)
    (hV : V ⊆ trivSet p x₀) (w : ↥V × ↥(fibreSet (p x₀))) :
    (w.1, (intert p x₀ (w.1 : X))⁻¹ *ᵥ (w.2 : ι → ℂ)) ∈ totalSet (p.restrictTo V) := by
  show p (w.1 : X) *ᵥ ((intert p x₀ (w.1 : X))⁻¹ *ᵥ (w.2 : ι → ℂ))
    = (intert p x₀ (w.1 : X))⁻¹ *ᵥ (w.2 : ι → ℂ)
  rw [Matrix.mulVec_mulVec, ← inv_intert_mul (hV w.1.2), ← Matrix.mulVec_mulVec, w.2.2]

/-- **Local triviality of the total space over any subset of a trivialising
set.**  `totalTriv` is the case `V = trivSet p x₀`. -/
noncomputable def totalTrivOn (p : Bundle X ι) (x₀ : X) (V : Set X) (hV : V ⊆ trivSet p x₀) :
    Total (p.restrictTo V) ≃ₜ ↥V × ↥(fibreSet (p x₀)) where
  toFun w := ((w : ↥V × (ι → ℂ)).1,
    ⟨intert p x₀ ((w : ↥V × (ι → ℂ)).1 : X) *ᵥ (w : ↥V × (ι → ℂ)).2,
      totalTrivOn_toFun_mem p x₀ V w⟩)
  invFun w := ⟨(w.1, (intert p x₀ (w.1 : X))⁻¹ *ᵥ (w.2 : ι → ℂ)),
    totalTrivOn_invFun_mem p x₀ V hV w⟩
  left_inv w := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    show (intert p x₀ ((w : ↥V × (ι → ℂ)).1 : X))⁻¹
        *ᵥ (intert p x₀ ((w : ↥V × (ι → ℂ)).1 : X) *ᵥ (w : ↥V × (ι → ℂ)).2)
      = (w : ↥V × (ι → ℂ)).2
    rw [Matrix.mulVec_mulVec, inv_mul_intert (hV (w : ↥V × (ι → ℂ)).1.2), Matrix.one_mulVec]
  right_inv w := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    show intert p x₀ (w.1 : X) *ᵥ ((intert p x₀ (w.1 : X))⁻¹ *ᵥ (w.2 : ι → ℂ))
      = (w.2 : ι → ℂ)
    rw [Matrix.mulVec_mulVec, intert_mul_inv (hV w.1.2), Matrix.one_mulVec]
  continuous_toFun :=
    (continuous_fst.comp continuous_subtypeVal).prodMk
      ((((continuous_intert p x₀).comp
        (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal))).matrix_mulVec
        (continuous_snd.comp continuous_subtypeVal)).subtype_mk _)
  continuous_invFun :=
    ((continuous_fst.prodMk
      ((((continuous_inv_intert p x₀).comp (continuous_inclusion hV)).comp
        continuous_fst).matrix_mulVec
        (continuous_subtypeVal.comp continuous_snd)))).subtype_mk _

end TotalOn

end Bundle

/-- **`E(p)` is literally `V × ℂ^r` over any subset of a trivialising set.** -/
noncomputable def Bundle.totalTrivStdOn {X : Type} [TopologicalSpace X] {ι : Type}
    [Fintype ι] [DecidableEq ι] (p : Bundle X ι) (x₀ : X) (V : Set X)
    (hV : V ⊆ Bundle.trivSet p x₀) (r : ℕ) (hr : p.rank x₀ = r) :
    Bundle.Total (p.restrictTo V) ≃ₜ ↥V × (Fin r → ℂ) :=
  (Bundle.totalTrivOn p x₀ V hV).trans
    (Homeomorph.prodCongr (Homeomorph.refl _)
      (fibreEquivPi (p.isStarProjection x₀) r (by rw [Bundle.trace_eq_rank, hr])))

namespace Bundle

section TotalOnPair

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem totalTrivStdOn_snd_eq_zero_iff (p : Bundle X ι) (x₀ : X) (V : Set X)
    (hV : V ⊆ trivSet p x₀) (r : ℕ) (hr : p.rank x₀ = r) (w : Total (p.restrictTo V)) :
    (Bundle.totalTrivStdOn p x₀ V hV r hr w).2 = 0
      ↔ (w : ↥V × (ι → ℂ)).2 = 0 := by
  have hq : (p x₀).trace = (r : ℂ) := by rw [trace_eq_rank, hr]
  have hval : (Bundle.totalTrivStdOn p x₀ V hV r hr w).2
      = fibreEquivPi (p.isStarProjection x₀) r hq ((totalTrivOn p x₀ V hV w).2) := rfl
  rw [hval, fibreEquivPi_eq_zero_iff]
  constructor
  · intro h
    have h2 : intert p x₀ ((w : ↥V × (ι → ℂ)).1 : X) *ᵥ (w : ↥V × (ι → ℂ)).2 = 0 := h
    by_contra hne
    exact mulVec_ne_zero_of_isUnit
      (isUnit_det_intert (hV (w : ↥V × (ι → ℂ)).1.2)) hne h2
  · intro h
    show intert p x₀ ((w : ↥V × (ι → ℂ)).1 : X) *ᵥ (w : ↥V × (ι → ℂ)).2 = 0
    rw [h, Matrix.mulVec_zero]

/-- **The trivialisation over `V` as a map of pairs**, in the image form a
relative-cohomology congruence consumes. -/
theorem totalTrivStdOn_image_punctured (p : Bundle X ι) (x₀ : X) (V : Set X)
    (hV : V ⊆ trivSet p x₀) (r : ℕ) (hr : p.rank x₀ = r) :
    (Bundle.totalTrivStdOn p x₀ V hV r hr) ''
        {w : Total (p.restrictTo V) |
          (w : ↥V × (ι → ℂ)) ∈ puncturedSet (p.restrictTo V)}
      = {q : ↥V × (Fin r → ℂ) | q.2 ≠ 0} := by
  ext q
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact fun h => hw.2 ((totalTrivStdOn_snd_eq_zero_iff p x₀ V hV r hr w).mp h)
  · intro hq
    refine ⟨(Bundle.totalTrivStdOn p x₀ V hV r hr).symm q,
      ⟨((Bundle.totalTrivStdOn p x₀ V hV r hr).symm q).2, ?_⟩,
      (Bundle.totalTrivStdOn p x₀ V hV r hr).apply_symm_apply q⟩
    intro h
    refine hq ?_
    rw [← (Bundle.totalTrivStdOn p x₀ V hV r hr).apply_symm_apply q]
    exact (totalTrivStdOn_snd_eq_zero_iff p x₀ V hV r hr _).mpr h

end TotalOnPair

end Bundle

end CharClass
end K1Injectivity
