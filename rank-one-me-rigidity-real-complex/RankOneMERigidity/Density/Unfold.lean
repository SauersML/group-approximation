/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Taut.Quotient.Unfold

/-!
# Two fundamental domains give the same integral

For functions that are invariant almost everywhere.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal Pointwise

namespace RankOneMERigidity.Lib.Forms

variable {G α : Type*} [Group G] [MulAction G α] [MeasurableSpace α] {μ : Measure α}

/-- A set that almost every orbit meets exactly once is a fundamental domain. -/
theorem isFundamentalDomain_of_existsUnique {s : Set α} (hs : MeasurableSet s)
    (h : ∀ᵐ x ∂μ, ∃! g : G, g • x ∈ s) : IsFundamentalDomain G s μ where
  nullMeasurableSet := hs.nullMeasurableSet
  ae_covers := h.mono fun _ hx => hx.exists
  aedisjoint := by
    intro a b hab
    change μ (a • s ∩ b • s) = 0
    refine measure_mono_null ?_ (ae_iff.1 h)
    rintro x ⟨ha, hb⟩ hx
    exact hab (inv_injective (hx.unique (Set.mem_smul_set_iff_inv_smul_mem.1 ha)
      (Set.mem_smul_set_iff_inv_smul_mem.1 hb)))

variable [Countable G] [MeasurableConstSMul G α] [SMulInvariantMeasure G α μ] {s t : Set α}

theorem setIntegral_eq_of_ae_invariant (hs : IsFundamentalDomain G s μ)
    (ht : IsFundamentalDomain G t μ) {f : α → ℂ} (hf : ∀ g : G, ∀ᵐ x ∂μ, f (g • x) = f x) :
    ∫ x in s, f x ∂μ = ∫ x in t, f x ∂μ ∧ (IntegrableOn f s μ → IntegrableOn f t μ) := by
  obtain ⟨f', he, hi⟩ := Lib.Taut.Quotient.exists_invariant_ae_eq (G := G) f hf
  have hes : f =ᵐ[μ.restrict s] f' := ae_restrict_of_ae he.symm
  have het : f =ᵐ[μ.restrict t] f' := ae_restrict_of_ae he.symm
  refine ⟨?_, fun h => ?_⟩
  · rw [integral_congr_ae hes, integral_congr_ae het]
    exact hs.setIntegral_eq ht hi
  · exact ((hs.integrableOn_iff ht hi).1 (h.congr_fun_ae hes)).congr_fun_ae het.symm

theorem setLIntegral_eq_of_ae_invariant (hs : IsFundamentalDomain G s μ)
    (ht : IsFundamentalDomain G t μ) {f : α → ℝ≥0∞} (hf : ∀ g : G, ∀ᵐ x ∂μ, f (g • x) = f x) :
    ∫⁻ x in s, f x ∂μ = ∫⁻ x in t, f x ∂μ := by
  obtain ⟨f', he, hi⟩ := Lib.Taut.Quotient.exists_invariant_ae_eq (G := G) f hf
  have hes : f =ᵐ[μ.restrict s] f' := ae_restrict_of_ae he.symm
  have het : f =ᵐ[μ.restrict t] f' := ae_restrict_of_ae he.symm
  rw [lintegral_congr_ae hes, lintegral_congr_ae het]
  exact hs.setLIntegral_eq ht f' hi

end RankOneMERigidity.Lib.Forms
