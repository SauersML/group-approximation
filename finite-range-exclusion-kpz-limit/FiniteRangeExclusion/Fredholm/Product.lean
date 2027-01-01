/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Fredholm.Discrete
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Conjugation, restriction and products

Three invariances of Fredholm's series: conjugation of the kernel, restriction of the measure to
a set, and the splitting of `Fin m × ℝ` into a finite sum of integrals.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace FiniteRangeExclusion.Fredholm

variable {α : Type*} [MeasurableSpace α]

theorem fredholmDet_conj (μ : Measure α) (K : α → α → ℝ) (w : α → ℝ) (hw : ∀ x, w x ≠ 0) :
    fredholmDet μ (fun x y => w x * K x y / w y) = fredholmDet μ K := by
  unfold fredholmDet
  refine tsum_congr fun n => ?_
  unfold fredholmTerm
  congr 2
  funext z
  have e : minor (fun x y => w x * K x y / w y) z
      = Matrix.diagonal (fun i => w (z i)) * minor K z * Matrix.diagonal (fun i => (w (z i))⁻¹) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [minor, Matrix.of_apply]
    ring
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Finset.prod_inv_distrib, mul_comm (∏ i, w (z i)), mul_assoc,
    mul_inv_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => hw _), mul_one]

open scoped Classical in
/-- The kernel cut to a set. -/
noncomputable def cut (s : Set α) (K : α → α → ℝ) (x y : α) : ℝ :=
  if x ∈ s ∧ y ∈ s then K x y else 0

theorem det_minor_cut (s : Set α) (K : α → α → ℝ) {n : ℕ} (z : Fin n → α) :
    (minor (cut s K) z).det
      = (univ.pi fun _ : Fin n => s).indicator (fun z => (minor K z).det) z := by
  by_cases h : z ∈ univ.pi fun _ : Fin n => s
  · rw [indicator_of_mem h]
    congr 1
    ext i j
    simp only [minor, Matrix.of_apply, cut]
    rw [if_pos ⟨h i (mem_univ _), h j (mem_univ _)⟩]
  · rw [indicator_of_notMem h]
    simp only [mem_univ_pi, not_forall] at h
    obtain ⟨i, hi⟩ := h
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    simp only [minor, Matrix.of_apply, cut]
    rw [if_neg fun h => hi h.1]

theorem fredholmDet_restrict (μ : Measure α) [SigmaFinite μ] {s : Set α} (hs : MeasurableSet s)
    (K : α → α → ℝ) : fredholmDet (μ.restrict s) K = fredholmDet μ (cut s K) := by
  unfold fredholmDet
  refine tsum_congr fun n => ?_
  unfold fredholmTerm
  congr 1
  rw [← Measure.restrict_pi_pi]
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ => hs)]
  exact integral_congr_ae (ae_of_all _ fun z => (det_minor_cut s K z).symm)

/-- Fredholm's series on `Fin m × ℝ`, written as finite sums of integrals over `ℝⁿ`. -/
theorem fredholmTerm_count_prod {m : ℕ} (K : Fin m × ℝ → Fin m × ℝ → ℝ) (n : ℕ)
    (h : Integrable (fun z : Fin n → Fin m × ℝ => (minor K z).det)
      (Measure.pi fun _ => (Measure.count : Measure (Fin m)).prod volume)) :
    ∫ z : Fin n → Fin m × ℝ, (minor K z).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin m)).prod volume)
      = ∑ i : Fin n → Fin m, ∫ u : Fin n → ℝ, (minor K fun p => (i p, u p)).det := by
  set μ : Measure (Fin m) := Measure.count with hμ
  have hmp := measurePreserving_arrowProdEquivProdArrow (Fin m) ℝ (Fin n) (fun _ => μ)
    (fun _ => volume)
  set e := MeasurableEquiv.arrowProdEquivProdArrow (Fin m) ℝ (Fin n) with he
  set f : (Fin n → Fin m) × (Fin n → ℝ) → ℝ := fun q => (minor K (e.symm q)).det with hf
  have h1 : ∫ z : Fin n → Fin m × ℝ, (minor K z).det ∂(Measure.pi fun _ => μ.prod volume)
      = ∫ q, f q ∂((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ => volume)) := by
    rw [← hmp.integral_comp' f]
    simp only [hf, e.symm_apply_apply]
  have hi : Integrable f ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ => volume)) := by
    refine (hmp.integrable_comp_emb e.measurableEmbedding).1 ?_
    have : f ∘ e = fun z => (minor K z).det := by
      funext z
      simp only [hf, Function.comp, e.symm_apply_apply]
    rw [this]
    exact h
  have hpi : Measure.pi (fun _ : Fin n => μ) = Measure.count := by
    refine Measure.ext_of_singleton fun z => ?_
    rw [← Set.univ_pi_singleton z, Measure.pi_pi, Set.univ_pi_singleton z]
    simp [hμ]
  rw [h1, integral_prod f hi, hpi]
  rw [integral_fintype (.of_finite)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, ← volume_pi]
  rfl

end FiniteRangeExclusion.Fredholm
