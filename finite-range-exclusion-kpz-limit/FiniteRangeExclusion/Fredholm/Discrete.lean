/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Fredholm.Series
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Fredholm's series for finite matrices, and change of measure

* `det_one_sub_eq_fredholmDet`: for the counting measure on a finite type the series is `det (1-K)`.
* `fredholmDet_map`: the series of `K` for `map g μ` is the series of `K ∘ g` for `μ`.
* `fredholmDet_smul`: a factor of the measure can be put on the kernel.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix MeasureTheory
open scoped Nat ENNReal

namespace FiniteRangeExclusion.Fredholm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `det (1 + A)` is the sum of the principal minors. -/
theorem det_one_add_eq_sum_minors (A : Matrix ι ι ℝ) :
    (1 + A).det = ∑ s : Finset ι,
      (A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  let D := (detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ)
  have h : (1 + A).det = D ((fun i => A i) + fun i => (1 : Matrix ι ι ℝ) i) := by
    rw [add_comm]
    rfl
  have h2 := D.toMultilinearMap.map_add_univ (fun i => A i) (fun i => (1 : Matrix ι ι ℝ) i)
  rw [h]
  refine h2.trans (sum_congr rfl fun s _ => ?_)
  exact det_piecewise_one_eq_submatrix_det A s

theorem sum_det_fun_eq (A : Matrix ι ι ℝ) (n : ℕ) :
    ∑ f : Fin n → ι, (A.submatrix f f).det
      = n ! * ∑ s ∈ univ.powersetCard n,
          (A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  have h0 : ∀ f : Fin n → ι, ¬ Function.Injective f → (A.submatrix f f).det = 0 := by
    intro f hf
    obtain ⟨a, b, hab, hne⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
      simpa [Function.Injective] using hf
    refine det_zero_of_row_eq hne ?_
    funext j
    simp [hab]
  set img : (Fin n → ι) → Finset ι := fun f => univ.image f with himg
  have h1 : ∑ f : Fin n → ι, (A.submatrix f f).det
      = ∑ f ∈ univ.filter (fun f : Fin n → ι => Function.Injective f), (A.submatrix f f).det := by
    refine (sum_filter_of_ne fun f _ hf => ?_).symm
    by_contra h
    exact hf (h0 f h)
  have h2 : ∀ f ∈ univ.filter (fun f : Fin n → ι => Function.Injective f),
      img f ∈ univ.powersetCard n := by
    intro f hf
    rw [mem_filter] at hf
    rw [mem_powersetCard]
    exact ⟨subset_univ _, by rw [himg, card_image_of_injective _ hf.2, card_univ, Fintype.card_fin]⟩
  rw [h1, ← sum_fiberwise_of_maps_to h2, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_powersetCard] at hs
  have hcard : Fintype.card (Fin n ≃ s) = n ! := by
    have e : Fin n ≃ s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs.2])).symm
    rw [Fintype.card_equiv e, Fintype.card_fin]
  have hval : ∀ e : Fin n ≃ s, (A.submatrix (fun i => (e i : ι)) fun i => (e i : ι)).det
      = (A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
    intro e
    rw [← det_submatrix_equiv_self e]
    rfl
  have hbij : ∑ e : Fin n ≃ s, (A.submatrix (fun i => (e i : ι)) fun i => (e i : ι)).det
      = ∑ f ∈ (univ.filter fun f : Fin n → ι => Function.Injective f) with img f = s,
          (A.submatrix f f).det := by
    refine sum_bij (fun e _ => fun i => (e i : ι)) (fun e _ => ?_) (fun e _ e' _ h => ?_)
      (fun f hf => ?_) (fun e _ => rfl)
    · have hinj : Function.Injective fun i => (e i : ι) :=
        Subtype.val_injective.comp e.injective
      rw [mem_filter, mem_filter]
      refine ⟨⟨mem_univ _, hinj⟩, ?_⟩
      ext x
      simp only [himg, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).2
      · intro hx
        exact ⟨e.symm ⟨x, hx⟩, by simp⟩
    · ext i
      exact congrFun h i
    · rw [mem_filter, mem_filter] at hf
      have hmem : ∀ i, f i ∈ s := by
        intro i
        rw [← hf.2]
        exact mem_image_of_mem _ (mem_univ i)
      have hb : Function.Bijective fun i => (⟨f i, hmem i⟩ : s) := by
        refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h => ?_, ?_⟩
        · exact hf.1.2 (congrArg Subtype.val h)
        · rw [Fintype.card_fin, Fintype.card_coe, hs.2]
      exact ⟨Equiv.ofBijective _ hb, mem_univ _, rfl⟩
  rw [← hbij, sum_congr rfl fun e _ => hval e, sum_const, card_univ, hcard, nsmul_eq_mul]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- For the counting measure on a finite type, Fredholm's series is the determinant. -/
theorem fredholmDet_count (K : ι → ι → ℝ) :
    fredholmDet Measure.count K = (1 - Matrix.of K).det := by
  have hpi : ∀ n : ℕ, Measure.pi (fun _ : Fin n => (Measure.count : Measure ι)) = Measure.count := by
    intro n
    refine Measure.ext_of_singleton fun z => ?_
    rw [← Set.univ_pi_singleton z, Measure.pi_pi, Set.univ_pi_singleton z]
    simp
  have hterm : ∀ n, fredholmTerm Measure.count K n
      = ∑ s ∈ univ.powersetCard n, ((-Matrix.of K).submatrix
          (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
    intro n
    have e : ∀ z : Fin n → ι,
        (-1 : ℝ) ^ n * (minor K z).det = ((-Matrix.of K).submatrix z z).det := by
      intro z
      have : (-Matrix.of K).submatrix z z = -(minor K z) := rfl
      rw [this, det_neg, Fintype.card_fin]
    unfold fredholmTerm
    rw [hpi, integral_count, div_mul_eq_mul_div, mul_sum, sum_congr rfl fun z _ => e z,
      sum_det_fun_eq, mul_div_cancel_left₀]
    exact_mod_cast n.factorial_ne_zero
  unfold fredholmDet
  rw [tsum_congr hterm, tsum_eq_sum (s := range (Fintype.card ι + 1)), sub_eq_add_neg,
    det_one_add_eq_sum_minors, ← powerset_univ, sum_powerset, card_univ]
  intro n hn
  rw [mem_range] at hn
  rw [powersetCard_eq_empty.2 (by rw [card_univ]; omega), sum_empty]

section Change

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem fredholmDet_map (μ : Measure α) [SigmaFinite μ] (g : α → β) (hg : Measurable g)
    [SigmaFinite (μ.map g)] (K : β → β → ℝ) (hK : Measurable (Function.uncurry K)) :
    fredholmDet (μ.map g) K = fredholmDet μ fun x y => K (g x) (g y) := by
  unfold fredholmDet
  refine tsum_congr fun n => ?_
  unfold fredholmTerm
  congr 1
  rw [← Measure.pi_map_pi (fun _ => hg.aemeasurable), integral_map]
  · rfl
  · have h : Measurable fun (z : Fin n → α) (i : Fin n) => g (z i) :=
      measurable_pi_iff.2 fun i => hg.comp (measurable_pi_apply i)
    exact h.aemeasurable
  · exact (measurable_det_minor hK n).aestronglyMeasurable

theorem pi_smul_const (μ : Measure α) [SigmaFinite μ] (c : ℝ≥0∞) (hc : c ≠ ⊤) (n : ℕ) :
    Measure.pi (fun _ : Fin n => c • μ) = c ^ n • Measure.pi fun _ : Fin n => μ := by
  haveI : SigmaFinite (c • μ) := by
    have : c • μ = c.toNNReal • μ := by
      conv_lhs => rw [← ENNReal.coe_toNNReal hc]
      rfl
    rw [this]
    infer_instance
  refine Measure.pi_eq fun s _ => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

theorem fredholmDet_smul (μ : Measure α) [SigmaFinite μ] (c : ℝ) (hc : 0 ≤ c)
    (K : α → α → ℝ) :
    fredholmDet (ENNReal.ofReal c • μ) K = fredholmDet μ fun x y => c * K x y := by
  unfold fredholmDet
  refine tsum_congr fun n => ?_
  unfold fredholmTerm
  congr 1
  have e : ∀ z : Fin n → α, (minor (fun x y => c * K x y) z).det = c ^ n * (minor K z).det := by
    intro z
    have : minor (fun x y => c * K x y) z = c • minor K z := rfl
    rw [this, det_smul, Fintype.card_fin]
  rw [pi_smul_const μ _ ENNReal.ofReal_ne_top, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hc, smul_eq_mul, integral_congr_ae (Filter.Eventually.of_forall e),
    integral_const_mul]

end Change

end FiniteRangeExclusion.Fredholm
