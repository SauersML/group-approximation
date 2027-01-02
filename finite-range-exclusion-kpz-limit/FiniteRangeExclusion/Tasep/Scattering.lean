/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Splitting
public import FiniteRangeExclusion.Tasep.Semigroup
public import FiniteRangeExclusion.Tasep.AiryKernel

/-!
# The Airy kernel along the walk

`v ↦ S t x (U - v)` is small on the left and of exponential growth, and `S t (x - j s)` is a
martingale along the Gaussian walk with steps of variance `2 s`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped Real NNReal

namespace FiniteRangeExclusion.Tasep

open Airy

theorem leftSmall_S {t : ℝ} (ht : 0 < t) (x U : ℝ) : LeftSmall fun v => S t x (U - v) := by
  have hm : Measurable fun v => S t x (U - v) :=
    ((continuous_S ht).comp (continuous_const.prodMk
      (continuous_const.sub continuous_id))).measurable
  have key : ∀ η : ℝ, 0 < t * η + x → ∃ C : ℝ, 0 ≤ C ∧
      ∀ v, |S t x (U - v)| ≤ C * Real.exp (η * v) := by
    intro η hη
    refine ⟨Real.exp (t * η ^ 3 / 3 + x * η ^ 2 - U * η) * Real.sqrt (π / (t * η + x)) / (2 * π),
      by positivity, fun v => ?_⟩
    refine (abs_S_le ht.le (Or.inl ht) hη).trans_eq ?_
    have e : Real.exp (t * η ^ 3 / 3 + x * η ^ 2 - (U - v) * η)
        = Real.exp (t * η ^ 3 / 3 + x * η ^ 2 - U * η) * Real.exp (η * v) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e]
    ring
  have hpos : ∀ K : ℝ, (1 - x) / t ≤ K → 0 < t * K + x := by
    intro K hK
    rw [div_le_iff₀ ht] at hK
    linarith
  refine ⟨⟨hm, ?_⟩, fun K _ => ?_⟩
  · obtain ⟨C, hC, h⟩ := key ((1 - x) / t) (hpos _ le_rfl)
    refine ⟨C, |(1 - x) / t|, hC, abs_nonneg _, fun v => (h v).trans ?_⟩
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    rw [← abs_mul]
    exact le_abs_self _
  · obtain ⟨C, _, h⟩ := key (max K ((1 - x) / t)) (hpos _ (le_max_right _ _))
    refine ⟨C, fun v hv => (h v).trans ?_⟩
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by assumption)
    exact mul_le_mul_of_nonpos_right (le_max_left _ _) hv

/-- `S t (x - j s)` is a martingale along the walk. -/
theorem shift_S {t : ℝ} (ht : 0 < t) (x U v : ℝ) (s : ℝ≥0) :
    shift s (√2) (fun w => S t (x - s) (U - w)) v = S t x (U - v) := by
  unfold shift
  rw [← integral_S_gaussian ht x (U - v) s, ← integral_gaussianReal_neg s]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  congr 1
  ring

end FiniteRangeExclusion.Tasep
