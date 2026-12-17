/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Kun.KunBoundary

/-!
# Finite threshold rounding for Kun's argument

After G. Kun, *On sofic approximations of Property (T) groups* (arXiv:1606.04471).
-/

@[expose] public section

namespace GroupApproximation
namespace KunRounding

open KazhdanFiniteModel
open KazhdanGNS
open scoped symmDiff

variable {Y : FiniteModel}

/-- Strict superlevel set of a finite real-valued function. -/
noncomputable def superlevelSet (f : Y → ℝ) (t : ℝ) : Finset Y :=
  Finset.univ.filter fun y ↦ t < f y

/-- Thresholding between `1/3` and `2/3` changes a characteristic function
on at most nine times its squared `ℓ²` error. -/
theorem card_superlevelSet_symmDiff_le
    (f : EuclideanSpace ℝ Y) (U : Finset Y) (t : ℝ)
    (ht0 : (1 : ℝ) / 3 < t) (ht1 : t < (2 : ℝ) / 3) :
    (((superlevelSet f t) ∆ U).card : ℝ) ≤
      9 * ‖f - indicator U‖ ^ 2 := by
  classical
  let D := (superlevelSet f t) ∆ U
  have hpoint (y : Y) (hy : y ∈ D) :
      (1 : ℝ) ≤ 9 * (f y - indicator U y) ^ 2 := by
    have hy' := hy
    simp only [D, Finset.mem_symmDiff] at hy'
    rcases hy' with ⟨hyLevel, hyU⟩ | ⟨hyU, hyLevel⟩
    · have hfy : t < f y := by
        simpa [superlevelSet] using hyLevel
      simp only [indicator_apply, if_neg hyU]
      nlinarith [sq_nonneg (f y - 1 / 3)]
    · have hfy : f y ≤ t := by
        have : ¬ t < f y := by
          simpa [superlevelSet] using hyLevel
        exact not_lt.mp this
      simp only [indicator_apply, if_pos hyU]
      nlinarith [sq_nonneg (f y - 2 / 3)]
  calc
    (D.card : ℝ) = ∑ y ∈ D, (1 : ℝ) := by simp
    _ ≤ ∑ y ∈ D, 9 * (f y - indicator U y) ^ 2 :=
      Finset.sum_le_sum fun y hy ↦ hpoint y hy
    _ ≤ ∑ y : Y, 9 * (f y - indicator U y) ^ 2 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
        (fun _ _ _ ↦ mul_nonneg (by norm_num) (sq_nonneg _))
    _ = 9 * ‖f - indicator U‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      rfl

/-- Telescoping bound for an arbitrary iterated self-map in a seminormed
additive group. -/
theorem norm_iterate_sub_le_sum {E : Type*} [SeminormedAddCommGroup E]
    (F : E → E) (x : E) (k : ℕ) :
    ‖(F^[k]) x - x‖ ≤
      ∑ i ∈ Finset.range k, ‖(F^[i + 1]) x - (F^[i]) x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hdecomp :
          (F^[k + 1]) x - x =
            ((F^[k + 1]) x - (F^[k]) x) + ((F^[k]) x - x) := by
        abel
      rw [hdecomp]
      calc
        ‖(F^[k + 1]) x - (F^[k]) x + ((F^[k]) x - x)‖ ≤
            ‖(F^[k + 1]) x - (F^[k]) x‖ + ‖(F^[k]) x - x‖ :=
          norm_add_le _ _
        _ ≤ ‖(F^[k + 1]) x - (F^[k]) x‖ +
            ∑ i ∈ Finset.range k,
              ‖(F^[i + 1]) x - (F^[i]) x‖ :=
          add_le_add_right ih _
        _ = ∑ i ∈ Finset.range (k + 1),
            ‖(F^[i + 1]) x - (F^[i]) x‖ := by
          rw [Finset.sum_range_succ]
          abel

/-- Telescoping bound for the concrete finite-model indicator trajectory. -/
theorem norm_finiteModelIndicatorIterate_sub_le_sum
    {G : Type*} [Group G] (A : SoficApproximation G) (n : ℕ)
    (U : Finset (A.model n)) (S : Finset G) (k : ℕ) :
    ‖finiteModelIndicatorIterate A n U S k - indicator U‖ ≤
      ∑ i ∈ Finset.range k,
        ‖finiteModelIndicatorIterate A n U S (i + 1) -
          finiteModelIndicatorIterate A n U S i‖ := by
  exact norm_iterate_sub_le_sum
    (finiteModelAverage (A.model n) (A.map n) S) (indicator U) k

/-- The thresholded `k`-step indicator trajectory remains close to its input
whenever the trajectory itself has small telescoping displacement. -/
theorem card_thresholdedIndicatorIterate_symmDiff_le
    {G : Type*} [Group G] (A : SoficApproximation G) (n : ℕ)
    (U : Finset (A.model n)) (S : Finset G) (k : ℕ) (t : ℝ)
    (ht0 : (1 : ℝ) / 3 < t) (ht1 : t < (2 : ℝ) / 3) :
    (((superlevelSet (finiteModelIndicatorIterate A n U S k) t) ∆ U).card : ℝ) ≤
      9 * ‖finiteModelIndicatorIterate A n U S k - indicator U‖ ^ 2 :=
  card_superlevelSet_symmDiff_le
    (finiteModelIndicatorIterate A n U S k) U t ht0 ht1

end KunRounding
end GroupApproximation
