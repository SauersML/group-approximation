/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.GrowthBound.Cut

/-!
# The mean rise is concave in the slope on the left

For fixed rings the rise from a start is, as a function of two steps on the left of the origin, a
function with a mixed second difference of one sign (`MinPlus.four`).  So the mean rise is a concave
function of the probability of a step up on the left (`concaveOn_rise`).
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Variance

open Rings

/-- For fixed rings, and two steps `i < j` on the left of the origin that go down in `A`. -/
theorem rise_four {Φ : (ℕ → ℤ) → ℕ → ℤ} (hΦ : MinPlus Φ) {M i j : ℕ} (hij : i < j) (hj : j < M)
    {A : Finset ℕ} (hiA : i ∉ A) (hjA : j ∉ A) :
    (Φ (path (insert i (insert j A))) M - path (insert i (insert j A)) M) +
        (Φ (path A) M - path A M) ≤
      (Φ (path (insert i A)) M - path (insert i A) M) +
        (Φ (path (insert j A)) M - path (insert j A) M) := by
  have hi' : i ∉ insert j A := by
    rw [mem_insert, not_or]
    exact ⟨by omega, hiA⟩
  have e1 : path (insert i A) = fun x ↦ (path A x - if x ≤ i then 2 else 0) + 2 := by
    funext x
    rw [path_insert hiA]
    split_ifs <;> omega
  have e2 : path (insert j A) = fun x ↦ (path A x - if x ≤ j then 2 else 0) + 2 := by
    funext x
    rw [path_insert hjA]
    split_ifs <;> omega
  have e3 : path (insert i (insert j A)) =
      fun x ↦ (path A x - (if x ≤ i then 2 else 0) - if x ≤ j then 2 else 0) + 4 := by
    funext x
    rw [path_insert hi', path_insert hjA]
    split_ifs <;> omega
  have v1 : path (insert i A) M = path A M + 2 := by
    rw [path_insert hiA, if_pos (by omega)]
  have v2 : path (insert j A) M = path A M + 2 := by
    rw [path_insert hjA, if_pos hj]
  have v3 : path (insert i (insert j A)) M = path A M + 4 := by
    rw [path_insert hi', path_insert hjA, if_pos hj, if_pos (hij.trans hj)]
    ring
  have h := hΦ.four (path A) hij M
  have a1 := hΦ.add (fun x ↦ path A x - if x ≤ i then 2 else 0) 2 M
  have a2 := hΦ.add (fun x ↦ path A x - if x ≤ j then 2 else 0) 2 M
  have a3 := hΦ.add (fun x ↦ path A x - (if x ≤ i then 2 else 0) - if x ≤ j then 2 else 0) 4 M
  rw [v1, v2, v3, e1, e2, e3, a1, a2, a3]
  linarith

/-- The mean rise from the start `A`. -/
noncomputable def meanRise (M : ℕ) (T : ℝ) (A : Finset ℕ) : ℝ :=
  (frozen (2 * M)).semi T (fun h ↦ ((h M - path A M : ℤ) : ℝ)) (path A)

theorem bends_meanRise (M : ℕ) {T : ℝ} (hT : 0 ≤ T) : Bends M (meanRise M T) := by
  intro i j hij hj A
  by_cases hiA : i ∈ A
  · rw [insert_eq_of_mem hiA, insert_eq_of_mem (mem_insert_of_mem hiA)]
    exact (add_comm _ _).le
  by_cases hjA : j ∈ A
  · rw [insert_eq_of_mem hjA]
  have hR := steady_frozen M
  have hsum : ∀ B, HasSum (fun k ↦ (frozen (2 * M)).weight T k *
      (((frozen (2 * M)).run (path B) k M - path B M : ℤ) : ℝ)) (meanRise M T B) := fun B ↦
    ((hR.tame_shift mild_id (path B M)).summable T (path B)).hasSum
  refine hasSum_le (fun k ↦ ?_) ((hsum (insert i (insert j A))).add (hsum A))
    ((hsum (insert i A)).add (hsum (insert j A)))
  have h1 := rise_four (minPlus_run_frozen (2 * M) k) hij hj hiA hjA
  have h2 : (((frozen (2 * M)).run (path (insert i (insert j A))) k M -
        path (insert i (insert j A)) M : ℤ) : ℝ) +
        (((frozen (2 * M)).run (path A) k M - path A M : ℤ) : ℝ) ≤
      (((frozen (2 * M)).run (path (insert i A)) k M - path (insert i A) M : ℤ) : ℝ) +
        (((frozen (2 * M)).run (path (insert j A)) k M - path (insert j A) M : ℤ) : ℝ) := by
    exact_mod_cast h1
  have h3 := mul_le_mul_of_nonneg_left h2 (weight_nonneg hR.nonneg hT k)
  rw [mul_add, mul_add] at h3
  exact h3

/-- **The mean rise is a concave function of the probability of a step up on the left.** -/
theorem concaveOn_rise (M : ℕ) {r T : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (hT : 0 ≤ T) :
    ConcaveOn ℝ (Set.Icc 0 1) fun q ↦ riseMean M q r (frozen (2 * M)) T fun u ↦ (u : ℝ) :=
  concaveOn_coin (bends_meanRise M hT) hr (2 * M)

end FiniteRangeExclusion.Growth.Variance
