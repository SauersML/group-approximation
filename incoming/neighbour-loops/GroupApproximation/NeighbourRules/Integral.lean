import GroupApproximation.NeighbourRules.Loops
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The lemma on loops for the integral of a nondecreasing function

Let `φ` be a nondecreasing function on the real line.  If the place `j` rises by 1 and the place `i`
stays, their distance grows from `d` to `d + 1`, and the integral of `φ` of the distance over the
rise of `j` is the integral of `φ` from `d` to `d + 1`.  If both rise together, it is `φ d`.  These
two weights are interlaced (`interlaced_integral`), so the lemma on loops holds for them
(`sum_integral_ringAt_le`).
-/

set_option autoImplicit false

open Finset (Ioc)

namespace GroupApproximation.NeighbourRules

theorem interlaced_integral {φ : ℝ → ℝ} (hφ : Monotone φ) :
    Interlaced (fun d : ℤ ↦ ∫ x in (d : ℝ)..(d + 1), φ x) (fun d : ℤ ↦ φ d) where
  both_le d := by
    have h : ∫ _ in (d : ℝ)..(d + 1), φ d ≤ ∫ x in (d : ℝ)..(d + 1), φ x :=
      intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
        hφ.intervalIntegrable fun x hx ↦ hφ hx.1
    rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] at h
    exact h
  le_both d := by
    have e : ((d + 1 : ℤ) : ℝ) = d + 1 := by rw [Int.cast_add, Int.cast_one]
    have h : ∫ x in (d : ℝ)..(d + 1), φ x ≤ ∫ _ in (d : ℝ)..(d + 1), φ ((d + 1 : ℤ) : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) hφ.intervalIntegrable
        (continuous_const.intervalIntegrable _ _) fun x hx ↦ hφ (hx.2.trans_eq e.symm)
    rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] at h
    exact h

/-- **The lemma on loops for a nondecreasing function `φ`.** -/
theorem sum_integral_ringAt_le {G : Rule} {R l : ℤ} (hG : G.Within R) (hR : R ≤ l)
    (L : List (Rule × ℤ)) {φ : ℝ → ℝ} (hφ : Monotone φ) {i j : ℤ} (hij : i < j) {h : ℤ → ℤ}
    (hh : Monotone h) {m n : ℤ} (hi : Sees L m n i) (hj : Sees L m n j) :
    ∑ k ∈ Ioc m n, along l L (fun d ↦ ∫ x in (d : ℝ)..(d + 1), φ x) (fun d ↦ φ d) i j m n
        (G.ringAt k h) ≤
      ∑ k ∈ Ioc m n, along l ((G, k) :: L) (fun d ↦ ∫ x in (d : ℝ)..(d + 1), φ x) (fun d ↦ φ d)
        i j m n h :=
  sum_along_ringAt_le hG hR L (interlaced_integral hφ) hij hh hi hj

end GroupApproximation.NeighbourRules
