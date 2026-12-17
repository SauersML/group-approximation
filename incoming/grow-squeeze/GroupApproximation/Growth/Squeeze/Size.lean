import GroupApproximation.Growth.Squeeze.Statement
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval

/-!
# The two indicators measure the size of the fluctuation

For the indicators of `h 0 ≥ 0` at the start and `h 0 ≥ v * T` at the end, the sum over all even
starts is minus the number of even `u ≥ 0` with `u < -z`, where `z` is the centred change of the
height (`tsum_indicators`).  If `z` has mean zero, then the mean of this number is a quarter of the
mean of `|z|`, up to `1` (`measures_of_mean_zero`).
-/

set_option autoImplicit false

open MeasureTheory Set

namespace GroupApproximation.Growth.Squeeze

/-- The sum over all even starts `2 * u` for the two indicators. -/
theorem tsum_indicators (z : ℝ) :
    ∑' u : ℤ, ((if 0 ≤ u ∧ 0 ≤ 2 * (u : ℝ) + z then (1 : ℝ) else 0) - if 0 ≤ u then 1 else 0) =
      -(⌈-z / 2⌉₊ : ℝ) := by
  have h1 : ∀ u : ℤ, u ∉ Finset.Ico (0 : ℤ) ⌈-z / 2⌉ →
      (if 0 ≤ u ∧ 0 ≤ 2 * (u : ℝ) + z then (1 : ℝ) else 0) - (if 0 ≤ u then 1 else 0) = 0 := by
    intro u hu
    by_cases h0 : 0 ≤ u
    · have h2 : ⌈-z / 2⌉ ≤ u := by
        by_contra h2
        exact hu (Finset.mem_Ico.2 ⟨h0, not_le.1 h2⟩)
      have h3 := Int.ceil_le.1 h2
      have h4 : 0 ≤ 2 * (u : ℝ) + z := by linarith
      rw [if_pos ⟨h0, h4⟩, if_pos h0, sub_self]
    · have h5 : ¬(0 ≤ u ∧ 0 ≤ 2 * (u : ℝ) + z) := fun h ↦ h0 h.1
      rw [if_neg h5, if_neg h0, sub_self]
  have h2 : ∀ u ∈ Finset.Ico (0 : ℤ) ⌈-z / 2⌉,
      (if 0 ≤ u ∧ 0 ≤ 2 * (u : ℝ) + z then (1 : ℝ) else 0) - (if 0 ≤ u then 1 else 0) = -1 := by
    intro u hu
    obtain ⟨h0, h3⟩ := Finset.mem_Ico.1 hu
    have h4 := Int.lt_ceil.1 h3
    have h5 : ¬(0 ≤ u ∧ 0 ≤ 2 * (u : ℝ) + z) := fun h ↦ by linarith [h.2]
    rw [if_neg h5, if_pos h0, zero_sub]
  rw [tsum_eq_sum h1, Finset.sum_congr rfl h2, Finset.sum_const, Int.card_Ico, sub_zero,
    Int.ceil_toNat, nsmul_eq_mul, mul_neg, mul_one]

/-- **The mean number of even sites in between measures the mean size.** -/
theorem measures_of_mean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Integrable Z P) (h0 : ∫ ω, Z ω ∂P = 0) :
    0 ≤ ∫ ω, |Z ω| ∂P ∧
      -((∫ ω, |Z ω| ∂P) / 4) - 1 ≤ ∫ ω, -(⌈-Z ω / 2⌉₊ : ℝ) ∂P ∧
      ∫ ω, -(⌈-Z ω / 2⌉₊ : ℝ) ∂P ≤ -((∫ ω, |Z ω| ∂P) / 4) := by
  have hlow : ∀ z : ℝ, (|z| - z) / 4 ≤ (⌈-z / 2⌉₊ : ℝ) := by
    intro z
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h, sub_self, zero_div]
      exact Nat.cast_nonneg _
    · rw [abs_of_nonpos h]
      have h1 := Nat.le_ceil (-z / 2)
      linarith
  have hhigh : ∀ z : ℝ, (⌈-z / 2⌉₊ : ℝ) ≤ (|z| - z) / 4 + 1 := by
    intro z
    rcases le_total 0 z with h | h
    · rw [Nat.ceil_eq_zero.2 (by linarith : -z / 2 ≤ 0), abs_of_nonneg h, sub_self]
      norm_num
    · rw [abs_of_nonpos h]
      have h1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ -z / 2)).le
      linarith
  have h1 : Integrable (fun ω ↦ (|Z ω| - Z ω) / 4) P := (hZ.abs.sub hZ).div_const 4
  have h2 : ∫ ω, (|Z ω| - Z ω) / 4 ∂P = (∫ ω, |Z ω| ∂P) / 4 := by
    rw [integral_div, integral_sub hZ.abs hZ, h0, sub_zero]
  have hmeas : Measurable fun z : ℝ ↦ (⌈-z / 2⌉₊ : ℝ) :=
    (measurable_of_countable fun n : ℕ ↦ (n : ℝ)).comp
      (Nat.measurable_ceil.comp (measurable_neg.div_const 2))
  have h3 : Integrable (fun ω ↦ (⌈-Z ω / 2⌉₊ : ℝ)) P := by
    refine (h1.add (integrable_const (1 : ℝ))).mono'
      (hmeas.comp_aemeasurable hZ.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hhigh (Z ω)
  have h4 : (∫ ω, |Z ω| ∂P) / 4 ≤ ∫ ω, (⌈-Z ω / 2⌉₊ : ℝ) ∂P := by
    rw [← h2]
    exact integral_mono h1 h3 fun ω ↦ hlow (Z ω)
  have h5 : ∫ ω, (⌈-Z ω / 2⌉₊ : ℝ) ∂P ≤ (∫ ω, |Z ω| ∂P) / 4 + 1 := by
    have h6 : ∫ ω, ((|Z ω| - Z ω) / 4 + 1) ∂P = (∫ ω, |Z ω| ∂P) / 4 + 1 := by
      have h7 : ∫ ω, ((|Z ω| - Z ω) / 4 + 1) ∂P =
          ∫ ω, (|Z ω| - Z ω) / 4 ∂P + ∫ _ : Ω, (1 : ℝ) ∂P := integral_add h1 (integrable_const _)
      rw [h7, h2, integral_const, probReal_univ, one_smul]
    rw [← h6]
    exact integral_mono h3 (h1.add (integrable_const (1 : ℝ))) fun ω ↦ hhigh (Z ω)
  rw [integral_neg]
  exact ⟨integral_nonneg fun ω ↦ abs_nonneg _, by linarith, by linarith⟩

end GroupApproximation.Growth.Squeeze
