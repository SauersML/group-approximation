import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The least of finitely many random variables

Let `X i`, for `i` in a finite set `S`, be random variables whose fourth central moments are at most
`M`, and let `Y` be a random variable that is never smaller than all of them.  Then for every
`lam > 0` one of the means of the `X i` is at most the mean of `Y`, plus `lam + #S * M / lam ^ 3`
(`exists_mean_le`).

*Proof.*  A number `x` is at most `lam + x ^ 4 / lam ^ 3` in absolute value.  So every `X i` is at
least the smallest of the means, minus `lam`, minus the sum of all fourth powers divided by
`lam ^ 3`.  Then so is `Y`.  Now take the mean.
-/

set_option autoImplicit false

open MeasureTheory

namespace GroupApproximation.KExclusion.Price

theorem abs_le_add_pow_div {lam : ℝ} (hl : 0 < lam) (x : ℝ) : |x| ≤ lam + x ^ 4 / lam ^ 3 := by
  have h3 : 0 < lam ^ 3 := pow_pos hl 3
  rcases le_total |x| lam with h | h
  · have h1 : 0 ≤ x ^ 4 / lam ^ 3 := div_nonneg (by positivity) h3.le
    linarith
  · have h1 : |x| ≤ x ^ 4 / lam ^ 3 := by
      rw [le_div_iff₀ h3]
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le h 3) (abs_nonneg x)
      have h4 : |x| * |x| ^ 3 = x ^ 4 := by
        have h5 : |x| * |x| ^ 3 = (|x| ^ 2) ^ 2 := by ring
        rw [h5, sq_abs]
        ring
      rwa [h4] at h2
    linarith

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Finset ι}
  {X : ι → Ω → ℝ} {Y : Ω → ℝ} {M lam : ℝ}

/-- **One of the means is hardly larger than the mean of the least one.** -/
theorem exists_mean_le (hS : S.Nonempty) (hl : 0 < lam) (hY : Integrable Y μ)
    (hi : ∀ i ∈ S, Integrable (fun ω ↦ (X i ω - ∫ ω', X i ω' ∂μ) ^ 4) μ)
    (hM : ∀ i ∈ S, ∫ ω, (X i ω - ∫ ω', X i ω' ∂μ) ^ 4 ∂μ ≤ M)
    (h : ∀ ω, ∃ i ∈ S, X i ω ≤ Y ω) :
    ∃ i ∈ S, ∫ ω, X i ω ∂μ ≤ ∫ ω, Y ω ∂μ + lam + S.card * M / lam ^ 3 := by
  obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image (fun i ↦ ∫ ω, X i ω ∂μ) hS
  refine ⟨i₀, hi₀, ?_⟩
  have h3 : 0 < lam ^ 3 := pow_pos hl 3
  obtain ⟨Z, hZ⟩ : ∃ Z : Ω → ℝ, ∀ ω, Z ω = ∑ i ∈ S, (X i ω - ∫ ω', X i ω' ∂μ) ^ 4 :=
    ⟨_, fun _ ↦ rfl⟩
  have hZe : Z = fun ω ↦ ∑ i ∈ S, (X i ω - ∫ ω', X i ω' ∂μ) ^ 4 := funext hZ
  have hZi : Integrable Z μ := by
    rw [hZe]
    exact integrable_finsetSum S hi
  have h1 : ∀ ω, ∫ ω', X i₀ ω' ∂μ - lam ≤ Y ω + Z ω / lam ^ 3 := by
    intro ω
    obtain ⟨i, hiS, h4⟩ := h ω
    have h5 : ∫ ω', X i₀ ω' ∂μ ≤ ∫ ω', X i ω' ∂μ := hmin i hiS
    have h6 := (neg_le_abs _).trans (abs_le_add_pow_div hl (X i ω - ∫ ω', X i ω' ∂μ))
    have h7 : (X i ω - ∫ ω', X i ω' ∂μ) ^ 4 / lam ^ 3 ≤ Z ω / lam ^ 3 := by
      refine div_le_div_of_nonneg_right ?_ h3.le
      rw [hZ]
      exact Finset.single_le_sum (f := fun i ↦ (X i ω - ∫ ω', X i ω' ∂μ) ^ 4)
        (fun _ _ ↦ Even.pow_nonneg (by decide) _) hiS
    linarith
  have hYZ : Integrable (fun ω ↦ Y ω + Z ω / lam ^ 3) μ := hY.add (hZi.div_const (lam ^ 3))
  have h2 : ∫ ω', X i₀ ω' ∂μ - lam ≤ ∫ ω, (Y ω + Z ω / lam ^ 3) ∂μ := by
    have h4 := integral_mono (integrable_const (∫ ω', X i₀ ω' ∂μ - lam)) hYZ h1
    rwa [integral_const, probReal_univ, one_smul] at h4
  have h4 : ∫ ω, Z ω ∂μ ≤ S.card * M := by
    have h5 : ∫ ω, Z ω ∂μ = ∑ i ∈ S, ∫ ω, (X i ω - ∫ ω', X i ω' ∂μ) ^ 4 ∂μ :=
      (congrArg (fun g : Ω → ℝ ↦ ∫ ω, g ω ∂μ) hZe).trans (integral_finsetSum S hi)
    have h6 := Finset.sum_le_card_nsmul S _ M hM
    rw [nsmul_eq_mul] at h6
    exact h5.trans_le h6
  rw [integral_add hY (hZi.div_const (lam ^ 3)), integral_div] at h2
  have h5 := div_le_div_of_nonneg_right h4 h3.le
  linarith

end GroupApproximation.KExclusion.Price
