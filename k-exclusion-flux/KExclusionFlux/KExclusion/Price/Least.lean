/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The least of finitely many random variables

Let `X i`, for `i` in a finite set `S`, be random variables for which the mean of the power `k + 1`
of the distance from the mean is at most `M`, and let `Y` be a random variable that is never smaller
than all of them.  Then for every `lam > 0` one of the means of the `X i` is at most the mean of
`Y`, plus `lam + #S * M / lam ^ k` (`exists_mean_le`).

*Proof.*  A number `x` is at most `lam + |x| ^ (k + 1) / lam ^ k` in absolute value.  So every `X i`
is at least the smallest of the means, minus `lam`, minus the sum of all these powers divided by
`lam ^ k`.  Then so is `Y`.  Now take the mean.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace KExclusionFlux.KExclusion.Price

theorem abs_le_add_pow_div {lam : ℝ} (hl : 0 < lam) (x : ℝ) (k : ℕ) :
    |x| ≤ lam + |x| ^ (k + 1) / lam ^ k := by
  have h3 : 0 < lam ^ k := pow_pos hl k
  rcases le_total |x| lam with h | h
  · have h1 : 0 ≤ |x| ^ (k + 1) / lam ^ k := div_nonneg (pow_nonneg (abs_nonneg x) _) h3.le
    linarith
  · have h1 : |x| ≤ |x| ^ (k + 1) / lam ^ k := by
      rw [le_div_iff₀ h3, pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le h k) (abs_nonneg x)
    linarith

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Finset ι}
  {X : ι → Ω → ℝ} {Y : Ω → ℝ} {M lam : ℝ} {k : ℕ}

/-- **One of the means is hardly larger than the mean of the least one.** -/
theorem exists_mean_le (hS : S.Nonempty) (hl : 0 < lam) (hY : Integrable Y μ)
    (hi : ∀ i ∈ S, Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (k + 1)) μ)
    (hM : ∀ i ∈ S, ∫ ω, |X i ω - ∫ ω', X i ω' ∂μ| ^ (k + 1) ∂μ ≤ M)
    (h : ∀ ω, ∃ i ∈ S, X i ω ≤ Y ω) :
    ∃ i ∈ S, ∫ ω, X i ω ∂μ ≤ ∫ ω, Y ω ∂μ + lam + S.card * M / lam ^ k := by
  obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image (fun i ↦ ∫ ω, X i ω ∂μ) hS
  refine ⟨i₀, hi₀, ?_⟩
  have h3 : 0 < lam ^ k := pow_pos hl k
  obtain ⟨Z, hZ⟩ : ∃ Z : Ω → ℝ, ∀ ω, Z ω = ∑ i ∈ S, |X i ω - ∫ ω', X i ω' ∂μ| ^ (k + 1) :=
    ⟨_, fun _ ↦ rfl⟩
  have hZe : Z = fun ω ↦ ∑ i ∈ S, |X i ω - ∫ ω', X i ω' ∂μ| ^ (k + 1) := funext hZ
  have hZi : Integrable Z μ := by
    rw [hZe]
    exact integrable_finsetSum S hi
  have h1 : ∀ ω, ∫ ω', X i₀ ω' ∂μ - lam ≤ Y ω + Z ω / lam ^ k := by
    intro ω
    obtain ⟨i, hiS, h4⟩ := h ω
    have h5 : ∫ ω', X i₀ ω' ∂μ ≤ ∫ ω', X i ω' ∂μ := hmin i hiS
    have h6 := (neg_le_abs _).trans (abs_le_add_pow_div hl (X i ω - ∫ ω', X i ω' ∂μ) k)
    have h7 : |X i ω - ∫ ω', X i ω' ∂μ| ^ (k + 1) / lam ^ k ≤ Z ω / lam ^ k := by
      refine div_le_div_of_nonneg_right ?_ h3.le
      rw [hZ]
      exact Finset.single_le_sum (f := fun i ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (k + 1))
        (fun _ _ ↦ pow_nonneg (abs_nonneg _) _) hiS
    linarith
  have hYZ : Integrable (fun ω ↦ Y ω + Z ω / lam ^ k) μ := hY.add (hZi.div_const (lam ^ k))
  have h2 : ∫ ω', X i₀ ω' ∂μ - lam ≤ ∫ ω, (Y ω + Z ω / lam ^ k) ∂μ := by
    have h4 := integral_mono (integrable_const (∫ ω', X i₀ ω' ∂μ - lam)) hYZ h1
    rwa [integral_const, probReal_univ, one_smul] at h4
  have h4 : ∫ ω, Z ω ∂μ ≤ S.card * M := by
    have h5 : ∫ ω, Z ω ∂μ = ∑ i ∈ S, ∫ ω, |X i ω - ∫ ω', X i ω' ∂μ| ^ (k + 1) ∂μ :=
      (congrArg (fun g : Ω → ℝ ↦ ∫ ω, g ω ∂μ) hZe).trans (integral_finsetSum S hi)
    have h6 := Finset.sum_le_card_nsmul S _ M hM
    rw [nsmul_eq_mul] at h6
    exact h5.trans_le h6
  rw [integral_add hY (hZi.div_const (lam ^ k)), integral_div] at h2
  have h5 := div_le_div_of_nonneg_right h4 h3.le
  linarith

end KExclusionFlux.KExclusion.Price
