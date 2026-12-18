import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Integration

/-!
# Two independent variables that nearly agree are nearly constant

Let `X ≤ A + Q` and `X ≤ B + Q`, where `A` and `B` are independent and `Q ≥ 0`.  Let the means of
`A` and `B` be at most `δ`, and let the mean of `X` not be negative.  Then

* `A` and `B` nearly agree: `E |A - B| ≤ 2 * δ + 2 * E Q` (`integral_abs_sub_le`);
* so `A` is nearly the number `E B`: `E |A - E B| ≤ E |A - B|` (`integral_abs_sub_mean_le`);
* so `X` is small: `E |X| ≤ 6 * δ + 6 * E Q` (`integral_abs_le_of_agree`), and if a moment of `X` of
  an order above two is bounded, its mean square is small, too (`exists_sq_le_of_agree`).

*Why.*  The smaller one of `A` and `B` is at least `X - Q`, so its mean is not much below zero.
But the means of `A` and `B` are not much above zero.  So there is no room between `A` and `B`.
For the second part let `σ` be the sign of `A - E B`.  It is independent of `B`, so
`E |A - E B| = E (A - E B) σ = E (A - B) σ`.

In the use, `X` is the excess of the price between two points, and `A` and `B` are the prices of two
ways around a parallelogram that listen to different clocks.  Two crossings with separate clocks are
compared in S. Armstrong and A. Bou-Rabee, *Geodesics and the limit shape in planar first-passage
percolation* (28 November 2026), Part V, Section 9.1, in another way.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace GroupApproximation.KExclusion.Price

section Agree

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A B Q X : Ω → ℝ} {δ : ℝ}

/-- **The mean of an independent variable is as good a guess as the variable itself.** -/
theorem integral_abs_sub_mean_le (hAB : IndepFun A B μ) (mA : Measurable A) (hA : Integrable A μ)
    (hB : Integrable B μ) :
    ∫ ω, |A ω - ∫ ω', B ω' ∂μ| ∂μ ≤ ∫ ω, |A ω - B ω| ∂μ := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∫ ω, B ω ∂μ := ⟨_, rfl⟩
  -- the sign of `A - m`
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℝ, ∀ x, σ x = if m ≤ x then 1 else -1 := ⟨_, fun _ ↦ rfl⟩
  have mσ : Measurable σ := by
    rw [funext hσ]
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  have σ₁ : ∀ x, |σ x| ≤ 1 := by
    intro x
    rw [hσ]
    split_ifs
    · exact (abs_one : |(1 : ℝ)| = 1).le
    · exact ((abs_neg (1 : ℝ)).trans abs_one).le
  have σ₂ : ∀ x, |x - m| = (x - m) * σ x := by
    intro x
    rw [hσ]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg (sub_nonneg.2 h)]
    · rw [mul_neg_one, abs_of_neg (sub_neg.2 (not_le.1 h))]
  have mσA : Measurable fun ω ↦ σ (A ω) := mσ.comp mA
  have small : ∀ {f : Ω → ℝ}, Integrable f μ → Integrable (fun ω ↦ f ω * σ (A ω)) μ := by
    intro f hf
    refine hf.abs.mono' (hf.aestronglyMeasurable.mul mσA.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (σ₁ _)
  have i₁ : Integrable (fun ω ↦ A ω * σ (A ω)) μ := small hA
  have i₂ : Integrable (fun ω ↦ B ω * σ (A ω)) μ := small hB
  have i₃ : Integrable (fun ω ↦ m * σ (A ω)) μ := small (integrable_const m)
  have ind : IndepFun B (fun ω ↦ σ (A ω)) μ := hAB.symm.comp measurable_id mσ
  have h₁ : ∫ ω, B ω * σ (A ω) ∂μ = m * ∫ ω, σ (A ω) ∂μ := by
    rw [ind.integral_fun_mul_eq_mul_integral hB.aestronglyMeasurable mσA.aestronglyMeasurable, hm]
  have h₂ : ∫ ω, |A ω - m| ∂μ = ∫ ω, (A ω * σ (A ω) - B ω * σ (A ω)) ∂μ := by
    have e : (fun ω ↦ |A ω - m|) = fun ω ↦ A ω * σ (A ω) - m * σ (A ω) :=
      funext fun ω ↦ by rw [σ₂, sub_mul]
    rw [e, integral_sub i₁ i₃, integral_sub i₁ i₂, h₁, integral_const_mul]
  rw [← hm, h₂]
  refine integral_mono (i₁.sub i₂) (hA.sub hB).abs fun ω ↦ ?_
  change A ω * σ (A ω) - B ω * σ (A ω) ≤ |A ω - B ω|
  rw [← sub_mul]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_of_le_one_right (abs_nonneg _) (σ₁ _)))

/-- **Two variables above the same variable with means below its mean nearly agree.** -/
theorem integral_abs_sub_le (hA : Integrable A μ) (hB : Integrable B μ) (hQ : Integrable Q μ)
    (hX : Integrable X μ) (h₁ : ∀ᵐ ω ∂μ, X ω ≤ A ω + Q ω) (h₂ : ∀ᵐ ω ∂μ, X ω ≤ B ω + Q ω)
    (hAδ : ∫ ω, A ω ∂μ ≤ δ) (hBδ : ∫ ω, B ω ∂μ ≤ δ) (hX₀ : 0 ≤ ∫ ω, X ω ∂μ) :
    ∫ ω, |A ω - B ω| ∂μ ≤ 2 * δ + 2 * ∫ ω, Q ω ∂μ := by
  have i₁ : Integrable (fun ω ↦ A ω + B ω) μ := hA.add hB
  have i₂ : Integrable (fun ω ↦ Q ω - X ω) μ := hQ.sub hX
  have i₃ : Integrable (fun ω ↦ 2 * (Q ω - X ω)) μ := i₂.const_mul 2
  have h₃ : ∫ ω, |A ω - B ω| ∂μ ≤ ∫ ω, (A ω + B ω + 2 * (Q ω - X ω)) ∂μ := by
    refine integral_mono_ae (hA.sub hB).abs (i₁.add i₃) ?_
    filter_upwards [h₁, h₂] with ω e₁ e₂
    change |A ω - B ω| ≤ A ω + B ω + 2 * (Q ω - X ω)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [integral_add i₁ i₃, integral_add hA hB, integral_const_mul, integral_sub hQ hX] at h₃
  linarith

/-- **A variable below two independent ones is small in the mean**, if their means are small and its
own mean is not negative. -/
theorem integral_abs_le_of_agree (hAB : IndepFun A B μ) (mA : Measurable A) (hA : Integrable A μ)
    (hB : Integrable B μ) (hQ : Integrable Q μ) (hX : Integrable X μ)
    (h₁ : ∀ᵐ ω ∂μ, X ω ≤ A ω + Q ω) (h₂ : ∀ᵐ ω ∂μ, X ω ≤ B ω + Q ω) (hQ₀ : ∀ᵐ ω ∂μ, 0 ≤ Q ω)
    (hδ : 0 ≤ δ) (hAδ : ∫ ω, A ω ∂μ ≤ δ) (hBδ : ∫ ω, B ω ∂μ ≤ δ) (hX₀ : 0 ≤ ∫ ω, X ω ∂μ) :
    ∫ ω, |X ω| ∂μ ≤ 6 * δ + 6 * ∫ ω, Q ω ∂μ := by
  have h₃ := (integral_abs_sub_mean_le hAB mA hA hB).trans
    (integral_abs_sub_le hA hB hQ hX h₁ h₂ hAδ hBδ hX₀)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∫ ω, B ω ∂μ := ⟨_, rfl⟩
  rw [← hm] at h₃ hBδ
  have i₁ : Integrable (fun ω ↦ |A ω - m|) μ := (hA.sub (integrable_const m)).abs
  have i₂ : Integrable (fun ω ↦ |A ω - m| + δ) μ := i₁.add (integrable_const δ)
  have i₃ : Integrable (fun ω ↦ |A ω - m| + δ + Q ω) μ := i₂.add hQ
  have i₄ : Integrable (fun ω ↦ 2 * (|A ω - m| + δ + Q ω)) μ := i₃.const_mul 2
  have h₄ : ∫ ω, |X ω| ∂μ ≤ ∫ ω, (2 * (|A ω - m| + δ + Q ω) - X ω) ∂μ := by
    refine integral_mono_ae hX.abs (i₄.sub hX) ?_
    filter_upwards [h₁, hQ₀] with ω e₁ e₂
    change |X ω| ≤ 2 * (|A ω - m| + δ + Q ω) - X ω
    have e₃ := le_abs_self (A ω - m)
    have e₄ := abs_nonneg (A ω - m)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h₅ : ∫ _ω, δ ∂μ = δ := by
    rw [integral_const, probReal_univ, one_smul]
  rw [integral_sub i₄ hX, integral_const_mul, integral_add i₂ hQ,
    integral_add i₁ (integrable_const δ), h₅] at h₄
  linarith

/-- The mean square is small if the mean of the absolute value is small and a higher moment is
bounded. -/
theorem integral_sq_le_of_moment {q T M : ℝ} (hq : 2 < q) (hT : 0 < T) (hX : Integrable X μ)
    (hXq : Integrable (fun ω ↦ |X ω| ^ q) μ) (hM : ∫ ω, |X ω| ^ q ∂μ ≤ M) :
    ∫ ω, X ω ^ 2 ∂μ ≤ T * ∫ ω, |X ω| ∂μ + T ^ (2 - q) * M := by
  have i₁ : Integrable (fun ω ↦ T * |X ω|) μ := hX.abs.const_mul T
  have i₂ : Integrable (fun ω ↦ T ^ (2 - q) * |X ω| ^ q) μ := hXq.const_mul _
  have hT' : 0 ≤ T ^ (2 - q) := Real.rpow_nonneg hT.le _
  have h₁ : ∫ ω, X ω ^ 2 ∂μ ≤ ∫ ω, (T * |X ω| + T ^ (2 - q) * |X ω| ^ q) ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _) (i₁.add i₂)
      (ae_of_all _ fun ω ↦ ?_)
    change X ω ^ 2 ≤ T * |X ω| + T ^ (2 - q) * |X ω| ^ q
    have h₂ : 0 ≤ |X ω| ^ q := Real.rpow_nonneg (abs_nonneg _) _
    rw [← sq_abs]
    rcases le_total |X ω| T with h | h
    · have h₃ := mul_le_mul_of_nonneg_right h (abs_nonneg (X ω))
      have h₄ := mul_nonneg hT' h₂
      rw [sq]
      linarith
    · have hx : 0 < |X ω| := hT.trans_le h
      have h₃ : |X ω| ^ (2 - q) ≤ T ^ (2 - q) :=
        Real.rpow_le_rpow_of_exponent_nonpos hT h (by linarith)
      have h₄ : |X ω| ^ 2 = |X ω| ^ (2 - q) * |X ω| ^ q := by
        rw [← Real.rpow_add hx, sub_add_cancel]
        exact (Real.rpow_two _).symm
      have h₅ := mul_le_mul_of_nonneg_right h₃ h₂
      have h₆ := mul_nonneg hT.le hx.le
      rw [h₄]
      linarith
  rw [integral_add i₁ i₂, integral_const_mul, integral_const_mul] at h₁
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM hT'))

/-- **A variable below two independent ones is small in the mean square**, if their means and the
error are small, its own mean is not negative, and a moment of it of an order above two is
bounded. -/
theorem exists_sq_le_of_agree (μ : Measure Ω) [IsProbabilityMeasure μ] {q M η : ℝ} (hq : 2 < q)
    (hM : 0 ≤ M) (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ A B Q X : Ω → ℝ, IndepFun A B μ → Measurable A →
      Integrable A μ → Integrable B μ → Integrable Q μ → Integrable X μ →
      Integrable (fun ω ↦ |X ω| ^ q) μ → ∫ ω, |X ω| ^ q ∂μ ≤ M →
      (∀ᵐ ω ∂μ, X ω ≤ A ω + Q ω) → (∀ᵐ ω ∂μ, X ω ≤ B ω + Q ω) → (∀ᵐ ω ∂μ, 0 ≤ Q ω) →
      ∫ ω, A ω ∂μ ≤ δ → ∫ ω, B ω ∂μ ≤ δ → ∫ ω, Q ω ∂μ ≤ δ → 0 ≤ ∫ ω, X ω ∂μ →
      ∫ ω, X ω ^ 2 ∂μ ≤ η := by
  have hM' : 0 < 2 * (M + 1) / η := div_pos (by linarith) hη
  have hq' : q - 2 ≠ 0 := (sub_pos.2 hq).ne'
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (2 * (M + 1) / η) ^ (1 / (q - 2)) := ⟨_, rfl⟩
  have hT₀ : 0 < T := by
    rw [hT]
    exact Real.rpow_pos_of_pos hM' _
  have hT₁ : T ^ (2 - q) * M ≤ η / 2 := by
    have e : 1 / (q - 2) * (2 - q) = -1 := by
      rw [div_mul_eq_mul_div, one_mul, div_eq_iff hq']
      ring
    rw [hT, ← Real.rpow_mul hM'.le, e, Real.rpow_neg_one, inv_div, div_mul_eq_mul_div,
      div_le_div_iff₀ (by linarith) two_pos]
    have h := mul_nonneg hη.le hM
    linarith
  have hT₂ : 0 < 24 * T := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = η / (24 * T) := ⟨_, rfl⟩
  have hδ₀ : 0 < δ := by
    rw [hδ]
    exact div_pos hη hT₂
  have hδ₁ : δ * (24 * T) = η := by
    rw [hδ]
    exact div_mul_cancel₀ η hT₂.ne'
  refine ⟨δ, hδ₀, ?_⟩
  intro A B Q X hAB mA hA hB hQ hX hXq hXM h₁ h₂ hQ₀ hAδ hBδ hQδ hX₀
  have h₃ := integral_abs_le_of_agree hAB mA hA hB hQ hX h₁ h₂ hQ₀ hδ₀.le hAδ hBδ hX₀
  have h₄ := integral_sq_le_of_moment hq hT₀ hX hXq hXM
  have h₅ : ∫ ω, |X ω| ∂μ ≤ 12 * δ := by linarith
  have h₆ := mul_le_mul_of_nonneg_left h₅ hT₀.le
  linarith

end Agree

end GroupApproximation.KExclusion.Price
