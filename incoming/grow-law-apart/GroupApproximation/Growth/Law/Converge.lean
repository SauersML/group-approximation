import GroupApproximation.Growth.Frame.Relative
import GroupApproximation.Growth.Law.StartCurve

/-!
# Convergent curves are convergent starts

The curve of a front differs from the rescaled heights, which are read at the nearest site on the
left, by at most `1 / ρ`.  So if the curves of a sequence of fronts converge within a compact set
`Controlled A δ`, then the fronts converge in the sense of `StartsConverge`.
-/

set_option autoImplicit false

open Filter Set Topology
open scoped NNReal

namespace GroupApproximation.Growth.Law

/-- The scale `T = 2 * ρ ^ 3`. -/
lemma scale_height {ρ : ℝ} (hρ : 0 < ρ) : (2 * ρ ^ 3 / 2) ^ (-(1 / 3) : ℝ) = ρ⁻¹ := by
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.rpow_neg (by positivity),
    ← Real.rpow_natCast ρ 3, ← Real.rpow_mul hρ.le]
  norm_num

lemma scale_place {ρ : ℝ} (hρ : 0 < ρ) : (2 * ρ ^ 3 / 2) ^ (2 / 3 : ℝ) = ρ ^ 2 := by
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), ← Real.rpow_natCast ρ 3, ← Real.rpow_mul hρ.le,
    ← Real.rpow_natCast ρ 2]
  norm_num

/-- `rescaled` on the scale `ρ`, at the place `x / 2` and the time `s / 2`. -/
lemma rescaled_eq {ρ : ℝ} (hρ : 0 < ρ) (X : ℝ≥0 → Front) (x s : ℝ) :
    rescaled (2 * ρ ^ 3) X (x / 2, s / 2) =
      -((X (s * ρ ^ 3).toNNReal ⌊x * ρ ^ 2⌋ - s * ρ ^ 3 / 2) / ρ) := by
  have e1 : s / 2 * (2 * ρ ^ 3) = s * ρ ^ 3 := by ring
  have e2 : 2 * (x / 2) * ρ ^ 2 = x * ρ ^ 2 := by ring
  rw [rescaled, scale_height hρ, scale_place hρ]
  dsimp only
  rw [e1, e2]
  ring

lemma abs_curve_sub_le {ρ : ℝ} (hρ : 0 < ρ) (h : Front) (x : ℝ) :
    |curve ρ h x - rescaled (2 * ρ ^ 3) (fun _ ↦ h) (x, 0)| ≤ 1 / ρ := by
  have e := rescaled_eq hρ (fun _ ↦ h) (2 * x) 0
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), zero_div, zero_mul, zero_div, sub_zero] at e
  rw [e, curve_apply, neg_sub_neg, ← sub_div, abs_div, abs_of_pos hρ, abs_sub_comm]
  exact div_le_div_of_nonneg_right (abs_extension_sub_floor h _) hρ.le

/-! ### Convergence of starts -/

/-- If the curves converge within a controlled set, then the starts converge. -/
lemma startsConverge_of_curve {A : ℝ} {δ : ℕ → ℝ} {ρ : ℕ → ℝ} {h : ℕ → Front} {f : C(ℝ, ℝ)}
    (hρ1 : ∀ n, 1 ≤ ρ n) (hρ : Tendsto ρ atTop atTop) (hA : ∀ n, curve (ρ n) (h n) ∈ Controlled A δ)
    (hf : Tendsto (fun n ↦ curve (ρ n) (h n)) atTop (𝓝 f)) :
    StartsConverge (fun n ↦ 2 * ρ n ^ 3) h f := by
  refine ⟨((tendsto_pow_atTop three_ne_zero).comp hρ).const_mul_atTop two_pos, ?_, ?_⟩
  · refine ⟨A + 1, fun n x ↦ ?_⟩
    have h1 := abs_curve_sub_le (one_pos.trans_le (hρ1 n)) (h n) x
    have h2 : 1 / ρ n ≤ 1 := by
      rw [div_le_one (one_pos.trans_le (hρ1 n))]
      exact hρ1 n
    have h3 := abs_sub_abs_le_abs_sub (rescaled (2 * ρ n ^ 3) (fun _ ↦ h n) (x, 0))
      (curve (ρ n) (h n) x)
    rw [abs_sub_comm] at h3
    have h4 := (hA n).1 x
    have h5 := abs_nonneg x
    linarith
  · intro B
    have h1 := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hf (Icc (-B) B)
      isCompact_Icc
    rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
    intro ε hε
    have h2 : ∀ᶠ n in atTop, 1 / ρ n < ε / 2 := by
      have h3 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hρ
      exact h3.eventually_lt_const (half_pos hε)
    filter_upwards [h1 (ε / 2) (half_pos hε), h2] with n h3 h4 x hx
    have h5 := h3 x hx
    have h6 := abs_curve_sub_le (one_pos.trans_le (hρ1 n)) (h n) x
    rw [← Real.dist_eq] at h6
    calc dist (f x) (rescaled (2 * ρ n ^ 3) (fun _ ↦ h n) (x, 0))
        ≤ dist (f x) (curve (ρ n) (h n) x) +
          dist (curve (ρ n) (h n) x) (rescaled (2 * ρ n ^ 3) (fun _ ↦ h n) (x, 0)) :=
          dist_triangle _ _ _
      _ < ε := by linarith

end GroupApproximation.Growth.Law
