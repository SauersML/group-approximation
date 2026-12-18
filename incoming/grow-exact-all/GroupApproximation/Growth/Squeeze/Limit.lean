import GroupApproximation.Growth.Squeeze.Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# From the squeeze to the limit

First the time goes to infinity with the parameter `n` of the local comparison fixed, then `n`
goes to infinity. This works although the asymmetry `c + C n * k₁` of the comparison process grows
without control, because the limit for `k = 0` does not depend on the asymmetry
(`tendsto_of_squeezedBelow`). For `c = 0` there is no comparison from below, but `J T k 0` lies
between `J T k 1` and `J T 0 0`.

`sameSize` applies this to the function `A` that measures the size `w`.
-/

set_option autoImplicit false

open Filter Set Topology

namespace GroupApproximation.Growth.Squeeze

/-- The scale `T ^ (-1/3)` tends to zero. -/
theorem tendsto_scale : Tendsto (fun T : ℝ ↦ T ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop (by norm_num)

/-- **First the time, then the parameter of the comparison.** If for `k = 0` the rescaled `J` and
`w` have limits `j`, `ω` that do not depend on `c`, then the rescaled `J` has the limit `j` for
all rates. -/
theorem tendsto_of_squeezedBelow {κ : ℝ → ℝ} {w J : ℝ → ℝ → ℝ → ℝ} {j ω B b : ℝ}
    (hJ : ∀ c, 0 ≤ c → Tendsto (fun T ↦ T ^ (-(1 / 3) : ℝ) * J T 0 c) atTop (𝓝 j))
    (hw : ∀ c, 0 ≤ c → Tendsto (fun T ↦ T ^ (-(1 / 3) : ℝ) * w T 0 c) atTop (𝓝 ω))
    (hfall : ∀ T, 0 < T → FallsUpTo b (J T)) (hsq : SqueezedBelow κ w J)
    (hκ : ∀ᶠ T in atTop, T ^ (-(1 / 3) : ℝ) * κ T ≤ B) {k : ℝ} (hk : 0 ≤ k) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun T ↦ T ^ (-(1 / 3) : ℝ) * J T k c) atTop (𝓝 j) := by
  have hb : Tendsto (fun T : ℝ ↦ T ^ (-(1 / 3) : ℝ) * b) atTop (𝓝 0) := by
    simpa using tendsto_scale.mul_const b
  -- the upper bound
  have hup : ∀ c, 0 ≤ c → Tendsto (fun T ↦ T ^ (-(1 / 3) : ℝ) * J T 0 c + T ^ (-(1 / 3) : ℝ) * b)
      atTop (𝓝 j) := fun c hc ↦ by simpa using (hJ c hc).add hb
  have hle : ∀ c, 0 ≤ c → ∀ᶠ T in atTop, T ^ (-(1 / 3) : ℝ) * J T k c ≤
      T ^ (-(1 / 3) : ℝ) * J T 0 c + T ^ (-(1 / 3) : ℝ) * b := by
    intro c hc
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hfall T hT le_rfl hk hc le_rfl)
      (Real.rpow_pos_of_pos hT _).le
  -- positive `c`
  have hpos : ∀ c, 0 < c → Tendsto (fun T ↦ T ^ (-(1 / 3) : ℝ) * J T k c) atTop (𝓝 j) := by
    intro c hc
    obtain ⟨C, η, d, hC, hη, hη0, hlow⟩ := hsq k hk c hc
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · -- the bound that remains for large times, as a function of `n`
      have hg : Tendsto (fun n ↦ j - k * η n * (B + Real.exp (4 * k * η n) * ω)) atTop (𝓝 j) := by
        have h1 : Tendsto (fun n ↦ Real.exp (4 * k * η n)) atTop (𝓝 (Real.exp (4 * k * 0))) :=
          (Real.continuous_exp.tendsto _).comp (hη0.const_mul (4 * k))
        have h2 := ((hη0.const_mul k).mul ((h1.mul_const ω).const_add B)).const_sub j
        simpa using h2
      obtain ⟨n, hn⟩ := ((tendsto_order.1 hg).1 a ha).exists
      have hcn : 0 ≤ c + C n * k := add_nonneg hc.le (mul_nonneg (hC n) hk)
      have hf : Tendsto (fun T ↦ T ^ (-(1 / 3) : ℝ) * J T 0 (c + C n * k) - k * η n *
          (B + Real.exp (4 * k * η n) * (T ^ (-(1 / 3) : ℝ) * w T 0 (c + C n * k))) -
          T ^ (-(1 / 3) : ℝ) * d n) atTop
          (𝓝 (j - k * η n * (B + Real.exp (4 * k * η n) * ω))) := by
        have h1 := (((hJ _ hcn).sub ((((hw _ hcn).const_mul (Real.exp (4 * k * η n))).const_add
          B).const_mul (k * η n)))).sub (tendsto_scale.mul_const (d n))
        simpa using h1
      filter_upwards [(tendsto_order.1 hf).1 a hn, hlow n, hκ, eventually_gt_atTop 0]
        with T h1 h2 h3 hT
      refine h1.trans_le ?_
      have hs : 0 < T ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hT _
      have h4 := mul_le_mul_of_nonneg_left h2 hs.le
      have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hk (hη n))
      linarith
    · filter_upwards [(tendsto_order.1 (hup c hc.le)).2 a ha, hle c hc.le] with T h1 h2
      exact h2.trans_lt h1
  rcases hc.eq_or_lt with rfl | hc
  · have h1 : Tendsto (fun T ↦ T ^ (-(1 / 3) : ℝ) * J T k 1 - T ^ (-(1 / 3) : ℝ) * b) atTop
        (𝓝 j) := by
      simpa using (hpos 1 one_pos).sub hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 (hup 0 le_rfl) ?_ (hle 0 le_rfl)
    filter_upwards [eventually_gt_atTop 0] with T hT
    have h2 := mul_le_mul_of_nonneg_left (hfall T hT hk le_rfl le_rfl zero_le_one)
      (Real.rpow_pos_of_pos hT (-(1 / 3))).le
    linarith
  · exact hpos c hc

/-- **The size of the fluctuations has the same limit for all rates.** -/
theorem sameSize : SameSize := by
  rintro κ w A ω hw hA ⟨b, hfall⟩ hsq ⟨B, hκ⟩ k hk c hc
  have hA0 : ∀ c, 0 ≤ c →
      Tendsto (fun T ↦ T ^ (-(1 / 3) : ℝ) * A T 0 c) atTop (𝓝 (-(ω / 4))) := by
    intro c hc
    have h1 : Tendsto (fun T ↦ -(T ^ (-(1 / 3) : ℝ) * w T 0 c / 4)) atTop (𝓝 (-(ω / 4))) :=
      ((hw c hc).div_const 4).neg
    have h2 : Tendsto (fun T ↦ -(T ^ (-(1 / 3) : ℝ) * w T 0 c / 4) - T ^ (-(1 / 3) : ℝ)) atTop
        (𝓝 (-(ω / 4))) := by
      simpa using h1.sub tendsto_scale
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with T hT
      have h3 := mul_le_mul_of_nonneg_left (hA T hT 0 0 ⟨le_rfl, le_rfl⟩ c hc).2.1
        (Real.rpow_pos_of_pos hT (-(1 / 3))).le
      linarith
    · filter_upwards [eventually_gt_atTop 0] with T hT
      have h3 := mul_le_mul_of_nonneg_left (hA T hT 0 0 ⟨le_rfl, le_rfl⟩ c hc).2.2
        (Real.rpow_pos_of_pos hT (-(1 / 3))).le
      linarith
  have hAk := tendsto_of_squeezedBelow hA0 hw hfall hsq hκ hk hc
  have h1 : Tendsto (fun T ↦ -4 * (T ^ (-(1 / 3) : ℝ) * A T k c)) atTop (𝓝 ω) := by
    have h2 := hAk.const_mul (-4)
    have h3 : -4 * -(ω / 4) = ω := by ring
    rwa [h3] at h2
  have h2 : Tendsto (fun T ↦ -4 * (T ^ (-(1 / 3) : ℝ) * A T k c) - 4 * T ^ (-(1 / 3) : ℝ)) atTop
      (𝓝 ω) := by
    simpa using h1.sub (tendsto_scale.const_mul 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with T hT
    have h3 := mul_le_mul_of_nonneg_left (hA T hT k k ⟨hk, le_rfl⟩ c hc).2.1
      (Real.rpow_pos_of_pos hT (-(1 / 3))).le
    linarith
  · filter_upwards [eventually_gt_atTop 0] with T hT
    have h3 := mul_le_mul_of_nonneg_left (hA T hT k k ⟨hk, le_rfl⟩ c hc).2.2
      (Real.rpow_pos_of_pos hT (-(1 / 3))).le
    linarith

end GroupApproximation.Growth.Squeeze
