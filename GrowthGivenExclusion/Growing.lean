import GroupApproximation.Growth.Exact.Main
import GrowthGivenExclusion.Same
import GroupApproximation.Growth.Line.BoxesFollow
import GroupApproximation.Growth.Line.LineExists
import GrowthGivenExclusion.Every

/-!
# Symmetric jumps whose rate grows with the time

**Relative to the limit of one exclusion process**, with a parameter `c₀`, for instance `c₀ = 0`,
the totally asymmetric one: `HasLimit 0 {(c₀, 0)} limit` is a hypothesis here and is not proved.

`limit_growing`: let the maxima fall at the rate `c j` and the minima rise at the rate `1 + c j`, up
to times of the order `T j`.  If `c j / T j ^ (1 / 3)` tends to `0`, then the heights have the same
limit law, jointly at finitely many places and times, from all starts that converge after rescaling,
uniformly on compact sets, and have linear growth.  A fixed rate `c` is a special case.

Symmetric jumps at the rate `c` are expected to dominate up to times of the order `c ^ 3`.  This is
small against `T` exactly if `c` is small against `T ^ (1 / 3)`.  Nothing is proved here about `c`
of that order.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology

namespace GroupApproximation.Growth

namespace Exact

open Starts

/-- The comparison with a weight in the start, along times `T j → ∞`, for parameters `c j` that are
small against the scale of the heights. -/
theorem weightsAlong {T c : ℕ → ℝ} {c₀ : ℝ} (hW : WeightsGrow) (h₀ : 0 ≤ c₀) (hc : ∀ j, 0 ≤ c j)
    (hT : Tendsto T atTop atTop) (hcT : Tendsto (fun j ↦ c j / scale (T j)) atTop (𝓝 0)) :
    WeightsAlong T c (fun _ ↦ 0) c₀ := by
  intro m a b τ S _ _ y f l Ψ hab hL hf hτ hl hΨ ε hε
  obtain ⟨ρ₀, hρ₀, h⟩ := hW m a b τ y f l Ψ hab hL hf hτ hl hΨ ε hε
  have hlim := tendsto_scale hT
  have h1 := hcT.const_mul ρ₀
  rw [mul_zero] at h1
  filter_upwards [hlim.eventually_ge_atTop (2 * ρ₀), hlim.eventually_ge_atTop (ρ₀ * (1 + c₀)),
    h1.eventually_lt_const one_half_pos] with j h3 h4 h5
  have hρ : 0 < scale (T j) := by linarith
  rw [← mul_div_assoc, div_lt_iff₀ hρ] at h5
  exact h (c j) c₀ (hc j) h₀ (scale (T j)) (by linarith) h4

/-- `scale (T j)` is a multiple of `T j ^ (1 / 3)`. -/
theorem small_against_scale {T c : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hcT : Tendsto (fun j ↦ c j / T j ^ (1 / 3 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ c j / scale (T j)) atTop (𝓝 0) := by
  have h1 := hcT.mul_const ((2 : ℝ) ^ (1 / 3 : ℝ))
  rw [zero_mul] at h1
  refine h1.congr' ?_
  filter_upwards [hT.eventually_ge_atTop 0] with j hj
  unfold scale
  rw [Real.div_rpow hj zero_le_two, div_div_eq_mul_div, div_mul_eq_mul_div]

end Exact

variable {limit : C(ℝ, ℝ) → (n : ℕ) → (Fin n → ℝ × ℝ) → ProbabilityMeasure (Fin n → ℝ)} {c₀ : ℝ}

/-- **Symmetric jumps do not change the limit, even if their rate grows with the time `T`**, more
slowly than `T ^ (1 / 3)`: from all starts that converge after rescaling and have linear growth,
relative to the limit of one exclusion process.  The scaling does not contain `c j`: minima rise at
a rate that is larger by exactly `1` than the rate at which maxima fall, whatever `c j` is. -/
theorem limit_growing (h₀ : 0 ≤ c₀) (H : HasLimit 0 {(c₀, 0)} limit) {T c : ℕ → ℝ}
    (hc : ∀ j, 0 ≤ c j) (hcT : Tendsto (fun j ↦ c j / T j ^ (1 / 3 : ℝ)) atTop (𝓝 0)) :
    LimitAlong 0 T c (fun _ ↦ 0) limit := by
  intro f h hconv
  have hT := hconv.times
  have hW : Starts.WeightsAlong T c (fun _ ↦ 0) c₀ :=
    Exact.weightsAlong weights_grow h₀ hc hT (Exact.small_against_scale hT hcT)
  have hS : Starts.StartsAlong T c (fun _ ↦ 0) c₀ :=
    Starts.startsAlong keeps_rising test_rises lineExists boxesFollow hc (fun _ ↦ le_rfl) h₀ hW H
  exact limitAlong H h₀ hS lineExists 0 f h hconv

end GroupApproximation.Growth
