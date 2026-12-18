/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Meet
public import KExclusionFlux.KExclusion.SpeedUpper
public import Mathlib.Probability.IdentDistrib

/-!
# The law of the tilted prices

`tilted (K - p) p s ω n x` is the least price from the place `x` through `n` units of time, if an
end at `y` costs `s * y`.  With the time turned around it is the height of K-exclusion at `x` over
the line of the slope `K - p`, for the straight start of the slope `K - p + s`
(`identDistrib_tilted`).

* `HeightsArePrices.integral_tilted`: the mean is `s * x` plus the mean of this height at `0`.
* `HeightsArePrices.tilted_far_le`: after `n = X ^ 60` units of time the tilted price is
  `s * x + n * speed K (K - p + s)`, up to a constant times `X ^ 50`, except with a probability of
  at most a constant divided by `X`, uniformly in the tilt and in the place.
* `HeightsArePrices.tilted_gap_le`: if the tilt goes from `-s` to `s`, then the advantage of the
  start `0` over the start `l` changes by `2 * s * l` in the mean, so by at least one only with a
  probability of at most `2 * s * l`.

That heights of growth rules of this kind are least prices of ways is due to T. Seppäläinen
(Ann. Probab. 27 (1999), 361-415).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace KExclusionFlux.KExclusion.Price

variable {K p s : ℝ}

/-- **A tilted price has the law of a height.** -/
theorem identDistrib_tilted (hp : 0 ≤ p) (hpK : p ≤ K) (hs : 0 ≤ K - p + s) (hsK : K - p + s ≤ K)
    (n : ℕ) (x : ℤ) :
    IdentDistrib (fun ω ↦ heightAt K (K - p) (line (K - p + s)) ω n x + -((K - p) * (x : ℝ)))
      (fun ω ↦ tilted (K - p) p s ω n x) blockLaw blockLaw := by
  have hA := admissible_line hs hsK
  have h1 : Measurable fun ω : Blocks ↦
      heightAt K (K - p) (line (K - p + s)) ω n x + -((K - p) * (x : ℝ)) :=
    (measurable_heightAt K (K - p) (line (K - p + s)) n x).add_const _
  have h2 := measurable_tilted (K - p) p s n x
  have h3 : (fun ω : Blocks ↦
      heightAt K (K - p) (line (K - p + s)) ω n x + -((K - p) * (x : ℝ))) =ᵐ[blockLaw]
        (fun ω ↦ tilted (K - p) p s ω n x) ∘ turn n := by
    filter_upwards [ae_between] with ω hω
    have h4 := heightAt_turn hA (sub_nonneg.2 hpK) (sub_le_self K hp) hω n x
    have h5 : (fun y : ℤ ↦ line (K - p + s) y - (K - p) * (y : ℝ)) =
        fun y : ℤ ↦ s * (y : ℝ) := by
      funext y
      change (K - p + s) * (y : ℝ) - (K - p) * (y : ℝ) = s * (y : ℝ)
      ring
    rw [h5, sub_sub_cancel] at h4
    change heightAt K (K - p) (line (K - p + s)) ω n x + -((K - p) * (x : ℝ)) =
      toEnds (K - p) p (fun y ↦ s * (y : ℝ)) (turn n ω) n x
    rw [h4]
    ring
  refine ⟨h1.aemeasurable, h2.aemeasurable, ?_⟩
  have h6 := Measure.map_map (μ := blockLaw) h2 (measurable_turn n)
  rw [map_turn] at h6
  rw [Measure.map_congr h3]
  exact h6.symm

/-- The mean of a tilted price. -/
theorem HeightsArePrices.integral_tilted (H : HeightsArePrices K (K - p)) (hp : 0 ≤ p)
    (hpK : p ≤ K) (hs : 0 ≤ K - p + s) (hsK : K - p + s ≤ K) (n : ℕ) (x : ℤ) :
    Integrable (fun ω ↦ tilted (K - p) p s ω n x) blockLaw ∧
      ∫ ω, tilted (K - p) p s ω n x ∂blockLaw =
        s * (x : ℝ) + lineMean K n (K - p + s) := by
  have h1 := identDistrib_tilted hp hpK hs hsK n x
  have h2 := integrable_heightAt (admissible_line hs hsK) (sub_nonneg.2 hpK) (sub_le_self K hp) n x
  refine ⟨h1.integrable_snd (h2.add (integrable_const _)), ?_⟩
  rw [← h1.integral_eq, integral_add h2 (integrable_const _), integral_const, probReal_univ,
    one_smul, H.integral_heightAt_line hs hsK n x]
  ring

theorem integrable_exp_heightAt {g : ℤ → ℝ} (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K)
    (n : ℕ) (x : ℤ) (θ : ℝ) :
    Integrable (fun ω ↦ Real.exp (θ * heightAt K p g ω n x)) blockLaw := by
  refine ((integrable_exp_price_univ hp hpK n x x |θ|).const_mul
    (Real.exp (|θ| * |g x|))).mono' ((Real.measurable_exp.comp
      ((measurable_heightAt K p g n x).const_mul θ)).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  have h1 := le_heightAt hg hp hpK ω n x
  have h2 := heightAt_le hg hp hpK ω n x x
  have h3 := price_nonneg (K - p) p Set.univ ω 0 n x x
  rw [sub_self, mul_zero, add_zero] at h2
  have h4 : |heightAt K p g ω n x| ≤ |g x| + price (K - p) p Set.univ ω 0 n x x :=
    abs_le.2 ⟨by linarith [neg_abs_le (g x)], by linarith [le_abs_self (g x)]⟩
  change ‖Real.exp (θ * heightAt K p g ω n x)‖ ≤
    Real.exp (|θ| * |g x|) * Real.exp (|θ| * price (K - p) p Set.univ ω 0 n x x)
  rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add, ← mul_add]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h4 (abs_nonneg θ)

/-- **A tilted price is close to its mean.** -/
theorem HeightsArePrices.tilted_tail (H : HeightsArePrices K (K - p)) (hp : 0 ≤ p) (hpK : p ≤ K)
    (hs : 0 ≤ K - p + s) (hsK : K - p + s ≤ K) {n : ℕ} (hn : 1 ≤ n) (x : ℤ) {r : ℝ} (hr : 0 ≤ r)
    (hrn : r ≤ n) :
    blockLaw.real {ω | r ≤ |tilted (K - p) p s ω n x -
        (s * (x : ℝ) + lineMean K n (K - p + s))|} ≤ 2 * Real.exp (-(1 / 4 * r ^ 2 / n)) := by
  have hA := admissible_line hs hsK
  have hq : 0 ≤ K - p := sub_nonneg.2 hpK
  have hqK : K - p ≤ K := sub_le_self K hp
  have h1 := measureReal_abs_ge_le (Nat.cast_pos.2 hn)
    (integrable_exp_heightAt hA hq hqK n x)
    (fun θ _ ↦ H.integral_exp_heightAt_le hA (hp.trans hpK) n x θ) hr hrn
  obtain ⟨c, hc⟩ : ∃ c, c = s * (x : ℝ) + lineMean K n (K - p + s) := ⟨_, rfl⟩
  have hS : MeasurableSet {v : ℝ | r ≤ |v - c|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_id.sub_const c))
  have h2 := (identDistrib_tilted hp hpK hs hsK n x).measure_mem_eq hS
  have h3 : (fun ω ↦ heightAt K (K - p) (line (K - p + s)) ω n x + -((K - p) * (x : ℝ))) ⁻¹'
      {v : ℝ | r ≤ |v - c|} = {ω | r ≤ |heightAt K (K - p) (line (K - p + s)) ω n x -
        ∫ ω', heightAt K (K - p) (line (K - p + s)) ω' n x ∂blockLaw|} := by
    ext ω
    change r ≤ |heightAt K (K - p) (line (K - p + s)) ω n x + -((K - p) * (x : ℝ)) - c| ↔
      r ≤ |heightAt K (K - p) (line (K - p + s)) ω n x -
        ∫ ω', heightAt K (K - p) (line (K - p + s)) ω' n x ∂blockLaw|
    have h4 : heightAt K (K - p) (line (K - p + s)) ω n x + -((K - p) * (x : ℝ)) - c =
        heightAt K (K - p) (line (K - p + s)) ω n x -
          ∫ ω', heightAt K (K - p) (line (K - p + s)) ω' n x ∂blockLaw := by
      rw [H.integral_heightAt_line hs hsK n x, hc]
      ring
    rw [h4]
  rw [h3] at h2
  rw [← hc]
  refine le_trans (le_of_eq ?_) h1
  exact (congrArg ENNReal.toReal h2).symm

/-- `exp (-r)` is at most `1 / r`. -/
theorem exp_neg_le_one_div {r : ℝ} (hr : 0 < r) : Real.exp (-r) ≤ 1 / r := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hr (by linarith [Real.add_one_le_exp r])

/-- **Uniformly in the tilt, a tilted price is given by the speed,** up to a power of the time that
is smaller than one. -/
theorem HeightsArePrices.tilted_far_le (H : HeightsArePrices K (K - p)) (hp : 0 ≤ p)
    (hpK : p ≤ K) {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 1 ≤ C ∧ ∀ s, d ≤ K - p + s → K - p + s ≤ K - d →
      ∀ (n : ℕ) (X : ℝ), 1 ≤ X → (n : ℝ) = X ^ 60 → ∀ x : ℤ,
        blockLaw.real {ω | C * X ^ 50 ≤ |tilted (K - p) p s ω n x -
          (s * (x : ℝ) + n * speed K (K - p + s))|} ≤ 8 / X := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_lineMean_le (K := K) hd
  refine ⟨C₁ + 1, by linarith, fun s hs hsK n X hX hn x ↦ ?_⟩
  have hs0 : 0 ≤ K - p + s := hd.le.trans hs
  have hsK' : K - p + s ≤ K := by linarith
  have hX0 : 0 < X := one_pos.trans_le hX
  have h50 : 0 < X ^ 50 := pow_pos hX0 50
  have hn0 : 0 < X ^ 60 := pow_pos hX0 60
  have hn1 : 1 ≤ n := by
    have h2 : (1 : ℝ) ≤ n := by
      rw [hn]
      exact one_le_pow₀ hX
    exact_mod_cast h2
  have h2 := h1 (K - p + s) hs hsK X hX
  have h3 := mul_speed_le hs0 hsK' (Nat.cast_nonneg (α := ℝ) n)
  rw [← hn] at h2
  have h4 : C₁ * X ^ 31 ≤ C₁ * X ^ 50 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by norm_num)) hC₁
  have h5 := H.tilted_tail hp hpK hs0 hsK' hn1 x h50.le (by
    rw [hn]
    exact pow_le_pow_right₀ hX (by norm_num))
  refine le_trans (measureReal_mono (fun ω hω ↦ ?_)) (h5.trans ?_)
  · have h6 : (C₁ + 1) * X ^ 50 ≤ |tilted (K - p) p s ω n x -
      (s * (x : ℝ) + n * speed K (K - p + s))| := hω
    have h7 := abs_sub_le (tilted (K - p) p s ω n x) (s * (x : ℝ) + lineMean K n (K - p + s))
      (s * (x : ℝ) + n * speed K (K - p + s))
    have h8 : |s * (x : ℝ) + lineMean K n (K - p + s) -
        (s * (x : ℝ) + n * speed K (K - p + s))| ≤ C₁ * X ^ 50 := by
      rw [add_sub_add_left_eq_sub]
      exact abs_le.2 ⟨by linarith [mul_nonneg hC₁ h50.le], by linarith⟩
    change X ^ 50 ≤ |tilted (K - p) p s ω n x - (s * (x : ℝ) + lineMean K n (K - p + s))|
    rw [add_mul, one_mul] at h6
    linarith
  · have h6 : 1 / 4 * (X ^ 50) ^ 2 / (n : ℝ) = X ^ 40 / 4 := by
      rw [hn, div_eq_iff hn0.ne']
      ring
    rw [h6]
    have h7 : 0 < X ^ 40 / 4 := div_pos (pow_pos hX0 40) four_pos
    refine (mul_le_mul_of_nonneg_left (exp_neg_le_one_div h7) zero_le_two).trans ?_
    have h8 : X ≤ X ^ 40 := le_self_pow₀ hX (by norm_num)
    have h9 : (2 : ℝ) * (1 / (X ^ 40 / 4)) = 8 / X ^ 40 := by
      rw [one_div_div]
      ring
    rw [h9]
    exact div_le_div_of_nonneg_left (by norm_num) hX0 h8

/-- **The advantage of a start depends little on the tilt.**  If the tilt of the ends goes from
`-s` to `s`, then the advantage of the start `0` over the start `l` changes by at least one with a
probability of at most `2 * s * l`. -/
theorem HeightsArePrices.tilted_gap_le (H : HeightsArePrices K (K - p)) (hp : 0 < p) (hpK : p < K)
    (hs : 0 ≤ s) (hsa : s < K - p) (hsp : s < p) {l : ℤ} (hl : 0 ≤ l) (n : ℕ) :
    blockLaw.real {ω | 1 ≤ tilted (K - p) p (-s) ω n 0 - tilted (K - p) p (-s) ω n l -
      (tilted (K - p) p s ω n 0 - tilted (K - p) p s ω n l)} ≤ 2 * s * l := by
  obtain ⟨i1, m1⟩ := H.integral_tilted (s := -s) hp.le hpK.le (by linarith) (by linarith) n 0
  obtain ⟨i2, m2⟩ := H.integral_tilted (s := -s) hp.le hpK.le (by linarith) (by linarith) n l
  obtain ⟨i3, m3⟩ := H.integral_tilted (s := s) hp.le hpK.le (by linarith) (by linarith) n 0
  obtain ⟨i4, m4⟩ := H.integral_tilted (s := s) hp.le hpK.le (by linarith) (by linarith) n l
  have h1 : 0 ≤ᵐ[blockLaw] fun ω ↦ tilted (K - p) p (-s) ω n 0 - tilted (K - p) p (-s) ω n l -
      (tilted (K - p) p s ω n 0 - tilted (K - p) p s ω n l) := by
    filter_upwards [ae_exchange (sub_pos.2 hpK) hp] with ω hω
    exact tilted_gap_nonneg hp hpK hl hs hsa hsp hω
  have h2 := mul_meas_ge_le_integral_of_nonneg h1 ((i1.sub i2).sub (i3.sub i4)) 1
  rw [one_mul] at h2
  refine h2.trans (le_of_eq ?_)
  have e1 := integral_sub (i1.sub i2) (i3.sub i4)
  have e2 := integral_sub i1 i2
  have e3 := integral_sub i3 i4
  simp only [Pi.sub_apply] at e1
  change ∫ ω, (tilted (K - p) p (-s) ω n 0 - tilted (K - p) p (-s) ω n l -
    (tilted (K - p) p s ω n 0 - tilted (K - p) p s ω n l)) ∂blockLaw = 2 * s * l
  rw [e1, e2, e3, m1, m2, m3, m4, Int.cast_zero]
  ring

end KExclusionFlux.KExclusion.Price
