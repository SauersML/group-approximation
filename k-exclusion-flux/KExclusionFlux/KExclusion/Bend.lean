/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Concave

/-!
# How much the speed is bent, at least

`speed K` is strictly concave on `[0, K]`.  Here is a bound from below for the bend: for slopes that
are at least `d` away from `0` and `K`,

`2 * speed K c - speed K (c - L) - speed K (c + L) ≥ κ * L ^ 4680`  (`exists_bend_ge`),

with a constant `κ > 0` that depends on `K` and `d` only.  The exponent is far from the truth; one
expects 2.  What counts is that it is some power: then it is enough to look at times that are a
power of the distance.

*Proof.*  Somewhere in the interval the speed is bent by a power of `L`, for some step
(`exists_curved`).  A concave function that is bent somewhere in an interval is bent at least half
as much over the whole interval (`second_difference_le`).
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion

variable {S : Set ℝ} {f : ℝ → ℝ} {c L u e : ℝ}

/-- For a concave function the second difference at a point of an interval is at most twice the one
of the whole interval. -/
theorem second_difference_le (hf : ConcaveOn ℝ S f) (hx : c - L ∈ S) (hy : c + L ∈ S) (hL : 0 < L)
    (he : 0 ≤ e) (hue : |u - c| + e ≤ L) :
    2 * f u - f (u - e) - f (u + e) ≤ 2 * (2 * f c - f (c - L) - f (c + L)) := by
  have hS := hf.1.ordConnected
  have h1 := abs_le.1 (le_sub_iff_add_le.2 hue)
  have hu : u ∈ S := hS.out hx hy ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have h2 := three_points hf hx hy (by linarith [h1.1] : c - L ≤ u - e) (by linarith [h1.2])
  have h3 := three_points hf hx hy (by linarith [h1.1] : c - L ≤ u + e) (by linarith [h1.2])
  have h4 := three_points hf hx hy (by linarith : c - L ≤ c) (by linarith)
  have h5 : L * 0 ≤ L * (2 * f c - f (c - L) - f (c + L)) := by linarith
  have h6 : 0 ≤ 2 * f c - f (c - L) - f (c + L) := le_of_mul_le_mul_left h5 hL
  have h7 : 2 * L * (2 * f u - f (u - e) - f (u + e)) ≤
      2 * L * (2 * (2 * f c - f (c - L) - f (c + L))) := by
    rcases le_total c u with h | h
    · have h8 := three_points hf hx hu (by linarith : c - L ≤ c) h
      have h9 := mul_nonneg (by linarith [h1.2] : 0 ≤ L - (u - c)) h6
      linarith
    · have h8 := three_points hf hu hy h (by linarith : c ≤ c + L)
      have h9 := mul_nonneg (by linarith [h1.1] : 0 ≤ L - (c - u)) h6
      linarith
  exact le_of_mul_le_mul_left h7 (by linarith)

/-- **The bend of the speed is at least a power of the length.** -/
theorem exists_bend_ge (K : ℕ) {d : ℝ} (hd : 0 < d) : ∃ κ : ℝ, 0 < κ ∧ ∀ c L : ℝ, 0 < L → L ≤ 1 →
    d ≤ c - L → c + L ≤ K - d →
      κ * L ^ 4680 ≤ 2 * speed K c - speed K (c - L) - speed K (c + L) := by
  obtain ⟨C, hC, h1⟩ := exists_curved K hd
  have hC1 : 0 < C := zero_lt_one.trans_le hC
  have hC0 : 0 < C ^ 60 := pow_pos hC1 60
  refine ⟨1 / (2 * C ^ 60), by positivity, fun c L hL hL1 hc hc' ↦ ?_⟩
  obtain ⟨u, e, he, hue, h2⟩ := h1 c L hL hL1 hc hc'
  have hp : (78 : ℕ) * 60 = 4680 := by norm_num
  rw [div_pow, ← pow_mul, hp, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos hL 4680), one_mul] at h2
  have h3 : 2 * speed K u - speed K (u - e) - speed K (u + e) ≤
      2 * (2 * speed K c - speed K (c - L) - speed K (c + L)) :=
    second_difference_le concaveOn_speed ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hL he
      hue
  have h4 := h2.le.trans (mul_le_mul_of_nonneg_left h3 hC0.le)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  refine h4.trans (le_of_eq ?_)
  ring

end KExclusionFlux.KExclusion
