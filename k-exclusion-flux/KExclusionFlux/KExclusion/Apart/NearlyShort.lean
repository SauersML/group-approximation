/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.TypicalPlace

set_option autoImplicit false

/-!
# Nearly best ways are short

`HeightsArePrices.nearlyShortWays`: if the increments of the flat end have the size of a random
walk (`FlatMoments`), then in `R` units of time no way goes farther than a constant times `R` that
costs at most `R` more than the best way, plus a small multiple of its own distance.

*Proof.*  This is the proof of `HeightsArePrices.shortWays` with other constants.  To wait at the
start costs at most `2 * R`.  A way that goes to the distance `D` pays at least `d * D` for its
steps, where `d` is the smaller one of the two prices of a step.  If it costs at most
`R + d * D / 4` more than the best way and `12 * R ≤ d * D`, then the flat end has an increment of
at least `d * D / 2` over the distance `D`.  That is unlikely.

`HeightsArePrices.typicalMeeting` puts this into `typicalMeeting`.
-/

@[expose] public section

open MeasureTheory

namespace KExclusionFlux.KExclusion.Price

/-- **Nearly best ways are short,** if the increments of the flat end have the size of a random
walk. -/
theorem HeightsArePrices.nearlyShortWays {K p : ℝ} (H : HeightsArePrices K p) (hp : 0 < p)
    (hpK : p < K) (hM : FlatMoments K p) : NearlyShortWays K p := by
  obtain ⟨d, hd⟩ : ∃ d, d = min (K - p) p := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact lt_min (sub_pos.2 hpK) hp
  have hB : 0 < 12 / d := div_pos (by norm_num) hd0
  refine ⟨12 / d, d / 4, hB, div_pos hd0 four_pos, fun A ↦ ?_⟩
  obtain ⟨C₁, hC₁, h1⟩ := H.wait_le hp hpK A
  obtain ⟨C₂, hC₂, h2⟩ := hM.far_le (half_pos hd0) A
  refine ⟨C₁ + C₂ / (12 / d) ^ A, fun R N hR hRN x ↦ ?_⟩
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hr0 : 0 < 12 / d * (R : ℝ) := mul_pos hB hR0
  have h3 := ENNReal.toReal_le_of_le_ofReal (div_nonneg hC₂ (pow_pos hr0 A).le)
    (h2 R (N - R) x (12 / d * R) hr0)
  have h4 := h1 R x hR
  have h5 : C₂ / (12 / d * (R : ℝ)) ^ A = C₂ / (12 / d) ^ A / (R : ℝ) ^ A := by
    rw [mul_pow, div_div]
  rw [h5] at h3
  rw [add_div]
  refine le_trans ?_ (add_le_add h4 h3)
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  obtain ⟨y, hy, h6⟩ := hω
  rcases le_or_gt (2 * (R : ℝ)) (price (K - p) p Set.univ ω 0 R x x) with h7 | h7
  · exact Or.inl h7
  · refine Or.inr ⟨y, hy, ?_⟩
    have h8 := flat_le_add hp hpK ω 0 R (N - R) x x
    rw [Nat.zero_add, Nat.add_sub_cancel' hRN] at h8
    have h9 := (min_mul_le_toll (K - p) p x y).trans
      (toll_le_price (sub_pos.2 hpK).le hp.le mem_all ω 0 R x y)
    rw [← hd] at h9
    have h10 : 12 * (R : ℝ) ≤ d * |(y : ℝ) - x| := by
      have h11 := mul_le_mul_of_nonneg_left hy hd0.le
      have h12 : d * (12 / d * (R : ℝ)) = 12 * R := by
        rw [← mul_assoc, mul_div_cancel₀ _ hd0.ne']
      linarith
    refine le_trans ?_ (le_abs_self _)
    linarith

/-- **The place where two families meet is typical,** without the hypothesis on nearly best
ways. -/
theorem HeightsArePrices.typicalMeeting {K : ℕ} {p : ℝ} (H : HeightsArePrices K p) (hp : 0 < p)
    (hpK : p < K) (hM : FlatMoments K p) (hE : EarlyMeeting K p) (hF : FewContacts K p)
    (hT : TypicalPrices K p) : TypicalMeeting K p :=
  Price.typicalMeeting hp hpK hE hF hT (H.nearlyShortWays hp hpK hM)

end KExclusionFlux.KExclusion.Price
