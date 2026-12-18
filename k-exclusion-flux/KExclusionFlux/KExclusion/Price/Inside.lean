/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Cheap
public import KExclusionFlux.KExclusion.Price.Typical

/-!
# Typical prices inside the cone

The typical price of K-exclusion is known in every direction: for a time `n ≥ 1` and a place `y`

`typical (K - p) p n y = n * (speed K p + gap (speed K) K p (y / n))`

(`HeightsArePrices.typical_eq` in `KExclusion/Price/Typical`).  Suppose that the flux has a corner
at `p`.  Then `gap` vanishes on a whole interval of directions, the *cone*, and there the typical
price is `n * speed K p` (`Level`, `HeightsArePrices.level`).  With this the two assumptions of
`KExclusion/Price/Cheap` are true inside the cone:

* `HeightsArePrices.roomy`: the steps alone are cheaper than the typical price;
* `Level.smooth`: nothing is lost where the direction changes, as the typical price is linear.

`HeightsArePrices.sq_le_rate`: a price that is lower than the typical one by `x` per unit of time
has a rate of at least `x ^ 2 / 4` per unit of time.  This holds in every direction, for `x ≤ 1`.-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace KExclusionFlux.KExclusion.Price

/-! ### Directions with one price -/

/-- In the directions from `lo` to `hi` the typical price for a unit of time is `w`. -/
def Level (a b w lo hi : ℝ) : Prop :=
  ∀ (n : ℕ) (y : ℤ), 0 < n → lo * n ≤ y → y ≤ hi * n → typical a b n y = w * n

theorem Level.smooth {a b w lo hi : ℝ} (h : Level a b w lo hi) : Smooth a b lo hi := by
  intro η hη
  refine ⟨1, one_pos, fun τ n n' y y' _ hn hn' h1 h2 h3 h4 h5 ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn0' : (0 : ℝ) < n' := Nat.cast_pos.2 hn'
  have hτ : 0 ≤ τ := by
    by_contra h6
    have h7 := mul_neg_of_neg_of_pos (not_le.1 h6) (mul_pos hn0 hn0')
    linarith [abs_nonneg ((y : ℝ) * n' - y' * n)]
  have h6 : 0 ≤ η * τ * (n + n') := by positivity
  have h7 : lo * (n + n' : ℕ) ≤ (y + y' : ℤ) := by
    push_cast
    linarith
  have h8 : ((y + y' : ℤ) : ℝ) ≤ hi * (n + n' : ℕ) := by
    push_cast
    linarith
  rw [h n y hn h1 h2, h n' y' hn' h3 h4, h (n + n') (y + y') (Nat.add_pos_left hn n') h7 h8,
    Nat.cast_add]
  linarith

/-! ### K-exclusion at a corner of the flux -/

variable {K : ℕ} {p : ℝ}

/-- **At a corner of the flux all directions in the cone have the same price.** -/
theorem HeightsArePrices.level (H : HeightsArePrices K p) (hp : p ∈ Ioo 0 (K : ℝ)) :
    Level (K - p) p (speed K p) (coneLo (speed K) p) (coneHi (speed K) K p) := by
  intro n y hn h1 h2
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h3 : gap (speed K) K p (y / n) = 0 :=
    (gap_eq_zero_iff_mem (shape_speed K) hp).2 ⟨(le_div_iff₀ hn0).2 h1, (div_le_iff₀ hn0).2 h2⟩
  rw [H.typical_eq hp hn, h3, add_zero, mul_comm]

/-- The steps alone are cheaper than the typical price, for directions inside the cone. -/
theorem HeightsArePrices.roomy (H : HeightsArePrices K p) (hp : p ∈ Ioo 0 (K : ℝ)) {δ : ℝ}
    (hδ : 0 ≤ δ) : Roomy (K - p) p (coneLo (speed K) p + δ) (coneHi (speed K) K p - δ)
      (min (K - p) p * δ) := by
  have hp0 : 0 ≤ p := hp.1.le
  have hpK : p ≤ K := hp.2.le
  have ha : 0 ≤ K - p := sub_nonneg.2 hpK
  have hK : (0 : ℝ) ≤ K := hp0.trans hpK
  have hf := shape_speed K
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = coneLo (speed K) p := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = coneHi (speed K) K p := ⟨_, rfl⟩
  have hle : lo ≤ hi := by
    rw [hlo, hhi]
    exact coneLo_le_coneHi hf hp
  -- the price of the steps at the two ends of the cone
  have h1 : (K - p) * hi ≤ speed K p := by
    have h2 := (gap_eq_zero_iff_mem hf hp).2 ⟨hlo.symm.le.trans hle, hhi.le⟩
    have h3 := le_gap hf ⟨hK, le_rfl⟩ p hi
    have h4 := speed_nonneg hK (le_refl (K : ℝ))
    linarith
  have h2 : -(p * lo) ≤ speed K p := by
    have h2 := (gap_eq_zero_iff_mem hf hp).2 ⟨hlo.symm.le, hle.trans hhi.le⟩
    have h3 := le_gap hf ⟨le_rfl, hK⟩ p lo
    have h4 := speed_nonneg (le_refl (0 : ℝ)) hK
    linarith
  rw [← hlo, ← hhi]
  intro n y h3 h4
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h5 : (y : ℝ) = 0 := by
      rw [Nat.cast_zero, mul_zero] at h3 h4
      exact le_antisymm h4 h3
    have h6 : y = 0 := by exact_mod_cast h5
    rw [h6, toll_self, Nat.cast_zero, mul_zero, add_zero]
    exact typical_nonneg _ _ _ _
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h5 : 0 ≤ δ * n := mul_nonneg hδ hn0.le
  have h6 : typical (K - p) p n y = speed K p * n := by
    refine H.level hp n y hn ?_ ?_
    · rw [← hlo]
      linarith
    · rw [← hhi]
      linarith
  have h7 : min (K - p) p * δ * n ≤ (K - p) * (δ * n) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) h5
  have h8 : min (K - p) p * δ * n ≤ p * (δ * n) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) h5
  have h9 := mul_le_mul_of_nonneg_left h4 ha
  have h10 := mul_le_mul_of_nonneg_left h3 hp0
  have h11 := mul_le_mul_of_nonneg_right h1 hn0.le
  have h12 := mul_le_mul_of_nonneg_right h2 hn0.le
  rw [h6, ← le_sub_iff_add_le]
  refine max_le ?_ ?_
  · rw [Int.cast_zero, sub_zero]
    linarith
  · rw [Int.cast_zero, zero_sub]
    linarith

/-- **Low prices are rare:** a saving of `x` per unit of time has a rate of at least `x ^ 2 / 4` per
unit of time. -/
theorem HeightsArePrices.sq_le_rate (H : HeightsArePrices K p) (hp : p ∈ Ioo 0 (K : ℝ)) {n : ℕ}
    (hn : 1 ≤ n) (y : ℤ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hs : toll (K - p) p 0 y < typical (K - p) p n y - x * n) :
    1 / 4 * x ^ 2 * n ≤ rate (K - p) p n y (typical (K - p) p n y - x * n) := by
  have hp0 : 0 ≤ p := hp.1.le
  have hpK : p ≤ K := hp.2.le
  have ha : 0 ≤ K - p := sub_nonneg.2 hpK
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = typical (K - p) p n y := ⟨_, rfl⟩
  rw [← hτ] at hs ⊢
  have h1 : Tendsto (fun k : ℕ ↦ 1 / 4 * x ^ 2 * n - Real.log 2 / (k : ℝ)) atTop
      (𝓝 (1 / 4 * x ^ 2 * n)) := by
    have h2 : Tendsto (fun k : ℕ ↦ Real.log 2 / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h3 := (tendsto_const_nhds (x := 1 / 4 * x ^ 2 * (n : ℝ))).sub h2
    rwa [sub_zero] at h3
  refine le_of_tendsto_of_tendsto h1 (tendsto_rate ha hp0 n hs) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hkn : 1 ≤ k * n := Nat.succ_le_of_lt (Nat.mul_pos hk hn)
  have hkn0 : (0 : ℝ) < k * n := mul_pos hk0 hn0
  refine (le_div_iff₀ hk0).2 ?_
  rw [sub_mul, div_mul_cancel₀ _ hk0.ne']
  have h2 := H.price_tail hp0 hpK hkn 0 (k * y) (s := x * (k * n : ℕ))
    (mul_nonneg hx (Nat.cast_nonneg _)) (mul_le_of_le_one_left (Nat.cast_nonneg _) hx1)
  have h3 : lowProb (K - p) p (k * n) (k * y) (k * (τ - x * n)) ≤
      2 * Real.exp (-(1 / 4 * (x * (k * n : ℕ)) ^ 2 / (k * n : ℕ))) := by
    unfold lowProb
    refine (measureReal_mono fun ω hω ↦ ?_).trans h2
    have h4 : price (K - p) p Set.univ ω 0 (k * n) 0 (k * y) < k * (τ - x * n) := hω
    have h5 := (le_div_iff₀ hk0).1 (typical_le_div (K - p) p n y hk)
    unfold meanPrice at h5
    rw [← hτ] at h5
    change x * ((k * n : ℕ) : ℝ) ≤ |price (K - p) p Set.univ ω 0 (k * n) 0 (k * y) -
      ∫ ω', price (K - p) p Set.univ ω' 0 (k * n) 0 (k * y) ∂blockLaw|
    refine le_abs.2 (Or.inr ?_)
    rw [Nat.cast_mul]
    linarith
  have h4 : 1 / 4 * (x * ((k * n : ℕ) : ℝ)) ^ 2 / ((k * n : ℕ) : ℝ) = 1 / 4 * x ^ 2 * n * k := by
    rw [Nat.cast_mul, div_eq_iff hkn0.ne']
    ring
  have h5 := Real.log_le_log (lowProb_pos ha hp0 (k * n) (toll_mul_lt hk hs)) h3
  rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp, h4] at h5
  unfold rarity
  linarith

end KExclusionFlux.KExclusion.Price
