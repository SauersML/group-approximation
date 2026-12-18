/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Gap

/-!
# At the ends of the cone the mean price is right

Let `f` be the flux, `p` a density and `e n y` the mean excess of the best way from the place `0` to
the place `y` in the time `n`: its mean price minus `f p` for each unit of time.  `MeanExcess` lists
what is used about it:

* for every density `u` it is at least `n * (f u - f p) + (u - p) * y`,
* for every density `u` strictly between `0` and `K` and every large `n` this is nearly attained at
  some place `y`,
* it changes by at most a constant when `y` moves by one.

The first property says that the mean excess for each unit of time is at least the gap
(`MeanExcess.mul_gap_le`).  Here it is shown that at the two ends of the cone it tends to zero
(`MeanExcess.tendsto_lo`, `MeanExcess.tendsto_hi`).

*Proof for the left end `lo`.*  Let `δ > 0`.  Take a density `u₀ < p` for which the slope of `f`
between `u₀` and `p` is right up to `δ`, and the density `u₁` halfway between them.  A place `y`
where the bound for `u₁` is nearly attained satisfies the bounds for `p` and `u₀`, too.  This leaves
for `y / n` only values that differ from `lo` by at most `3 * δ`, and the mean excess at `y` is at
most `4 * δ * K * n`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace KExclusionFlux.KExclusion.Price

/-- What is used about the mean excess `e n y` of the best way to the place `y` in the time `n`. -/
structure MeanExcess (f : ℝ → ℝ) (K p D : ℝ) (e : ℕ → ℤ → ℝ) : Prop where
  line_le : ∀ u ∈ Icc 0 K, ∀ (n : ℕ) (y : ℤ), n * (f u - f p) + (u - p) * y ≤ e n y
  exists_le : ∀ u ∈ Ioo 0 K, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ y : ℤ,
    e n y ≤ n * (f u - f p + ε) + (u - p) * y
  le_add : ∀ (n : ℕ) (y y' : ℤ), e n y ≤ e n y' + D * |(y : ℝ) - y'|

variable {f : ℝ → ℝ} {K p D c : ℝ} {e : ℕ → ℤ → ℝ}

theorem MeanExcess.nonneg (he : MeanExcess f K p D e) (hp : p ∈ Icc 0 K) (n : ℕ) (y : ℤ) :
    0 ≤ e n y := by
  have h1 := he.line_le p hp n y
  rwa [sub_self, sub_self, mul_zero, zero_mul, add_zero] at h1

/-- **The mean excess is at least the gap for each unit of time.** -/
theorem MeanExcess.mul_gap_le (he : MeanExcess f K p D e) (hp : p ∈ Icc 0 K) {n : ℕ} (hn : 1 ≤ n)
    (y : ℤ) : n * gap f K p (y / n) ≤ e n y := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [mul_comm, ← le_div_iff₀ hn0]
  refine gap_le hp fun u hu ↦ ?_
  rw [le_div_iff₀ hn0]
  have h1 : (y : ℝ) / n * n = y := div_mul_cancel₀ _ hn0.ne'
  have h2 : (f u - f p + (u - p) * ((y : ℝ) / n)) * n =
      n * (f u - f p) + (u - p) * ((y : ℝ) / n * n) := by ring
  rw [h2, h1]
  exact he.line_le u hu n y

/-- If places near `c * n` have a small mean excess, then so have all places at most one away from
`c * n`. -/
theorem MeanExcess.tendsto_of_near (he : MeanExcess f K p D e) (hp : p ∈ Icc 0 K) (hD : 0 ≤ D)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ y : ℤ, |(y : ℝ) - c * n| ≤ 3 * δ * n ∧
      e n y ≤ 4 * δ * K * n) {y : ℕ → ℤ} (hy : ∀ n, |(y n : ℝ) - c * n| ≤ 1) :
    Tendsto (fun n : ℕ ↦ e n (y n) / n) atTop (𝓝 0) := by
  have hK : 0 ≤ K := hp.1.trans hp.2
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    ha.trans_le (div_nonneg (he.nonneg hp n _) (Nat.cast_nonneg n)), fun a ha ↦ ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 4 * K + 4 * D + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = a / M := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact div_pos ha hM0
  have hδM : δ * M = a := by
    rw [hδ]
    exact div_mul_cancel₀ a hM0.ne'
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / δ)
  filter_upwards [h δ hδ0, eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hNn hn1
  obtain ⟨y₁, h1, h2⟩ := hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have h3 : 1 ≤ δ * n := by
    have h4 : 1 / δ ≤ n := hN.trans (Nat.cast_le.2 hNn)
    rw [div_le_iff₀ hδ0] at h4
    linarith
  have h4 : |(y n : ℝ) - y₁| ≤ 4 * (δ * n) := by
    have h5 := abs_le.1 h1
    have h6 := abs_le.1 (hy n)
    exact abs_le.2 ⟨by linarith [h5.2, h6.1], by linarith [h5.1, h6.2]⟩
  have h5 := he.le_add n (y n) y₁
  have h6 := mul_le_mul_of_nonneg_left h4 hD
  rw [div_lt_iff₀ hn0, ← hδM, hM]
  have h7 : 0 < δ * n := mul_pos hδ0 hn0
  linarith

/-! ### The two ends -/

theorem MeanExcess.near_lo (he : MeanExcess f K p D e) (hf : Shape f K) (hp : p ∈ Ioo 0 K) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∃ y : ℤ, |(y : ℝ) - coneLo f p * n| ≤ 3 * δ * n ∧
      e n y ≤ 4 * δ * K * n := by
  have h1 : coneLo f p - δ < sSup (leftSlope f p '' Ico 0 p) := sub_lt_self _ hδ
  have hne : (leftSlope f p '' Ico 0 p).Nonempty := ⟨_, 0, ⟨le_rfl, hp.1⟩, rfl⟩
  obtain ⟨_, ⟨u₀, hu₀, rfl⟩, h2⟩ := exists_lt_of_lt_csSup hne h1
  obtain ⟨r, hr⟩ : ∃ r, r = (p - u₀) / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by linarith [hu₀.2]
  have hrK : r ≤ K := by linarith [hu₀.1, hp.2, hp.1]
  have hu₁ : p - r ∈ Ico 0 p := ⟨by linarith [hu₀.1, hp.1], by linarith⟩
  have h3 := leftSlope_le_coneLo hf hp hu₁
  unfold leftSlope at h2 h3
  rw [lt_div_iff₀ (sub_pos.2 hu₀.2)] at h2
  rw [div_le_iff₀ (by linarith)] at h3
  obtain ⟨c, hc⟩ : ∃ c, c = coneLo f p := ⟨_, rfl⟩
  rw [← hc] at h2 h3 ⊢
  have e0 : p - u₀ = 2 * r := by linarith
  have e1 : p - (p - r) = r := by ring
  rw [e0] at h2
  rw [e1] at h3
  have hu₂ : p - r ∈ Ioo 0 K := ⟨by linarith [hu₀.1, hp.1], by linarith [hp.2]⟩
  filter_upwards [he.exists_le (p - r) hu₂ (δ * r) (mul_pos hδ hr0),
    eventually_ge_atTop 1] with n hn hn1
  obtain ⟨y, hy⟩ := hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have h4 := he.nonneg ⟨hp.1.le, hp.2.le⟩ n y
  have h5 := he.line_le u₀ ⟨hu₀.1, hu₀.2.le.trans hp.2.le⟩ n y
  have h6 := mul_le_mul_of_nonneg_left h2.le hn0.le
  have h7 := mul_le_mul_of_nonneg_left h3 hn0.le
  have e2 : u₀ - p = -(2 * r) := by linarith
  have e3 : p - r - p = -r := by ring
  rw [e2] at h5
  rw [e3] at hy
  have h8 : r * y ≤ r * (n * (c + δ)) := by linarith
  have h9 : r * (n * (c - 3 * δ)) ≤ r * y := by linarith
  have h10 := le_of_mul_le_mul_left h8 hr0
  have h11 := le_of_mul_le_mul_left h9 hr0
  have h12 : 0 < δ * n := mul_pos hδ hn0
  refine ⟨y, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  have h13 := mul_le_mul_of_nonneg_left hrK h12.le
  linarith

theorem MeanExcess.near_hi (he : MeanExcess f K p D e) (hf : Shape f K) (hp : p ∈ Ioo 0 K) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∃ y : ℤ, |(y : ℝ) - coneHi f K p * n| ≤ 3 * δ * n ∧
      e n y ≤ 4 * δ * K * n := by
  have h1 : sInf (rightSlope f p '' Ioc p K) < coneHi f K p + δ := lt_add_of_pos_right _ hδ
  have hne : (rightSlope f p '' Ioc p K).Nonempty := ⟨_, K, ⟨hp.2, le_rfl⟩, rfl⟩
  obtain ⟨_, ⟨u₀, hu₀, rfl⟩, h2⟩ := exists_lt_of_csInf_lt hne h1
  obtain ⟨r, hr⟩ : ∃ r, r = (u₀ - p) / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by linarith [hu₀.1]
  have hrK : r ≤ K := by linarith [hu₀.2, hp.1, hp.2]
  have hu₁ : p + r ∈ Ioc p K := ⟨by linarith, by linarith [hu₀.2, hp.2]⟩
  have h3 := coneHi_le_rightSlope hf hp hu₁
  unfold rightSlope at h2 h3
  rw [div_lt_iff₀ (sub_pos.2 hu₀.1)] at h2
  rw [le_div_iff₀ (by linarith)] at h3
  obtain ⟨c, hc⟩ : ∃ c, c = coneHi f K p := ⟨_, rfl⟩
  rw [← hc] at h2 h3 ⊢
  have e0 : u₀ - p = 2 * r := by linarith
  have e1 : p + r - p = r := by ring
  rw [e0] at h2
  rw [e1] at h3
  have hu₂ : p + r ∈ Ioo 0 K := ⟨by linarith [hp.1], by linarith [hu₀.2, hp.2]⟩
  filter_upwards [he.exists_le (p + r) hu₂ (δ * r) (mul_pos hδ hr0),
    eventually_ge_atTop 1] with n hn hn1
  obtain ⟨y, hy⟩ := hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have h4 := he.nonneg ⟨hp.1.le, hp.2.le⟩ n y
  have h5 := he.line_le u₀ ⟨hp.1.le.trans hu₀.1.le, hu₀.2⟩ n y
  have h6 := mul_le_mul_of_nonneg_left h2.le hn0.le
  have h7 := mul_le_mul_of_nonneg_left h3 hn0.le
  rw [e0] at h5
  rw [e1] at hy
  have h8 : r * (n * (c - δ)) ≤ r * y := by linarith
  have h9 : r * y ≤ r * (n * (c + 3 * δ)) := by linarith
  have h10 := le_of_mul_le_mul_left h8 hr0
  have h11 := le_of_mul_le_mul_left h9 hr0
  have h12 : 0 < δ * n := mul_pos hδ hn0
  refine ⟨y, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  have h13 := mul_le_mul_of_nonneg_left hrK h12.le
  linarith

theorem abs_floor_sub_le (x : ℝ) : |(⌊x⌋ : ℝ) - x| ≤ 1 :=
  abs_le.2 ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩

/-- **At the left end of the cone the mean excess for each unit of time tends to zero.** -/
theorem MeanExcess.tendsto_lo (he : MeanExcess f K p D e) (hf : Shape f K) (hp : p ∈ Ioo 0 K)
    (hD : 0 ≤ D) : Tendsto (fun n : ℕ ↦ e n ⌊coneLo f p * n⌋ / n) atTop (𝓝 0) :=
  he.tendsto_of_near ⟨hp.1.le, hp.2.le⟩ hD (fun _ hδ ↦ he.near_lo hf hp hδ)
    fun _ ↦ abs_floor_sub_le _

/-- **At the right end of the cone the mean excess for each unit of time tends to zero.** -/
theorem MeanExcess.tendsto_hi (he : MeanExcess f K p D e) (hf : Shape f K) (hp : p ∈ Ioo 0 K)
    (hD : 0 ≤ D) : Tendsto (fun n : ℕ ↦ e n ⌊coneHi f K p * n⌋ / n) atTop (𝓝 0) :=
  he.tendsto_of_near ⟨hp.1.le, hp.2.le⟩ hD (fun _ hδ ↦ he.near_hi hf hp hδ)
    fun _ ↦ abs_floor_sub_le _

end KExclusionFlux.KExclusion.Price
