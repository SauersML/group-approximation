/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Noise
public import KExclusionFlux.KExclusion.Rough
public import KExclusionFlux.KExclusion.SpeedUpper
public import KExclusionFlux.KExclusion.Strip
public import KExclusionFlux.KExclusion.Sums

/-!
# First round: if the speed is hardly bent, the heights fluctuate less

Let the speed be hardly bent at `u`: twice its value at `u` is at most the sum of the values at
`u - e` and `u + e`, plus `1 / x ^ 60`.  Then the height at the time `x ^ 60` deviates from its mean
by about `x ^ 16` only, instead of `x ^ 30`: the second moment is at most `C / e ^ 76 * x ^ 32` and
the fourth one at most `C / e ^ 76 * x ^ 64`, where `C` does not depend on `e`
(`exists_moments_le`).

*Proof.*  Observe two places `z` and `z + k`, where `k` is a large multiple of `x ^ 32`.  The mean
rise is close to the speed times the time (`exists_lineMean_le`), so the characteristic lines are
determined up to about `x ^ 31` (`bend`), which is less than `k`.  So a ring that matters for the
height at one of the two places hardly ever matters for the other one, and the sum over the bonds of
the square root of the smaller mean influence is tiny (`sum_sqrt_min_le`).  So the two heights are
nearly uncorrelated, and a moment of one of them is at most a constant times the same moment of
their difference, which is about a power of `√k`.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Nat Topology

namespace KExclusionFlux.KExclusion

open Growth Growth.Rings

variable {K u e T : ℝ} {s : Finset ℤ}

/-- A bound with the power 152 gives one for the square root with the power 76. -/
theorem sqrt_mul_pow_le {p ρ A : ℝ} (hp : 0 ≤ p) (he : 0 < e) (hA : 0 ≤ A)
    (h : p * (e * ρ / 4) ^ 152 ≤ A ^ 2) : √p * ρ ^ 76 ≤ A * (4 / e) ^ 76 := by
  have h1 : √p * (e * ρ / 4) ^ 76 ≤ A := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ hA)
    have h2 : (√p * (e * ρ / 4) ^ 76) ^ 2 = √p ^ 2 * (e * ρ / 4) ^ 152 := by ring
    rw [h2, Real.sq_sqrt hp]
    exact h
  have h2 : e * ρ / 4 * (4 / e) = ρ := by
    have h3 : e * ρ / 4 * (4 / e) = ρ * (e / e) := by ring
    rw [h3, div_self he.ne', mul_one]
  calc √p * ρ ^ 76 = √p * (e * ρ / 4) ^ 76 * (4 / e) ^ 76 := by
        rw [mul_assoc, ← mul_pow, h2]
    _ ≤ A * (4 / e) ^ 76 := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- The number in the bound for the moments of the order 152. -/
noncomputable def bigFactor : ℝ :=
  4 ^ 76 * √(4 * (2 * Real.exp 1 * (152 ! : ℝ)))

theorem bigFactor_nonneg : 0 ≤ bigFactor := by
  unfold bigFactor
  positivity

theorem bigFactor_sq : (bigFactor * √T ^ 76) ^ 2 =
    4 ^ 152 * (4 * (2 * Real.exp 1 * (152 ! : ℝ) * √T ^ 152)) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * Real.exp 1 * (152 ! : ℝ) := ⟨_, rfl⟩
  have hc0 : 0 ≤ 4 * c := by
    rw [hc]
    positivity
  unfold bigFactor
  rw [← hc]
  have h1 : (4 ^ 76 * √(4 * c) * √T ^ 76) ^ 2 = 4 ^ 152 * (√(4 * c) ^ 2 * √T ^ 152) := by ring
  rw [h1, Real.sq_sqrt hc0]
  ring

/-- **A ring matters for one of two distant heights only.** -/
theorem sum_sqrt_min_le {q : ℝ} {Z k : ℕ} {z : ℤ} (h0 : 0 ≤ u - e) (h1 : u + e ≤ K) (he : 0 < e)
    (hT : 1 ≤ T) (g : Good K s T Z u) (g₁ : Good K s T Z (u - e)) (g₂ : Good K s T Z (u + e))
    (hz : |(z : ℝ)| + k + 6 * T / e ≤ Z) (hb : bend K u e T ≤ k / 4) (hk : 4 ≤ (k : ℝ))
    (hek : 32 ≤ e * k) (hq : q ∈ Set.Icc 0 T) :
    ∑ y ∈ s, √(min (meanInfluence K s q (T - q) y z (line u))
      (meanInfluence K s q (T - q) y (z + k) (line u))) ≤
        4 * (bigFactor * √T ^ 76 * (4 / e) ^ 76) / (k / 4 : ℝ) ^ (74 + 1) := by
  have hu0 : 0 ≤ u := by linarith
  have hu : u ≤ K := by linarith
  have hK : 0 ≤ K := hu0.trans hu
  have hh := admissible_line hu0 hu
  have hr : 0 ≤ T - q := sub_nonneg.2 hq.2
  have hT0 : 0 ≤ T := hq.1.trans hq.2
  have hA : 0 ≤ bigFactor * √T ^ 76 := mul_nonneg bigFactor_nonneg (by positivity)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = lag K u e T - lag K u e q := ⟨_, rfl⟩
  -- the bound for one place
  have h2 : ∀ z' : ℤ, |(z' : ℝ)| + 6 * T / e ≤ Z → ∀ y ∈ s, ∀ ρ : ℝ, (k : ℝ) / 4 ≤ ρ →
      (ρ ≤ y - z' - θ ∨ ρ ≤ -(y - z' - θ) - bend K u e T) →
        √(meanInfluence K s q (T - q) y z' (line u)) * ρ ^ 76 ≤
          bigFactor * √T ^ 76 * (4 / e) ^ 76 := by
    intro z' hz' y hy ρ hρ hside
    refine sqrt_mul_pow_le (meanInfluence_mem hh hK hq.1 hr hy z').1 he hA ?_
    rw [bigFactor_sq]
    rw [hθ] at hside
    have h3 : 8 ≤ e * ρ := by
      have h4 := mul_le_mul_of_nonneg_left hρ he.le
      linarith
    refine meanInfluence_line_mul_pow_le h0 h1 he hq g g₁ g₂ hz' hy h3 hside 152 fun v hv ↦ ?_
    have h4 : Admissible K (line v) := by
      rcases hv with rfl | rfl | rfl
      · exact hh
      · exact admissible_line h0 (by linarith)
      · exact admissible_line (by linarith) h1
    exact ⟨semi_abs_height_pow_le h4 hK s z' hT0 le_rfl hT 152,
      semi_abs_height_pow_le h4 hK s y hq.1 hq.2 hT 152⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hz1 : |(z : ℝ)| + 6 * T / e ≤ Z := by linarith
  have hz2 : |((z + k : ℤ) : ℝ)| + 6 * T / e ≤ Z := by
    have h3 := abs_add_le (z : ℝ) k
    rw [abs_of_nonneg hk0] at h3
    push_cast
    linarith
  refine sum_le_of_two_sides (θ := z + θ) (θ' := z + k + θ - bend K u e T) (by linarith)
    (mul_nonneg hA (by positivity)) 74 fun y hy ↦ ?_
  rcases le_or_gt ((k : ℝ) / 2) (y - (z + θ)) with h3 | h3
  · left
    have h4 : (k : ℝ) / 4 ≤ y - (z + θ) := by linarith
    have h6 : (0 : ℝ) ≤ y - (z + θ) := by linarith
    have h5 := h2 z hz1 y hy _ h4 (Or.inl (by linarith))
    exact ⟨h4, (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (min_le_left _ _))
      (pow_nonneg h6 _)).trans h5⟩
  · right
    have h4 : (k : ℝ) / 4 ≤ z + k + θ - bend K u e T - y := by linarith
    have h6 : (0 : ℝ) ≤ z + k + θ - bend K u e T - y := by linarith
    have h5 := h2 (z + k) hz2 y hy _ h4 (Or.inr (by
      push_cast
      linarith))
    exact ⟨h4, (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (min_le_right _ _))
      (pow_nonneg h6 _)).trans h5⟩

/-- The two moments at the time `x ^ 60`, in one box. -/
theorem moments_le_of_rough {x C A : ℝ} {Z k : ℕ} {z : ℤ} (h0 : 0 ≤ u - e) (h1 : u + e ≤ K)
    (he : 0 < e) (hx : 1 ≤ x) (hC : 0 ≤ C) (g : Good K s (x ^ 60) Z u)
    (g₁ : Good K s (x ^ 60) Z (u - e)) (g₂ : Good K s (x ^ 60) Z (u + e))
    (gr : Rough K s (x ^ 60) Z u C) (hz : |(z : ℝ)| + k + 6 * x ^ 60 / e ≤ Z)
    (hb : bend K u e (x ^ 60) ≤ k / 4) (hk : 4 * x ^ 32 ≤ k) (hkA : k ≤ A * x ^ 32)
    (hek : 32 ≤ e * k) :
    moment K s 2 (x ^ 60) z (line u) ≤
        (C * A + 8 * (bigFactor * (4 / e) ^ 76)) * x ^ 32 ∧
      moment K s 4 (x ^ 60) z (line u) ≤
        (16 * (C * A ^ 2) + 1680 * (bigFactor * (4 / e) ^ 76)) * x ^ 64 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hu0 : 0 ≤ u := by linarith
  have hu : u ≤ K := by linarith
  have hK : 0 ≤ K := hu0.trans hu
  have hh := admissible_line hu0 hu
  have hT : 1 ≤ x ^ 60 := one_le_pow₀ hx
  have hT0 : 0 ≤ x ^ 60 := zero_le_one.trans hT
  have hTT : x ^ 60 ∈ Set.Icc 0 (x ^ 60) := ⟨hT0, le_rfl⟩
  have hx32 : 1 ≤ x ^ 32 := one_le_pow₀ hx
  have hx64 : 1 ≤ x ^ 64 := one_le_pow₀ hx
  have hk4 : 4 ≤ (k : ℝ) := by linarith
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hk1 : 1 ≤ k := by
    have h2 : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast h2
  have hZ : |z| ≤ (Z : ℤ) ∧ k ≤ Z := by
    have h2 : 0 ≤ 6 * x ^ 60 / e := by positivity
    have h3 := abs_nonneg (z : ℝ)
    constructor
    · have h4 : |(z : ℝ)| ≤ (Z : ℝ) := by linarith
      exact_mod_cast h4
    · have h4 : (k : ℝ) ≤ (Z : ℝ) := by linarith
      exact_mod_cast h4
  obtain ⟨B, hB⟩ : ∃ B, B = bigFactor * (4 / e) ^ 76 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg bigFactor_nonneg (by positivity)
  -- the sum of the square roots
  have h2 : ∀ q ∈ Set.Icc 0 (x ^ 60), ∑ y ∈ s, √(min
      (meanInfluence K s q (x ^ 60 - q) y z (line u))
      (meanInfluence K s q (x ^ 60 - q) y (z + k) (line u))) ≤ 4 * B / x ^ 120 := by
    intro q hq
    refine (sum_sqrt_min_le h0 h1 he hT g g₁ g₂ hz hb hk4 hek hq).trans ?_
    rw [sqrt_pow_sixty hx0.le]
    have h3 : (x ^ 32) ^ (74 + 1) ≤ ((k : ℝ) / 4) ^ (74 + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h4 : 0 ≤ 4 * (bigFactor * (x ^ 30) ^ 76 * (4 / e) ^ 76) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg bigFactor_nonneg (by positivity))
        (by positivity))
    refine (div_le_div_of_nonneg_left h4 (by positivity) h3).trans (le_of_eq ?_)
    rw [div_eq_div_iff (by positivity) (by positivity), hB]
    ring
  have hTc : x ^ 60 * x ^ 60 * (4 * B / x ^ 120) = 4 * B := by
    have h3 : x ^ 60 * x ^ 60 * (4 * B / x ^ 120) = 4 * B / x ^ 120 * x ^ 120 := by ring
    rw [h3, div_mul_cancel₀ _ (pow_pos hx0 120).ne']
  have hc0 : 0 ≤ 4 * B / x ^ 120 := by positivity
  have hTc' : x ^ 60 * (4 * B / x ^ 120) ≤ 4 * B := by
    have h3 := mul_le_mul_of_nonneg_right hT (mul_nonneg hT0 hc0)
    rw [one_mul, ← mul_assoc, hTc] at h3
    exact h3
  have h3 := gr (x ^ 60) hTT z hZ.1 k hk1 hZ.2
  have hB1 : B ≤ B * x ^ 32 := le_mul_of_one_le_right hB0 hx32
  have hB2 : B ≤ B * x ^ 64 := le_mul_of_one_le_right hB0 hx64
  rw [← hB]
  constructor
  · have h4 := moment_two_le hh hK hT0 h2 (u * k)
    have h5 : C * k ≤ C * A * x ^ 32 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hkA hC
    have h6 : 2 * x ^ 60 * (4 * B / x ^ 120) = 2 * (x ^ 60 * (4 * B / x ^ 120)) := by ring
    have h7 : (C * A + 8 * B) * x ^ 32 = C * A * x ^ 32 + 8 * (B * x ^ 32) := by ring
    rw [h6] at h4
    rw [h7]
    linarith [h3.1]
  · have h4 := moment_four_le hh hK hT0 le_rfl hT h2 (u * k)
    have h5 : C * (k : ℝ) ^ 2 ≤ C * A ^ 2 * x ^ 64 := by
      have h8 : C * A ^ 2 * x ^ 64 = C * (A * x ^ 32) ^ 2 := by ring
      rw [h8]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0 hkA 2) hC
    have h6 : 420 * x ^ 60 * x ^ 60 * (4 * B / x ^ 120) =
        420 * (x ^ 60 * x ^ 60 * (4 * B / x ^ 120)) := by ring
    have h7 : (16 * (C * A ^ 2) + 1680 * B) * x ^ 64 =
        16 * (C * A ^ 2 * x ^ 64) + 1680 * (B * x ^ 64) := by ring
    rw [h6, hTc] at h4
    rw [h7]
    linarith [h3.2]

theorem exists_root {t : ℝ} (ht : 1 ≤ t) : ∃ x : ℝ, 1 ≤ x ∧ x ^ 60 = t := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have h1 : (t ^ (((60 : ℕ) : ℝ)⁻¹)) ^ 60 = t := Real.rpow_inv_natCast_pow ht0 (by norm_num)
  refine ⟨_, ?_, h1⟩
  exact Real.one_le_rpow ht (by positivity)

/-- All constants of the first round together are at most a constant times `q ^ 76`, `q = 1 / e`. -/
theorem constant_le {C₁ C₂ b q : ℝ} (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (hq : 1 ≤ q) :
    C₂ * (2 * (4 + 8 * C₁ * q + 32 * q)) + 8 * (b * q ^ 76) +
        (16 * (C₂ * (2 * (4 + 8 * C₁ * q + 32 * q)) ^ 2) + 1680 * (b * q ^ 76)) + 144 ≤
      (C₂ * (2 * (36 + 8 * C₁)) + 16 * (C₂ * (2 * (36 + 8 * C₁)) ^ 2) + 1688 * b + 144) *
        q ^ 76 := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have e1 : 1 ≤ q ^ 76 := one_le_pow₀ hq
  have e2 : q ≤ q ^ 76 := le_self_pow₀ hq (by norm_num)
  have e3 : q ^ 2 ≤ q ^ 76 := pow_le_pow_right₀ hq (by norm_num)
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * (4 + 8 * C₁ * q + 32 * q) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * (36 + 8 * C₁) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q ^ 76 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    positivity
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  have h3 : M ≤ A * q := by
    rw [hM, hA]
    linarith
  have h4 : M ^ 2 ≤ A ^ 2 * q ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hM0 h3 2
  rw [← hM, ← hA, ← hQ]
  rw [← hQ] at e1 e2 e3
  have h5 := mul_le_mul_of_nonneg_left h3 h2
  have h6 := mul_le_mul_of_nonneg_left h4 h2
  have h7 := mul_le_mul_of_nonneg_left e2 (mul_nonneg h2 hA0)
  have h8 := mul_le_mul_of_nonneg_left e3 (mul_nonneg h2 (sq_nonneg A))
  linarith

/-- **First round.**  If the speed is hardly bent at `u`, then in every large box and up to the time
`x ^ 60` the second moments of the heights are at most `C / e ^ 76 * x ^ 32`, and the fourth ones at
most `C / e ^ 76 * x ^ 64`. -/
theorem exists_moments_le (K : ℕ) {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ e, 0 < e → e ≤ 1 → ∀ u, d ≤ u - e → u + e ≤ K - d → ∀ x : ℝ, 1 ≤ x →
      x ^ 60 * (2 * speed K u - speed K (u - e) - speed K (u + e)) ≤ 1 → ∀ Y : ℕ,
        ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc 0 (x ^ 60), ∀ z : ℤ, |z| ≤ Y →
          moment K (wide n) 2 t z (line u) ≤ C / e ^ 76 * x ^ 32 ∧
            moment K (wide n) 4 t z (line u) ≤ C / e ^ 76 * x ^ 64 := by
  obtain ⟨C₀, hC₀, hs⟩ := exists_lineMean_le (K := (K : ℝ)) hd
  obtain ⟨C₂, hC₂, hr⟩ := exists_eventually_rough K
  obtain ⟨C₁, hC₁e⟩ : ∃ C₁, C₁ = C₀ + 1 := ⟨_, rfl⟩
  have hC₁ : 0 ≤ C₁ := by
    rw [hC₁e]
    linarith
  obtain ⟨b, hbe⟩ : ∃ b, b = bigFactor * 4 ^ 76 := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    rw [hbe]
    exact mul_nonneg bigFactor_nonneg (by positivity)
  obtain ⟨C, hC⟩ : ∃ C, C = C₂ * (2 * (36 + 8 * C₁)) + 16 * (C₂ * (2 * (36 + 8 * C₁)) ^ 2) +
      1688 * b + 144 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    positivity
  refine ⟨C, hC0, fun e he he1 u h1 h2 x hx hu Y ↦ ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 4 + 8 * C₁ / e + 32 / e := ⟨_, rfl⟩
  have hA1 : 0 ≤ 8 * C₁ / e := by positivity
  have hA2 : 0 ≤ 32 / e := by positivity
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨B, hB⟩ : ∃ B, B = bigFactor * (4 / e) ^ 76 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg bigFactor_nonneg (by positivity)
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = C₂ * (2 * A) + 8 * B := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = 16 * (C₂ * (2 * A) ^ 2) + 1680 * B := ⟨_, rfl⟩
  have hM₁0 : 0 ≤ M₁ := by
    rw [hM₁]
    positivity
  have hM₂0 : 0 ≤ M₂ := by
    rw [hM₂]
    positivity
  -- the constant, as a power of `1 / e`
  have hconst : M₁ + M₂ + 144 ≤ C / e ^ 76 := by
    have h3 := constant_le (b := b) hC₁ hC₂ ((one_le_inv₀ he).2 he1)
    have h4 : A = 4 + 8 * C₁ * e⁻¹ + 32 * e⁻¹ := by rw [hA, div_eq_mul_inv, div_eq_mul_inv]
    have h5 : B = b * e⁻¹ ^ 76 := by rw [hB, hbe, div_eq_mul_inv, mul_pow, mul_assoc]
    rw [← h4, ← h5, ← hC] at h3
    rw [hM₁, hM₂, div_eq_mul_inv, ← inv_pow]
    exact h3
  suffices key : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc 0 (x ^ 60), ∀ z : ℤ, |z| ≤ Y →
      moment K (wide n) 2 t z (line u) ≤ (M₁ + M₂ + 144) * x ^ 32 ∧
        moment K (wide n) 4 t z (line u) ≤ (M₁ + M₂ + 144) * x ^ 64 by
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    filter_upwards [key] with n hn t ht z hz
    obtain ⟨h3, h4⟩ := hn t ht z hz
    exact ⟨h3.trans (mul_le_mul_of_nonneg_right hconst (pow_nonneg hx0 32)),
      h4.trans (mul_le_mul_of_nonneg_right hconst (pow_nonneg hx0 64))⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hu1 : 0 ≤ u - e := hd.le.trans h1
  have hu2 : u + e ≤ K := by linarith
  have hu0 : 0 ≤ u := by linarith
  have huK : u ≤ K := by linarith
  have hK : (0 : ℝ) ≤ K := hu0.trans huK
  have hh := admissible_line hu0 huK
  obtain ⟨Z, hZ⟩ := exists_nat_ge (Y + 2 * A * x ^ 32 + 6 * x ^ 60 / e)
  filter_upwards [eventually_good hu0 huK (x ^ 60) Z,
    eventually_good hu1 (by linarith : u - e ≤ K) (x ^ 60) Z,
    eventually_good (by linarith : 0 ≤ u + e) hu2 (x ^ 60) Z,
    hr u hu0 huK (x ^ 60) Z] with n g g₁ g₂ gr t ht z hz
  have hx32 : 1 ≤ x ^ 32 := one_le_pow₀ hx
  have hx64 : 1 ≤ x ^ 64 := one_le_pow₀ hx
  have e1 : (M₁ + M₂ + 144) * x ^ 32 = M₁ * x ^ 32 + (M₂ + 144) * x ^ 32 := by ring
  have e2 : (M₁ + M₂ + 144) * x ^ 64 = M₂ * x ^ 64 + (M₁ + 144) * x ^ 64 := by ring
  rcases lt_or_ge t 1 with ht1 | ht1
  · -- short times
    have h3 := semi_abs_height_pow_le hh hK (wide n) z ht.1 ht1.le le_rfl 2
    have h4 := moment_four_le_sq hh hK (wide n) z ht.1 ht1.le le_rfl
    have h5 : 2 * Real.exp 1 * (2 ! : ℝ) * √1 ^ 2 ≤ 12 := by
      have h6 : ((2 ! : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [h6, Real.sqrt_one]
      linarith [Real.exp_one_lt_three]
    have h6 : 144 ≤ (M₂ + 144) * x ^ 32 := by
      have h7 := mul_le_mul_of_nonneg_left hx32 (by linarith : 0 ≤ M₂ + 144)
      linarith
    have h7 : 144 ≤ (M₁ + 144) * x ^ 64 := by
      have h8 := mul_le_mul_of_nonneg_left hx64 (by linarith : 0 ≤ M₁ + 144)
      linarith
    have h8 := mul_nonneg hM₁0 (zero_le_one.trans hx32)
    have h9 := mul_nonneg hM₂0 (zero_le_one.trans hx64)
    rw [e1, e2]
    refine ⟨(h3.trans h5).trans (by linarith), h4.trans ?_⟩
    rw [one_pow]
    linarith
  · -- the time is `w ^ 60`
    obtain ⟨w, hw, rfl⟩ := exists_root ht1
    have hw0 : 0 < w := zero_lt_one.trans_le hw
    have hwx : w ≤ x := (pow_le_pow_iff_left₀ hw0.le hx0.le (by norm_num)).1 ht.2
    have hw32 : 1 ≤ w ^ 32 := one_le_pow₀ hw
    have hw32x : w ^ 32 ≤ x ^ 32 := pow_le_pow_left₀ hw0.le hwx 32
    have hw64x : w ^ 64 ≤ x ^ 64 := pow_le_pow_left₀ hw0.le hwx 64
    have hw31 : w ^ 31 ≤ w ^ 32 := pow_le_pow_right₀ hw (by norm_num)
    have hwT : 0 ≤ w ^ 60 := ht.1
    -- the distance of the second place
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈A * w ^ 32⌉₊ := ⟨_, rfl⟩
    have hk1 : A * w ^ 32 ≤ k := by
      rw [hk]
      exact Nat.le_ceil _
    have hk2 : (k : ℝ) ≤ 2 * A * w ^ 32 := by
      have h3 : (k : ℝ) ≤ A * w ^ 32 + 1 := by
        rw [hk]
        exact (Nat.ceil_lt_add_one (by positivity)).le
      have h4 := mul_le_mul_of_nonneg_left hw32 hA0
      linarith
    have hAw : A * w ^ 32 = 4 * w ^ 32 + 8 * C₁ / e * w ^ 32 + 32 / e * w ^ 32 := by
      rw [hA]
      ring
    have hw1 := mul_nonneg hA1 (zero_le_one.trans hw32)
    have hw2 := mul_nonneg hA2 (zero_le_one.trans hw32)
    have hk4 : 4 * w ^ 32 ≤ k := by linarith
    have hek : 32 ≤ e * k := by
      have h3 : 32 / e ≤ k := by
        have h4 := mul_le_mul_of_nonneg_left hw32 hA2
        linarith
      rw [div_le_iff₀ he] at h3
      linarith
    -- the characteristic lines are determined well enough
    have hb : bend K u e (w ^ 60) ≤ k / 4 := by
      have h3 := hs u (by linarith) (by linarith) w hw
      have h4 := mul_speed_le hu1 (by linarith : u - e ≤ K) hwT
      have h5 := mul_speed_le (by linarith : 0 ≤ u + e) hu2 hwT
      have h6 : w ^ 60 * (2 * speed K u - speed K (u - e) - speed K (u + e)) ≤ 1 := by
        rcases le_total 0 (2 * speed K u - speed K (u - e) - speed K (u + e)) with h | h
        · exact (mul_le_mul_of_nonneg_right ht.2 h).trans hu
        · have h7 := mul_nonneg hwT (neg_nonneg.2 h)
          rw [mul_neg] at h7
          linarith
      have h7 : 2 * lineMean K (w ^ 60) u - lineMean K (w ^ 60) (u - e) -
          lineMean K (w ^ 60) (u + e) ≤ 2 * C₁ * w ^ 32 := by
        have h8 := mul_le_mul_of_nonneg_left hw31 hC₀
        have h9 : w ^ 60 * (2 * speed K u - speed K (u - e) - speed K (u + e)) =
          2 * (w ^ 60 * speed K u) - w ^ 60 * speed K (u - e) - w ^ 60 * speed K (u + e) := by ring
        rw [h9] at h6
        rw [hC₁e]
        linarith
      have h8 := div_le_div_of_nonneg_right h7 he.le
      have h9 : 2 * C₁ * w ^ 32 / e = 8 * C₁ / e * w ^ 32 / 4 := by ring
      unfold bend
      rw [h9] at h8
      linarith
    have hzZ : |(z : ℝ)| + k + 6 * w ^ 60 / e ≤ Z := by
      have h3 : |(z : ℝ)| ≤ (Y : ℝ) := by exact_mod_cast hz
      have h4 : 2 * A * w ^ 32 ≤ 2 * A * x ^ 32 :=
        mul_le_mul_of_nonneg_left hw32x (by linarith)
      have h5 : 6 * w ^ 60 / e ≤ 6 * x ^ 60 / e :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by norm_num)) he.le
      linarith
    have h3 := moments_le_of_rough hu1 hu2 he hw hC₂ (g.of_le ht.2) (g₁.of_le ht.2)
      (g₂.of_le ht.2) (fun t' ht' ↦ gr t' ⟨ht'.1, ht'.2.trans ht.2⟩) hzZ hb hk4 hk2 hek
    rw [← hB, ← hM₁, ← hM₂] at h3
    have h4 := mul_le_mul_of_nonneg_left hw32x hM₁0
    have h5 := mul_le_mul_of_nonneg_left hw64x hM₂0
    have h6 : 0 ≤ (M₂ + 144) * x ^ 32 := by positivity
    have h7 : 0 ≤ (M₁ + 144) * x ^ 64 := by positivity
    rw [e1, e2]
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

end KExclusionFlux.KExclusion
