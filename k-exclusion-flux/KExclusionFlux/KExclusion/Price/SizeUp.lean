/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Cone
public import KExclusionFlux.KExclusion.Price.Ends
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Inside the cone the mean excess is hardly larger than the square root of the time

This is about the mean excess `e n y` alone; no probability is left.  `SharpExcess` lists what is
used: the properties in `MeanExcess`, that the bound for the density `u` is attained up to a
constant times `n ^ (31 / 60)`, that the mean excess is subadditive, and a crude bound.  Then for
all directions in the middle half of the cone the mean excess is at most a constant times
`n ^ (31 / 60)` (`SharpExcess.le_rpow`).

*Proof.*  First, near each of the two ends of the cone there is a place with such a small mean
excess (`SharpExcess.near_end`).  To see it, take the density `u` at the distance `lam` from `p`,
where `lam` is a large constant times `n ^ (-29 / 60)`.  Then go from `0` to a place `y` in the
middle half of the cone in three pieces: the first near the left end of the cone, the second near
the right end, and the third for about a tenth of the time.  The first two can be chosen such that
the third one has again a direction in the middle half.  So the largest mean excess for the time `n`
is at most a constant times `n ^ (31 / 60)` plus the largest one for a tenth of the time.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace KExclusionFlux.KExclusion.Price

/-- What is used about the mean excess for the bound from above. -/
structure SharpExcess (f : ℝ → ℝ) (K p D : ℝ) (e : ℕ → ℤ → ℝ) : Prop
    extends MeanExcess f K p D e where
  sharp : ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 ≤ C ∧ ∀ u, d ≤ u → u ≤ K - d → ∀ (n : ℕ) (x : ℝ), 1 ≤ x →
    (n : ℝ) = x ^ 60 → ∃ y : ℤ, e n y ≤ n * (f u - f p) + (u - p) * y + C * x ^ 31
  add_le : ∀ (m n : ℕ) (y y' : ℤ), e (m + n) (y + y') ≤ e m y + e n y'
  le_abs : ∀ (n : ℕ) (y : ℤ), e n y ≤ D * |(y : ℝ)| + n

variable {f : ℝ → ℝ} {K p D : ℝ} {e : ℕ → ℤ → ℝ}

/-- **Near an end of the cone some place has a small mean excess.**  For `σ = 1` the number `c` is
the left end of the cone, for `σ = -1` the right end. -/
theorem SharpExcess.near_end (he : SharpExcess f K p D e) (hp : p ∈ Ioo 0 K) {σ c : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (h1 : ∀ lam, 0 < lam → p - σ * lam ∈ Icc 0 K → f (p - σ * lam) - f p ≤ lam * (σ * c))
    (h2 : ∀ θ, 0 < θ → ∃ q, 0 < q ∧ p - σ * q ∈ Icc 0 K ∧
      q * (σ * c - θ) ≤ f (p - σ * q) - f p) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (n : ℕ) (x : ℝ), N ≤ n → 1 ≤ x → (n : ℝ) = x ^ 60 →
      ∃ y : ℤ, |(y : ℝ) - c * n| ≤ θ * n ∧ e n y ≤ C * x ^ 31 := by
  obtain ⟨d, hd⟩ : ∃ d, d = min p (K - p) / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact half_pos (lt_min hp.1 (sub_pos.2 hp.2))
  have hd1 : 2 * d ≤ p := by
    have h3 := min_le_left p (K - p)
    linarith
  have hd2 : 2 * d ≤ K - p := by
    have h3 := min_le_right p (K - p)
    linarith
  obtain ⟨C₀, hC₀, hs⟩ := he.sharp d hd0
  obtain ⟨q, hq0, hqI, hq⟩ := h2 (θ / 2) (half_pos hθ)
  obtain ⟨C, hC⟩ : ∃ C, C = C₀ + 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = C / θ := ⟨_, rfl⟩
  have hL0 : 0 < L := by
    rw [hL]
    exact div_pos hC0 hθ
  have hLθ : θ * L = C := by
    rw [hL]
    exact mul_div_cancel₀ C hθ.ne'
  obtain ⟨X, hX⟩ : ∃ X, X = L / d + 4 * L / q := ⟨_, rfl⟩
  have hX1 : L / d ≤ X := by
    have h3 : 0 < 4 * L / q := div_pos (by linarith) hq0
    linarith
  have hX2 : 4 * L / q ≤ X := by
    have h3 : 0 < L / d := div_pos hL0 hd0
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (X ^ 60)
  refine ⟨2 * C, N, by linarith, fun n x hn hx hnx ↦ ?_⟩
  have hx0 : 0 < x := one_pos.trans_le hx
  have hXx : X ≤ x ^ 29 := by
    have h3 : X ≤ x := by
      by_contra h4
      have h5 := pow_le_pow_left₀ hx0.le (not_le.1 h4).le 60
      have h6 : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      rw [← hnx] at h5
      linarith
    exact h3.trans (le_self_pow₀ hx (by norm_num))
  have hx29 : 0 < x ^ 29 := pow_pos hx0 29
  have hx31 : 0 < x ^ 31 := pow_pos hx0 31
  obtain ⟨l, hl⟩ : ∃ l, l = L / x ^ 29 := ⟨_, rfl⟩
  have hl0 : 0 < l := by
    rw [hl]
    exact div_pos hL0 hx29
  have hld : l ≤ d := by
    have h3 := (div_le_iff₀ hd0).1 (hX1.trans hXx)
    rw [hl, div_le_iff₀ hx29]
    linarith
  have hlq : 4 * l ≤ q := by
    have h3 := (div_le_iff₀ hq0).1 (hX2.trans hXx)
    have h4 : l ≤ q / 4 := by
      rw [hl, div_le_iff₀ hx29]
      linarith
    linarith
  have hln : l * n = L * x ^ 31 := by
    have h3 : x ^ 60 = x ^ 29 * x ^ 31 := by rw [← pow_add]
    rw [hnx, h3, ← mul_assoc, hl, div_mul_cancel₀ L hx29.ne']
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  -- the density at the distance `l` from `p`
  have hu : d ≤ p - σ * l ∧ p - σ * l ≤ K - d := by
    rcases hσ with h | h
    · rw [h]
      exact ⟨by linarith, by linarith⟩
    · rw [h]
      exact ⟨by linarith, by linarith⟩
  obtain ⟨y, hy⟩ := hs _ hu.1 hu.2 n x hx hnx
  obtain ⟨s, hs'⟩ : ∃ s, s = n * (σ * c) - σ * (y : ℝ) := ⟨_, rfl⟩
  have h3 : e n y ≤ l * s + C * x ^ 31 := by
    have h4 := mul_le_mul_of_nonneg_left (h1 l hl0 ⟨by linarith, by linarith⟩) hn0
    have h5 : l * s = n * (l * (σ * c)) + (p - σ * l - p) * (y : ℝ) := by
      rw [hs']
      ring
    have h6 : C * x ^ 31 = C₀ * x ^ 31 + x ^ 31 := by
      rw [hC]
      ring
    linarith
  have h4 : 0 ≤ e n y := he.nonneg ⟨hp.1.le, hp.2.le⟩ n y
  have hCn : C * x ^ 31 = l * (θ * n) := by
    calc C * x ^ 31 = θ * (L * x ^ 31) := by rw [← hLθ]; ring
      _ = l * (θ * n) := by rw [← hln]; ring
  have h5 : -(θ * n) ≤ s := by
    have h6 : l * -(θ * n) ≤ l * s := by
      rw [mul_neg]
      linarith
    exact le_of_mul_le_mul_left h6 hl0
  have h6 : s ≤ θ * n := by
    by_contra h7
    have h8 : θ * n < s := not_le.1 h7
    have hs0 : 0 < s := (mul_nonneg hθ.le hn0).trans_lt h8
    have h9 := he.line_le _ hqI n y
    have h10 := mul_le_mul_of_nonneg_left hq hn0
    have h11 : q * (s - θ * n / 2) = n * (q * (σ * c - θ / 2)) + (p - σ * q - p) * (y : ℝ) := by
      rw [hs']
      ring
    have h12 : q * (s / 2) ≤ q * (s - θ * n / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hq0.le
    have h13 : l * s ≤ q / 4 * s := mul_le_mul_of_nonneg_right (by linarith) hs0.le
    have h14 : l * (θ * n) ≤ q / 4 * (θ * n) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hθ.le hn0)
    have h15 : q / 4 * (θ * n) < q / 4 * s := mul_lt_mul_of_pos_left h8 (by linarith)
    linarith
  refine ⟨y, ?_, ?_⟩
  · have h7 : |(y : ℝ) - c * n| = |s| := by
      rcases hσ with h | h
      · rw [hs', h, ← abs_neg]
        congr 1
        ring
      · rw [hs', h]
        congr 1
        ring
    rw [h7]
    exact abs_le.2 ⟨h5, h6⟩
  · have h7 := mul_le_mul_of_nonneg_left h6 hl0.le
    linarith

theorem inner_iff {lo hi : ℝ} {n : ℕ} (hn : 1 ≤ n) (y : ℤ) :
    Inner lo hi (y / n) ↔ |(y : ℝ) - (lo + hi) / 2 * n| ≤ (hi - lo) / 4 * n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : (y : ℝ) / n - (lo + hi) / 2 = ((y : ℝ) - (lo + hi) / 2 * n) / n := by
    rw [sub_div, mul_div_cancel_right₀ _ hn0.ne']
  unfold Inner
  rw [h1, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]

theorem pow_eq_rpow {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (hn : (n : ℝ) = x ^ 60) :
    x ^ 31 = (n : ℝ) ^ (31 / 60 : ℝ) := by
  have h1 : ((60 : ℕ) : ℝ) * (31 / 60) = ((31 : ℕ) : ℝ) := by norm_num
  rw [hn, ← Real.rpow_natCast x 60, ← Real.rpow_mul hx, h1, Real.rpow_natCast]

/-- The power for an eighth of the time is at most half as large. -/
theorem rpow_le_half {r n : ℕ} (h : 8 * r ≤ n) :
    (r : ℝ) ^ (31 / 60 : ℝ) ≤ (n : ℝ) ^ (31 / 60 : ℝ) / 2 := by
  have h1 : (r : ℝ) ≤ n / 8 := by
    have h2 : ((8 * r : ℕ) : ℝ) ≤ n := Nat.cast_le.2 h
    rw [Nat.cast_mul, Nat.cast_ofNat] at h2
    linarith
  have h2 : (2 : ℝ) ≤ 8 ^ (31 / 60 : ℝ) := by
    have h3 : (2 : ℝ) = 8 ^ (1 / 3 : ℝ) := by
      have h4 : (8 : ℝ) = 2 ^ (3 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_mul zero_le_two]
      norm_num
    calc (2 : ℝ) = 8 ^ (1 / 3 : ℝ) := h3
      _ ≤ 8 ^ (31 / 60 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  calc (r : ℝ) ^ (31 / 60 : ℝ) ≤ ((n : ℝ) / 8) ^ (31 / 60 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg r) h1 (by norm_num)
    _ = (n : ℝ) ^ (31 / 60 : ℝ) / 8 ^ (31 / 60 : ℝ) :=
        Real.div_rpow (Nat.cast_nonneg n) (by norm_num) _
    _ ≤ (n : ℝ) ^ (31 / 60 : ℝ) / 2 :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) two_pos h2

/-- **Inside the cone the mean excess is at most a constant times `n ^ (31 / 60)`.** -/
theorem SharpExcess.le_rpow (he : SharpExcess f K p D e) (hf : Shape f K) (hp : p ∈ Ioo 0 K)
    (hD : 0 ≤ D) (hlt : coneLo f p < coneHi f K p) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (y : ℤ), 1 ≤ n →
      Inner (coneLo f p) (coneHi f K p) (y / n) → e n y ≤ B * (n : ℝ) ^ (31 / 60 : ℝ) := by
  obtain ⟨V, hV⟩ : ∃ V, V = (coneLo f p + coneHi f K p) / 2 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = coneHi f K p - coneLo f p := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact sub_pos.2 hlt
  have hlo : coneLo f p = V - δ / 2 := by
    rw [hV, hδ]
    ring
  have hhi : coneHi f K p = V + δ / 2 := by
    rw [hV, hδ]
    ring
  have hθ : 0 < δ / 80 := by linarith
  -- near the left end
  obtain ⟨C₁, N₁, hC₁, h1⟩ := he.near_end hp (σ := 1) (c := coneLo f p) (Or.inl rfl)
    (fun lam hl hI ↦ by
      rw [one_mul] at hI ⊢
      have h2 := leftSlope_le_coneLo hf hp (u := p - lam) ⟨hI.1, by linarith⟩
      unfold leftSlope at h2
      rw [div_le_iff₀ (by linarith)] at h2
      rw [one_mul]
      linarith)
    (fun θ hθ ↦ by
      have h2 : coneLo f p - θ < sSup (leftSlope f p '' Ico 0 p) := sub_lt_self _ hθ
      have hne : (leftSlope f p '' Ico 0 p).Nonempty := ⟨_, 0, ⟨le_rfl, hp.1⟩, rfl⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, h3⟩ := exists_lt_of_lt_csSup hne h2
      refine ⟨p - u, sub_pos.2 hu.2, ?_, ?_⟩
      · rw [one_mul, sub_sub_cancel]
        exact ⟨hu.1, hu.2.le.trans hp.2.le⟩
      · unfold leftSlope at h3
        rw [lt_div_iff₀ (sub_pos.2 hu.2)] at h3
        rw [one_mul, one_mul, sub_sub_cancel]
        linarith) hθ
  -- near the right end
  obtain ⟨C₂, N₂, hC₂, h2⟩ := he.near_end hp (σ := -1) (c := coneHi f K p) (Or.inr rfl)
    (fun lam hl hI ↦ by
      rw [neg_one_mul, sub_neg_eq_add] at hI ⊢
      have h2 := coneHi_le_rightSlope hf hp (u := p + lam) ⟨by linarith, hI.2⟩
      unfold rightSlope at h2
      rw [le_div_iff₀ (by linarith)] at h2
      linarith)
    (fun θ hθ ↦ by
      have h2 : sInf (rightSlope f p '' Ioc p K) < coneHi f K p + θ := lt_add_of_pos_right _ hθ
      have hne : (rightSlope f p '' Ioc p K).Nonempty := ⟨_, K, ⟨hp.2, le_rfl⟩, rfl⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, h3⟩ := exists_lt_of_csInf_lt hne h2
      have h4 : p - -1 * (u - p) = u := by ring
      refine ⟨u - p, sub_pos.2 hu.1, ?_, ?_⟩
      · rw [h4]
        exact ⟨hp.1.le.trans hu.1.le, hu.2⟩
      · unfold rightSlope at h3
        rw [div_lt_iff₀ (sub_pos.2 hu.1)] at h3
        rw [h4]
        linarith) hθ
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = 16 * (N₁ + N₂) + 1000 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * (C₁ + C₂) + (D * (|V| + δ) + 1) * n₀ := ⟨_, rfl⟩
  have hB1 : 0 ≤ (D * (|V| + δ) + 1) * n₀ :=
    mul_nonneg (add_nonneg (mul_nonneg hD (add_nonneg (abs_nonneg V) hδ0.le)) zero_le_one)
      (Nat.cast_nonneg n₀)
  have hB2 : 2 * (C₁ + C₂) ≤ B := by linarith
  have hB0 : 0 ≤ B := by linarith
  refine ⟨B, hB0, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hn hy
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have ht1 : 1 ≤ (n : ℝ) ^ (31 / 60 : ℝ) := Real.one_le_rpow hnR (by norm_num)
  rw [inner_iff hn, ← hV, ← hδ] at hy
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  rcases lt_or_ge n n₀ with h | h
  · -- short times
    have h3 : |(y : ℝ)| ≤ (|V| + δ) * n := by
      have h4 : (y : ℝ) = ((y : ℝ) - V * n) + V * n := by ring
      have h5 := abs_add_le ((y : ℝ) - V * n) (V * n)
      rw [← h4, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h5
      have h6 : 0 ≤ δ * n := mul_nonneg hδ0.le (Nat.cast_nonneg n)
      linarith
    have h4 := he.le_abs n y
    have h5 := mul_le_mul_of_nonneg_left h3 hD
    have h6 : (D * (|V| + δ) + 1) * n ≤ (D * (|V| + δ) + 1) * n₀ :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.2 h.le)
        (add_nonneg (mul_nonneg hD (add_nonneg (abs_nonneg V) hδ0.le)) zero_le_one)
    have h7 : B ≤ B * (n : ℝ) ^ (31 / 60 : ℝ) := le_mul_of_one_le_right hB0 ht1
    linarith
  · -- three pieces
    obtain ⟨r, hr⟩ : ∃ r, r = n / 10 + 1 := ⟨_, rfl⟩
    have hr1 : n ≤ 10 * r := by omega
    have hr2 : 8 * r ≤ n := by omega
    have hr3 : 1 ≤ r := by omega
    have hr1' : (n : ℝ) ≤ 10 * r := by exact_mod_cast hr1
    have hr2' : 8 * (r : ℝ) ≤ n := by exact_mod_cast hr2
    have hn1000 : (1000 : ℝ) ≤ n := by
      have h3 : 1000 ≤ n := by omega
      exact_mod_cast h3
    obtain ⟨W, hW⟩ : ∃ W, W = ((V + δ / 2) * (n - r) - y + r * V) / δ := ⟨_, rfl⟩
    have hW1 : δ * W = (V + δ / 2) * (n - r) - y + r * V := by
      rw [hW]
      exact mul_div_cancel₀ _ hδ0.ne'
    have hW2 : 3 / 16 * n ≤ W := by
      refine le_of_mul_le_mul_left ?_ hδ0
      have h3 := mul_le_mul_of_nonneg_left hr2' hδ0.le
      linarith
    have hW3 : W ≤ n - r - 3 / 16 * n := by
      refine le_of_mul_le_mul_left ?_ hδ0
      have h3 := mul_le_mul_of_nonneg_left hr2' hδ0.le
      linarith
    obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ = ⌊W⌋₊ := ⟨_, rfl⟩
    have hm1 : (m₁ : ℝ) ≤ W := by
      rw [hm₁]
      exact Nat.floor_le (by linarith)
    have hm2 : W < m₁ + 1 := by
      rw [hm₁]
      exact Nat.lt_floor_add_one W
    have hm3 : m₁ + r ≤ n := by
      have h3 : ((m₁ + r : ℕ) : ℝ) ≤ n := by
        rw [Nat.cast_add]
        linarith
      exact_mod_cast h3
    obtain ⟨m₂, hm₂⟩ : ∃ m₂, n = m₁ + m₂ + r := ⟨n - r - m₁, by omega⟩
    have hm4 : (n : ℝ) = m₁ + m₂ + r := by
      rw [hm₂]
      push_cast
      ring
    have hm5 : n ≤ 16 * m₁ := by
      have h3 : (n : ℝ) ≤ ((16 * m₁ : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        linarith
      exact_mod_cast h3
    have hm6 : n ≤ 16 * m₂ := by
      have h3 : (n : ℝ) ≤ ((16 * m₂ : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        linarith
      exact_mod_cast h3
    have hroot : ∀ m : ℕ, 1 ≤ m → ∃ x : ℝ, 1 ≤ x ∧ (m : ℝ) = x ^ 60 := fun m hm ↦
      ⟨(m : ℝ) ^ (((60 : ℕ) : ℝ)⁻¹), Real.one_le_rpow (Nat.one_le_cast.2 hm)
        (inv_nonneg.2 (Nat.cast_nonneg 60)),
        (Real.rpow_inv_natCast_pow (Nat.cast_nonneg m) (by norm_num)).symm⟩
    obtain ⟨x₁, hx₁, hx₁'⟩ := hroot m₁ (by omega)
    obtain ⟨x₂, hx₂, hx₂'⟩ := hroot m₂ (by omega)
    obtain ⟨y₁, hy₁, hy₁'⟩ := h1 m₁ x₁ (by omega) hx₁ hx₁'
    obtain ⟨y₂, hy₂, hy₂'⟩ := h2 m₂ x₂ (by omega) hx₂ hx₂'
    rw [hlo] at hy₁
    rw [hhi] at hy₂
    rw [pow_eq_rpow (zero_le_one.trans hx₁) hx₁'] at hy₁'
    rw [pow_eq_rpow (zero_le_one.trans hx₂) hx₂'] at hy₂'
    have ht : ∀ m : ℕ, m ≤ n → (m : ℝ) ^ (31 / 60 : ℝ) ≤ (n : ℝ) ^ (31 / 60 : ℝ) := fun m hm ↦
      Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.2 hm) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left (ht m₁ (by omega)) hC₁
    have h4 := mul_le_mul_of_nonneg_left (ht m₂ (by omega)) hC₂
    -- the third piece has again a direction in the middle half
    have h5 : Inner (coneLo f p) (coneHi f K p) (((y - y₁ - y₂ : ℤ) : ℝ) / r) := by
      rw [inner_iff hr3, ← hV, ← hδ, Int.cast_sub, Int.cast_sub]
      obtain ⟨h6, h7⟩ := abs_le.1 hy₁
      obtain ⟨h8, h9⟩ := abs_le.1 hy₂
      have h10 : δ * (m₁ : ℝ) ≤ δ * W := mul_le_mul_of_nonneg_left hm1 hδ0.le
      have h11 : δ * W ≤ δ * (m₁ + 1) := mul_le_mul_of_nonneg_left hm2.le hδ0.le
      have h12 : δ * 1000 ≤ δ * n := mul_le_mul_of_nonneg_left hn1000 hδ0.le
      have h13 : δ * n ≤ δ * (10 * r) := mul_le_mul_of_nonneg_left hr1' hδ0.le
      have h14 : δ * n = δ * m₁ + δ * m₂ + δ * r := by
        rw [hm4]
        ring
      have h15 : V * n = V * m₁ + V * m₂ + V * r := by
        rw [hm4]
        ring
      have h16 : 0 ≤ δ * r := mul_nonneg hδ0.le (Nat.cast_nonneg r)
      refine abs_le.2 ⟨?_, ?_⟩
      · linarith
      · linarith
    have h6 := ih r (by omega) (y - y₁ - y₂) hr3 h5
    have h7 := mul_le_mul_of_nonneg_left (rpow_le_half hr2) hB0
    have h8 := he.add_le (m₁ + m₂) r (y₁ + y₂) (y - y₁ - y₂)
    have h9 := he.add_le m₁ m₂ y₁ y₂
    have h10 : y₁ + y₂ + (y - y₁ - y₂) = y := by ring
    rw [h10, ← hm₂] at h8
    have h11 : (C₁ + C₂) * (n : ℝ) ^ (31 / 60 : ℝ) ≤ B / 2 * (n : ℝ) ^ (31 / 60 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans ht1)
    linarith

end KExclusionFlux.KExclusion.Price
