/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.PlaceBound
public import KExclusionFlux.KExclusion.Apart.Sizes

set_option autoImplicit false

/-!
# The place where two families meet is typical

`typicalMeeting`: if two families meet early (`EarlyMeeting`), have few contacts (`FewContacts`),
if prices are close to their means (`TypicalPrices`) and nearly best ways are short
(`NearlyShortWays`), then the place where two families meet first is typical (`TypicalMeeting`).
`blockLaw_meeting_le` is the estimate for one `L`, with all sizes given.

*The numbers.*  Let `x = log L` and `Q = κ * x`.  The box has the size `t`, about `C₀ * Q`.  In the
wide box no clock rings more than `M = J * (Q + 1)` times, where `J` is so large that this holds at
all `L ^ (2 * A + 2)` places and times that matter.  A given box is untypical with the probability
`C * exp (-(c * Q))`, a small power of `L`.  In `R = L ^ r` units of time ways don't go farther than
`Y * R`, where the power `r` is much smaller than `c * κ`.  The number of contacts is at most
`L ^ r * exp (b * h)` with `h` about `3 * M`.  Here `b` is chosen last, so small that this is a
much smaller power of `L` too.  So untypical boxes at a crossing have a small probability.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

/-- A place rings at most a little more than its mean with probability at least one half. -/
theorem half_le_of_tail {g : ℝ} (h : ∀ (z : ℤ) (m n : ℕ) (s : ℝ),
    blockLaw.real {ω | s ≤ heard ω z m n} ≤ Real.exp (g * n - s)) (n k : ℕ) (z : ℤ) :
    1 / 2 ≤ blockLaw.real {ω | heard ω z k n ≤ g * n + 1} := by
  have h1 := h z k n (g * n + 1)
  have h2 : g * n - (g * n + 1) = -1 := by ring
  have h3 : Real.exp (-1) ≤ 1 / 2 := by
    have g1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos g1
  rw [h2] at h1
  have h4 : (1 : ℝ) ≤ blockLaw.real {ω | heard ω z k n ≤ g * n + 1} +
      blockLaw.real {ω | g * n + 1 ≤ heard ω z k n} := by
    have g1 : blockLaw.real (Set.univ : Set Blocks) = 1 := probReal_univ
    exact g1.symm.le.trans ((measureReal_mono (fun ω _ ↦ le_total (heard ω z k n) (g * n + 1))
      (measure_ne_top _ _)).trans (measureReal_union_le _ _))
  linarith

/-- The estimate for one `L`, for given sizes. -/
theorem blockLaw_meeting_le {K : ℕ} {p : ℝ} (hp : 0 < p) (hpK : p < K)
    {A L l N T X X' t R w S : ℕ} {Q δ C₀ M Y g D e e₁ e₂ e₄ : ℝ} (hT : T = L ^ A)
    (hX₁ : X = L ^ (A + 1)) (hX₂ : X' = L ^ (A + 2)) (hL : 1 ≤ L) (hA : 1 ≤ A) (hN : 2 * T ≤ N)
    (hlL : l ≤ L) (hY : 0 ≤ Y) (ht1 : 1 ≤ t) (htR : t ≤ R) (hRL : R ≤ L) (htL : 2 * t + 1 ≤ L)
    (htQ : C₀ * Q ≤ t) (hM : 0 ≤ M) (hw : M + 2 * K * t + 1 ≤ min ((K : ℝ) - p) p * (w - t))
    (hwL : (w : ℝ) ≤ L) (hYS : Y * R ≤ S) (hYl : 2 * (Y * R) < l) (hYL : Y + 2 ≤ L)
    (hgM : g * ((2 * t + 1 : ℕ) : ℝ) + (2 * A + 3) * Real.log L ≤ M) (he : 0 ≤ e) (hD : 0 ≤ D)
    (htail : ∀ (z : ℤ) (m n : ℕ) (s : ℝ),
      blockLaw.real {ω | s ≤ heard ω z m n} ≤ Real.exp (g * n - s))
    (h1 : blockLaw.real {ω | ¬ MeetsAt K p ω l N T} ≤ e₁)
    (h2 : ∀ (k n : ℕ) (q : ℤ), blockLaw.real {ω | ¬ Stays K p ω k R n (Y * R) q} ≤ e₂)
    (h4 : ∀ (n : ℕ) (q : ℤ), blockLaw.real {ω | ¬ Stays K p ω 0 T n (Y * T) q} ≤ e₄)
    (h5 : ∀ (z : ℤ) (s : ℕ), blockLaw.real {ω | ¬ TypicalNear K p ω Q δ C₀ z s} ≤ e)
    (h6 : ∑ k ∈ Finset.range T, ∫⁻ c : ℝ, blockLaw {ω | Contact K p ω l c N
      (M + 1 + M + (g * ((2 * t + 1 : ℕ) : ℝ) + 1)) k} ≤ ENNReal.ofReal D) :
    blockLaw.real {ω | ¬ ∃ s ≤ T, FirstMeetsAt K p ω l N s ∧ C₀ * Q ≤ s ∧
      ∀ z, PassesBy K p ω 0 N s z → PassesBy K p ω l N s z → TypicalNear K p ω Q δ C₀ z s} ≤
        e₁ + (T + 1) * (2 * X + 1) * e₂ +
          (T + 1) * (2 * X' + 1) * (1 / (L : ℝ) ^ (A + (A + 2) + 1)) + 2 * e₄ +
            (2 * S + 1) * (2 * e) * D := by
  have ha : 0 < (K : ℝ) - p := sub_pos.2 hpK
  have hX := ae_exchange ha hp
  have hW := ae_whole (a := (K : ℝ) - p) (b := p) (K := (K : ℤ))
    (by rw [sub_add_cancel, Int.cast_natCast]) ha hp
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have hLT : L ≤ T := by
    rw [hT]
    exact Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 hA) L
  have hXT : (X : ℝ) = T * L := by rw [hX₁, hT, pow_succ, Nat.cast_mul]
  have hXX : (X' : ℝ) = X * L := by rw [hX₂, hX₁, ← Nat.cast_mul, ← pow_succ]
  obtain ⟨c1, c2⟩ := far_places_le hL1 hY (Nat.cast_le.2 hLT)
    (Nat.cast_le.2 hRL) (Nat.cast_le.2 hlL) hwL hYL hXT hXX
  have hRN : T + R ≤ N := by omega
  have htN : T + (2 * t + 1) ≤ N := by omega
  have hn : ((A + (A + 2) + 1 : ℕ) : ℝ) = 2 * A + 3 := by
    push_cast
    ring
  have h3 : ∀ (k : ℕ) (u : ℤ), blockLaw.real {ω | M ≤ heard ω u k (2 * t + 1)} ≤
      1 / (L : ℝ) ^ (A + (A + 2) + 1) := fun k u ↦
    (htail u k (2 * t + 1) M).trans (exp_sub_le_one_div_pow (one_pos.trans_le hL1)
      (by rw [hn]; exact hgM))
  have h7 := blockLaw_cross_untypical_le (l := l) (N := N) (S := S) hp hpK htN htQ hw hM he hD h5
    (fun k z ↦ half_le_of_tail htail (2 * t + 1) k z) h6 hX
  exact blockLaw_not_typical_meeting_le hp hpK hX hW ht1 htR hRN htN htQ hw c1 c2 hYS hYl h1
    (fun k q ↦ h2 k (N - k - R) q) h3 (fun q ↦ h4 (N - 0 - T) q) h7

/-- **The place where two families meet is typical.** -/
theorem typicalMeeting {K : ℕ} {p : ℝ} (hp : 0 < p) (hpK : p < K) (hE : EarlyMeeting K p)
    (hF : FewContacts K p) (hT : TypicalPrices K p) (hS : NearlyShortWays K p) :
    TypicalMeeting K p := by
  obtain ⟨A, hA, hE⟩ := hE
  refine ⟨A, hA, fun ε κ δ C₀ η hε hκ hδ hC₀ hη ↦ ?_⟩
  obtain ⟨c, C, hc, hC, hbad⟩ := hT.typicalNear_compl_le (shape_speed K) ⟨hp.le, hpK.le⟩ hδ hC₀
  obtain ⟨g, hg, htail⟩ := exists_heard_tail
  obtain ⟨Y, hY, hstay⟩ := hS.stays_le hp hpK
  have hd0 : 0 < min ((K : ℝ) - p) p := lt_min (sub_pos.2 hpK) hp
  have hcκ : 0 < c * κ := mul_pos hc hκ
  -- the constants
  obtain ⟨r, hr⟩ : ∃ r, r = min (min (ε / 2) (1 / 2)) (c * κ / 8) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact lt_min (lt_min (half_pos hε) one_half_pos) (div_pos hcκ (by norm_num))
  have hr1 : r ≤ ε / 2 := hr.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : r ≤ 1 / 2 := hr.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr3 : r ≤ c * κ / 8 := hr.le.trans (min_le_right _ _)
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hgC : 0 ≤ g * C₀ := mul_nonneg hg hC₀.le
  have hAκ : 0 < (2 * (A : ℝ) + 3) / κ := div_pos (by linarith) hκ
  obtain ⟨J, hJ⟩ : ∃ J, J = 2 * (g * C₀) + (2 * (A : ℝ) + 3) / κ + 5 * g + 1 := ⟨_, rfl⟩
  have hJ0 : 0 < J := by linarith
  have hJg : 5 * g ≤ J := by linarith
  have hJκ : 2 * (g * C₀) * κ + (2 * A + 3) ≤ J * κ := by
    have g1 : (2 * (A : ℝ) + 3) / κ * κ = 2 * A + 3 := div_mul_cancel₀ _ hκ.ne'
    have g2 : 0 ≤ (5 * g + 1) * κ := mul_nonneg (by linarith) hκ.le
    rw [hJ, add_mul, add_mul, add_mul, g1]
    linarith
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = 3 * (J * κ) + 1 := ⟨_, rfl⟩
  have hB₀0 : 0 < B₀ := by
    have g1 := mul_pos hJ0 hκ
    linarith
  obtain ⟨b, hb⟩ : ∃ b, b = c * κ / 8 / B₀ := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hb]
    exact div_pos (div_pos hcκ (by norm_num)) hB₀0
  have hbB : b * B₀ = c * κ / 8 := by
    rw [hb]
    exact div_mul_cancel₀ _ hB₀0.ne'
  obtain ⟨F, h₁, hfew⟩ := hF A b r B₀ hb0 hr0
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌈((A + (A + 1) + 1 : ℕ) : ℝ) / r⌉₊ := ⟨_, rfl⟩
  have har : ((A + (A + 1) + 1 : ℕ) : ℝ) ≤ r * a := by
    rw [ha]
    exact (div_le_iff₀' hr0).1 (Nat.le_ceil _)
  obtain ⟨C₂, hC₂⟩ := hstay a
  obtain ⟨C₄, hC₄⟩ := hstay 1
  -- all large `L`
  filter_upwards [hE (η / 2) (half_pos hη), hfew, eventually_ge_atTop 1,
    eventually_sizes (Nat.cast_nonneg K) hd0 hC₀ hκ hg hY.le hr0 (hr2.trans one_half_lt_one.le)
      hJ0 hJg hJκ h₁, eventually_log_le 0 (Y + 2) one_pos, eventually_log_le 0 (4 * Y + 1) hr0,
    eventually_log_le 0 ((6 * |C₂| + 6 + 2 * |C₄|) / (η / 4)) one_pos,
    eventually_log_le 0 ((4 * Y + 3) * (2 * C) * |F| / (η / 4)) (half_pos hcκ)]
    with L e0 e1 e2 e3 e5 e6 e7 e8
  rw [zero_mul, zero_add] at e5 e6 e7 e8
  rw [Real.rpow_one] at e5 e7
  intro l hlε hlL N hN
  obtain ⟨t, R, w, S, M, ⟨ht1, htR, hRL, htL⟩, ⟨htQ, hM, hw, hwL⟩, ⟨hR1, hR2, hS1, hS2⟩, hgM, hhB,
    hh1⟩ := e3
  rw [← hB₀] at hhB
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 e2
  have hL0 : (0 : ℝ) < L := one_pos.trans_le hL1
  have hLT : L ≤ L ^ A := Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 hA) L
  have hLr1 : 1 ≤ (L : ℝ) ^ r := Real.one_le_rpow hL1 hr0.le
  have hLr2 : (L : ℝ) ^ r * (L : ℝ) ^ r ≤ (L : ℝ) ^ ε := by
    rw [← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hκx : 0 ≤ κ * Real.log L := mul_nonneg hκ.le (Real.log_nonneg hL1)
  have n2 : ∀ (k n : ℕ) (q : ℤ), blockLaw.real {ω | ¬ Stays K p ω k R n (Y * R) q} ≤
      |C₂| / (L : ℝ) ^ (A + (A + 1) + 1) := fun k n q ↦
    (hC₂ R n k q (ht1.trans htR)).trans
      (div_le_abs_div (pow_pos hL0 _) (pow_le_pow_of_rpow_le hL1 hR1 har))
  have n4 : ∀ (n : ℕ) (q : ℤ), blockLaw.real {ω | ¬ Stays K p ω 0 (L ^ A) n
      (Y * ((L ^ A : ℕ) : ℝ)) q} ≤ |C₄| / L := by
    intro n q
    have g1 := hC₄ (L ^ A) n 0 q (e2.trans hLT)
    rw [pow_one] at g1
    exact g1.trans (div_le_abs_div hL0 (Nat.cast_le.2 hLT))
  have n6 := (e1 l hlL N hN _ hh1 hhB).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self F)
      (zero_le_one.trans hLr1)) (Real.exp_pos _).le))
  have main := blockLaw_meeting_le hp hpK rfl rfl rfl e2 hA hN hlL hY.le ht1 htR hRL htL htQ hM hw
    hwL hS1 (two_mul_lt_of_le hY.le hR2 hLr1 e6 hLr2 hlε) e5 hgM
    (mul_nonneg hC (Real.exp_pos _).le) (mul_nonneg (mul_nonneg (abs_nonneg F)
      (zero_le_one.trans hLr1)) (Real.exp_pos _).le) htail (e0 l hlL N hN) n2 n4
    (fun z s ↦ hbad (κ * Real.log L) hκx z s) n6
  exact main.trans (error_sum_le hL1 (Nat.cast_pow L A) (Nat.cast_pow L (A + 1))
    (Nat.cast_pow L (A + 2)) hcκ hY.le hC hη hr3 hr0.le hR2 hS2 hb0.le hhB hbB rfl e7 e8)

end KExclusionFlux.KExclusion.Price
