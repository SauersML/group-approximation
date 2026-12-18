/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Rate
public import KExclusionFlux.KExclusion.Price.SlowChannel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A small saving is cheap

`typical a b n y` is what the best way from `0` to `y` in the time `n` costs in the long run, and
`rate a b n y s` is the exponential rate of the probability that it costs less than `s`.  To save
`x * n` for a small `x` costs a probability of the order `exp (-rate)`.  The question is how the
rate compares with the saving.

`rate_saving_le`: let `[lo, hi]` be an interval of directions inside `[-1, 1]`.  For all `β > 0` and
`ε > 0` there is an `x₀ > 0` such that for all times `n`, all places `y` with
`(lo + ε) * n ≤ y ≤ (hi - ε) * n` and all `x ≤ x₀`

`rate a b n y (typical a b n y - x * n) ≤ β * (x * n)`.

So the rate of a small saving is small compared with the saving itself.  Two properties of `typical`
are used, `Roomy` and `Smooth`.  The first one says that rings matter, and the second one that the
typical price for each unit of time is a differentiable function of the direction, uniformly.  Both
are true for directions in the cone at a corner of the flux (`HeightsArePrices.roomy` and
`Level.smooth` in `KExclusion/Price/Inside`), as the typical price is linear there.

*Proof.*
* Take a nearly best way at the time `n`.  By `exists_good_channel` it can be assumed to stay in a
  channel, at the price of a factor that is exponential in the number of blocks only.  By
  `blockLaw_channel_sq_le` each narrow block gets `q` more units of time, for about the same price
  in probability.  So for the longer time the same total price is a saving of at least
  `q * r` for each narrow block, while the rate is only about `log q` for each block
  (`exists_cheap_longer`).
* This changes the direction a little.  Two such ways, one of them to a slightly farther place, are
  put together such that the direction is the right one, and as `typical` is smooth, only a small
  part of the saving is lost (`exists_mix`).
* Smaller savings come from mixing with ways without any saving (`rate_le_of_le`).
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Topology
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

variable {a b c : ℝ}

/-! ### Three facts about typical prices and rates -/

theorem toll_zero_le (ha : 0 ≤ a) (hb : 0 ≤ b) (y : ℤ) : toll a b 0 y ≤ (a + b) * |(y : ℝ)| := by
  have h1 := le_abs_self (y : ℝ)
  have h2 := neg_abs_le (y : ℝ)
  have h3 := abs_nonneg (y : ℝ)
  refine max_le ?_ ?_
  · rw [Int.cast_zero, sub_zero]
    have h4 := mul_le_mul_of_nonneg_left h1 ha
    have h5 := mul_nonneg hb h3
    linarith
  · rw [Int.cast_zero, zero_sub]
    have h4 := mul_le_mul_of_nonneg_left h2 hb
    have h5 := mul_nonneg ha h3
    linarith

/-- What more time costs, if the place at the end is the same. -/
theorem add_mul_le_typical (ha : 0 ≤ a) (hb : 0 ≤ b) {P : ℕ} (hP : 1 ≤ P) (t n : ℕ) (y : ℤ) :
    P * typical a b n y + t * (typical a b n y - toll a b 0 y) ≤
      typical a b (P * n + t * n) (P * y) := by
  have hP' : (0 : ℝ) < P := Nat.cast_pos.2 hP
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Nat.cast_zero, zero_mul, add_zero, Nat.zero_mul, Nat.add_zero, typical_mul ha hb n y hP]
  have h1 := typical_mul ha hb n y (l := (P + t) * P) (Nat.mul_pos (by omega) hP)
  have h2 := typical_add_le ha hb (P * (P * n + t * n)) 0 (P * (P * y)) (t * (P * y))
  have h3 := typical_mul ha hb (P * n + t * n) (P * y) hP
  have h4 := typical_le ha hb 0 (t * (P * y))
  rw [toll_mul, toll_mul, Nat.cast_zero, add_zero] at h4
  have e1 : P * (P * n + t * n) + 0 = (P + t) * P * n := by ring
  have e2 : (P : ℤ) * (P * y) + t * (P * y) = (((P + t) * P : ℕ) : ℤ) * y := by
    push_cast
    ring
  rw [e1, e2, h1, h3, Nat.cast_mul, Nat.cast_add] at h2
  refine le_of_mul_le_mul_left ?_ hP'
  linarith

theorem rate_le_div (a b : ℝ) (n : ℕ) (y : ℤ) (s : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    rate a b n y s ≤ rarity a b (k * n) (k * y) (k * s) / k :=
  limitRatio_le (u := fun k : ℕ ↦ rarity a b (k * n) (k * y) (k * s))
    (fun _ ↦ rarity_nonneg _ _ _ _ _) hk

/-- **A smaller saving is cheaper in proportion,** up to a factor of two. -/
theorem rate_le_of_le (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (y : ℤ) {x x' : ℝ} (hx : 0 < x)
    (hxx : x ≤ x') (hs : toll a b 0 y < typical a b n y - x') :
    rate a b n y (typical a b n y - x) ≤ 2 * (x / x') * rate a b n y (typical a b n y - x') := by
  have hx' : 0 < x' := hx.trans_le hxx
  have hr := rate_nonneg a b n y (typical a b n y - x')
  rcases le_or_gt x' (2 * x) with h | h
  · refine (rate_anti ha hb n hs (sub_le_sub_left hxx _)).trans (le_mul_of_one_le_left hr ?_)
    rwa [← mul_div_assoc, one_le_div hx']
  obtain ⟨M, hM⟩ := exists_nat_ge (x' / x)
  have h1 : 1 ≤ M * (x / x') := by
    rw [div_le_iff₀ hx] at hM
    rwa [← mul_div_assoc, one_le_div hx']
  obtain ⟨i, hi⟩ : ∃ i, i = ⌊M * (x / x')⌋₊ + 1 := ⟨_, rfl⟩
  have h2 : (i : ℝ) ≤ 2 * (M * (x / x')) := by
    have h3 := Nat.floor_le (zero_le_one.trans h1)
    rw [hi, Nat.cast_add_one]
    linarith
  have h3 : M * (x / x') < i := by
    rw [hi, Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  have hM0 : (0 : ℝ) < M := by
    by_contra h4
    have h5 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h4) (div_pos hx hx').le
    linarith
  have h4 : i < M := by
    have h5 : 2 * (x / x') < 1 := by
      rw [← mul_div_assoc, div_lt_one hx']
      exact h
    have h6 := mul_lt_mul_of_pos_left h5 hM0
    have h7 : (i : ℝ) < M := by linarith
    exact Nat.cast_lt.1 h7
  obtain ⟨l, hl⟩ : ∃ l, M = i + l := ⟨M - i, by omega⟩
  have hl1 : 1 ≤ l := by omega
  have hi1 : 1 ≤ i := by omega
  obtain ⟨d, hd⟩ : ∃ d, d = i * x' - M * x := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    have h5 := mul_lt_mul_of_pos_right h3 hx'
    rw [mul_assoc, div_mul_cancel₀ _ hx'.ne'] at h5
    rw [hd]
    exact sub_pos.2 h5
  have hs' : toll a b 0 y < typical a b n y - x := hs.trans_le (sub_le_sub_left hxx _)
  have h5 : typical a b (l * n) (l * y) < l * typical a b n y + d := by
    rw [typical_mul ha hb n y hl1]
    exact lt_add_of_pos_right _ hd0
  have h6 := rate_add_le ha hb (i * n) (l * n) (toll_mul_lt hi1 hs)
    ((toll_le_typical ha hb (l * n) (l * y)).trans_lt h5)
  rw [rate_eq_zero ha hb (l * n) h5, add_zero, rate_mul ha hb n hs hi1] at h6
  have e1 : i * n + l * n = M * n := by
    rw [hl]
    ring
  have e2 : (i : ℤ) * y + l * y = (M : ℤ) * y := by
    rw [hl]
    push_cast
    ring
  have e3 : i * (typical a b n y - x') + (l * typical a b n y + d) =
      M * (typical a b n y - x) := by
    rw [hd, hl]
    push_cast
    ring
  rw [e1, e2, e3, rate_mul ha hb n hs' (by omega)] at h6
  refine le_of_mul_le_mul_left (h6.trans ((mul_le_mul_of_nonneg_right h2 hr).trans
    (le_of_eq ?_))) hM0
  ring

/-! ### More time at the same price -/

theorem lowProb_eq (a b : ℝ) (n : ℕ) (y : ℤ) (s : ℝ) :
    lowProb a b n y s = blockLaw.real {ω | cost a b Set.univ ω 0 n 0 y < ENNReal.ofReal s} := by
  refine congrArg blockLaw.real (Set.ext fun ω ↦ ?_)
  exact (ENNReal.lt_ofReal_iff_toReal_lt
    (cost_ne_top (fun _ ↦ ⟨0, Set.mem_univ _⟩) ω 0 n 0 y)).symm

/-- **More time at the same price is cheap.**  For one of `J` lengths of the blocks. -/
theorem exists_cheap_longer (hc : 0 < c) (hca : c ≤ a) (hcb : c ≤ b) {C q : ℕ} (hC : 0 < C)
    (hq : 0 < q) : ∃ s J : ℕ, 2 ≤ s ∧ 1 ≤ J ∧ ∀ e n P : ℕ, 0 < e → 0 < n →
      P = q ^ 2 * e * (2 * s ^ J) → ∀ (y : ℤ) (S : ℝ), typical a b n y < S → S ≤ c * (C * n) →
        ∃ i < J, rate a b (P * n + q * s ^ (J - 1 - i) * n) (P * y) (P * S) ≤
          (2 * Real.log (codes (q ^ 2) C) + 15) * (2 * s ^ (J - 1 - i) * n) := by
  have ha : 0 ≤ a := hc.le.trans hca
  have hb : 0 ≤ b := hc.le.trans hcb
  obtain ⟨s, J, hs, hJ, hgood⟩ := exists_good_channel hc hca hcb hC (pow_pos hq 2)
  refine ⟨s, J, hs, hJ, fun e n P he hn hP y S hS hSC ↦ ?_⟩
  have hs0 : 0 < s := by omega
  have hP1 : 1 ≤ P := by
    rw [hP]
    exact Nat.succ_le_of_lt (by positivity)
  have hP' : (0 : ℝ) < P := Nat.cast_pos.2 hP1
  have hty : toll a b 0 y < S := (toll_le_typical ha hb n y).trans_lt hS
  have hty' := toll_mul_lt hP1 hty
  -- a large multiple of the time
  have h0 : rate a b (P * n) (P * y) (P * S) = 0 := by
    refine rate_eq_zero ha hb _ ?_
    rw [typical_mul ha hb n y hP1]
    exact mul_lt_mul_of_pos_left hS hP'
  have h1 := tendsto_rate ha hb (P * n) hty'
  rw [h0] at h1
  have h2 := (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.log J)).add (h1.const_mul 2)
  rw [mul_zero, add_zero] at h2
  obtain ⟨R, hR, hR1⟩ := ((h2.eventually_lt_const one_pos).and (eventually_ge_atTop 1)).exists
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 hR1
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e1 : q ^ 2 * e * (s ^ J * (2 * (n * R))) = R * (P * n) := by
    rw [hP]
    ring
  have h3 : (R : ℝ) * (P * S) ≤ c * (C * (q ^ 2 * e * (s ^ J * (2 * (n * R))) : ℕ)) := by
    rw [e1]
    have h4 := mul_le_mul_of_nonneg_left hSC (mul_pos hR' hP').le
    push_cast
    linarith
  obtain ⟨i, hi, L, hL, hLc, h, h4⟩ := hgood e (n * R) he (Nat.mul_pos hn hR1) (R * (P * y))
    (R * (P * S)) h3
  refine ⟨i, hi, ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, d = s ^ (J - 1 - i) := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ e', e' = e * s ^ (i + 1) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = d * (2 * (n * R)) := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    positivity
  have he0 : 0 < e' := by
    rw [he']
    positivity
  have hm0 : 0 < m := by
    rw [hm]
    positivity
  have hsJ : s ^ J = s ^ (i + 1) * d := by
    rw [hd, ← pow_add]
    congr 1
    omega
  rw [e1, ← hd, ← he', ← hm] at h4
  rw [← hd] at hLc ⊢
  rw [← hd, ← hm] at hL
  have e2 : q ^ 2 * e' * m = R * (P * n) := by
    rw [← e1, hsJ, hm, he']
    ring
  rw [← e2] at h4
  obtain ⟨n', hn1⟩ : ∃ n', n' = R * (P * n + q * d * n) := ⟨_, rfl⟩
  have e3 : n' + q * L.card = (q ^ 2 * e' + q) * m := by
    rw [hLc, Nat.add_mul, e2, hn1, hm]
    ring
  have h5 := blockLaw_channel_sq_le ha hb he0 (Nat.mul_pos (pow_pos hq 2) he0) hL e3 h
    (R * (P * y)) (R * (P * S))
  rw [e2, ← lowProb_eq] at h4
  rw [e2, ← lowProb_eq] at h5
  obtain ⟨p, hp⟩ : ∃ p, p = lowProb a b (R * (P * n)) (R * (P * y)) (R * (P * S)) := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = lowProb a b n' (R * (P * y)) (R * (P * S)) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = blockLaw.real {ω | cost a b (channel e' (q ^ 2 * e') L h) ω 0
    (R * (P * n)) 0 (R * (P * y)) < ENNReal.ofReal (R * (P * S))} := ⟨_, rfl⟩
  rw [← hp, ← hz] at h4
  rw [← hp', ← hz] at h5
  have hp0 : 0 < p := by
    rw [hp]
    exact lowProb_pos ha hb _ (toll_mul_lt hR1 hty')
  have hp0' : 0 < p' := by
    rw [hp']
    exact lowProb_pos ha hb _ (toll_mul_lt hR1 hty')
  have hz0 : 0 < z := by
    have h6 : 0 ≤ z := by
      rw [hz]
      exact measureReal_nonneg
    refine h6.lt_of_ne fun h7 ↦ ?_
    rw [← h7, mul_zero, mul_zero] at h4
    exact absurd h4 (not_le.2 hp0)
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 hJ
  have hcod := codes_pos (q ^ 2) C
  -- the logarithms
  have h6 : Real.log p ≤ Real.log J + (m * Real.log (codes (q ^ 2) C) + Real.log z) := by
    have h7 := Real.log_le_log hp0 h4
    rwa [Real.log_mul hJ'.ne' (mul_pos (pow_pos hcod m) hz0).ne',
      Real.log_mul (pow_pos hcod m).ne' hz0.ne', Real.log_pow] at h7
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((q : ℝ) / ((q ^ 2 * e' : ℕ) + q)) ^ 2 * (14 * e' * n') := ⟨_, rfl⟩
  rw [← hE] at h5
  have h7 : 2 * Real.log z ≤ E + Real.log p' := by
    have h8 := Real.log_le_log (pow_pos hz0 2) h5
    rwa [Real.log_mul (Real.exp_pos _).ne' hp0'.ne', Real.log_exp, Real.log_pow, Nat.cast_two] at h8
  have h8 : E ≤ 14 * m := by
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (q ^ 2 * e' : ℕ) + q := ⟨_, rfl⟩
    have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
    have hK0 : 0 < K := by
      rw [hK]
      positivity
    have h9 : (n' : ℝ) ≤ K * m := by
      have h10 : n' ≤ (q ^ 2 * e' + q) * m := by omega
      have h11 : (n' : ℝ) ≤ (((q ^ 2 * e' + q) * m : ℕ) : ℝ) := Nat.cast_le.2 h10
      rw [hK]
      push_cast at h11 ⊢
      exact h11
    have h10 : (q : ℝ) ^ 2 * e' ≤ K := by
      rw [hK]
      push_cast
      linarith
    have h11 := mul_le_mul h10 h9 (Nat.cast_nonneg n') hK0.le
    rw [hE, ← hK, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hK0 2)]
    linarith
  -- the rate
  have h9 := rate_le_div a b (P * n + q * d * n) (P * y) (P * S) hR1
  rw [← hn1] at h9
  have h10 : rarity a b n' (R * (P * y)) (R * (P * S)) ≤ 2 * Real.log J +
      2 * rarity a b (R * (P * n)) (R * (P * y)) (R * (P * S)) +
        (2 * Real.log (codes (q ^ 2) C) + 14) * m := by
    unfold rarity
    rw [← hp, ← hp']
    linarith
  have h11 : (m : ℝ) = R * (2 * d * n) := by
    rw [hm]
    push_cast
    ring
  have h12 : (2 * Real.log J + 2 * rarity a b (R * (P * n)) (R * (P * y)) (R * (P * S)) +
      (2 * Real.log (codes (q ^ 2) C) + 14) * m) / R = 2 * Real.log J / R +
        2 * (rarity a b (R * (P * n)) (R * (P * y)) (R * (P * S)) / R) +
          (2 * Real.log (codes (q ^ 2) C) + 14) * (2 * d * n) := by
    rw [h11]
    field_simp
  have h13 : (1 : ℝ) ≤ 2 * d * n := by
    have h14 : 1 ≤ 2 * d * n := Nat.succ_le_of_lt (by positivity)
    exact_mod_cast h14
  have h14 := h9.trans (div_le_div_of_nonneg_right h10 hR'.le)
  rw [h12] at h14
  have h15 : ((s ^ (J - 1 - i) : ℕ) : ℝ) = d := by rw [hd]
  rw [Nat.cast_pow] at h15
  rw [h15]
  linarith

/-! ### The right direction -/

/-- Rings matter for directions in `[lo, hi]`: a typical price is larger than the price of the steps
alone. -/
def Roomy (a b lo hi r : ℝ) : Prop :=
  ∀ (n : ℕ) (y : ℤ), lo * n ≤ y → y ≤ hi * n → toll a b 0 y + r * n ≤ typical a b n y

/-- The typical price for a unit of time is a differentiable function of the direction, uniformly
in `[lo, hi]`: if two ways with nearly the same direction are put together, they lose little against
the straight way. -/
def Smooth (a b lo hi : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ (τ : ℝ) (n n' : ℕ) (y y' : ℤ), τ ≤ τ₀ → 0 < n → 0 < n' →
    lo * n ≤ y → y ≤ hi * n → lo * n' ≤ y' → y' ≤ hi * n' →
      |(y : ℝ) * n' - y' * n| ≤ τ * (n * n') →
        typical a b n y + typical a b n' y' ≤
          typical a b (n + n') (y + y') + η * τ * (n + n')

/-- **Two savings in slightly wrong directions give a saving in the right direction.** -/
theorem exists_mix (ha : 0 ≤ a) (hb : 0 ≤ b) {n W P G t t' : ℕ} {y : ℤ} {r κ S₁ S₂ : ℝ}
    (hn : 0 < n) (hW : 0 < W) (hG : 0 < G) (ht : 0 < t) (hP : 0 < P) (hr : 0 < r)
    (h1 : 2 * W * t' ≤ P) (h2 : P ≤ 2 * G * t * W)
    (hS₁ : toll a b 0 (P * y) < S₁) (hS₂ : toll a b 0 (P * ((W + 1 : ℕ) * y)) < S₂)
    (hr₁ : rate a b (P * n + t * n) (P * y) S₁ ≤ κ * (t * n))
    (hr₂ : rate a b (P * (W * n) + t' * (W * n)) (P * ((W + 1 : ℕ) * y)) S₂ ≤ κ * (t' * (W * n)))
    (hF₁ : S₁ + r / 2 * (t * n) ≤ typical a b (P * n + t * n) (P * y))
    (hF₂ : S₂ + r / 2 * (t' * (W * n)) ≤
      typical a b (P * (W * n) + t' * (W * n)) (P * ((W + 1 : ℕ) * y)))
    (hsm : ∀ α : ℕ, α + t' * W = P →
      typical a b (α * (P * n + t * n)) (α * (P * y)) +
        typical a b (t * (P * (W * n) + t' * (W * n))) (t * (P * ((W + 1 : ℕ) * y))) ≤
          typical a b (α * (P * n + t * n) + t * (P * (W * n) + t' * (W * n)))
            (α * (P * y) + t * (P * ((W + 1 : ℕ) * y))) + r / (32 * G) * (2 / W) *
              ((α * (P * n + t * n) : ℕ) + (t * (P * (W * n) + t' * (W * n)) : ℕ))) :
    ∃ x : ℝ, r / (16 * G * W) ≤ x ∧ toll a b 0 y < typical a b n y - x * n ∧
      rate a b n y (typical a b n y - x * n) ≤ 4 * κ / r * (x * n) := by
  have h0 : 2 * (t' * W) ≤ P := le_trans (le_of_eq (by ring)) h1
  obtain ⟨α, hα⟩ : ∃ α, α + t' * W = P := ⟨P - t' * W, Nat.sub_add_cancel (by omega)⟩
  have hα1 : 1 ≤ α := by omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hW' : (0 : ℝ) < W := Nat.cast_pos.2 hW
  have hG' : (0 : ℝ) < G := Nat.cast_pos.2 hG
  have ht' : (0 : ℝ) < t := Nat.cast_pos.2 ht
  have hP' : (0 : ℝ) < P := Nat.cast_pos.2 hP
  have hα' : (0 : ℝ) < α := Nat.cast_pos.2 hα1
  have hαr : (α : ℝ) + t' * W = P := by exact_mod_cast hα
  have h2r : (P : ℝ) ≤ 2 * G * t * W := by exact_mod_cast h2
  obtain ⟨R, hR⟩ : ∃ R, R = α * P + t * P * (W + 1) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    rw [hR]
    exact Nat.succ_le_of_lt (by positivity)
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 hR1
  have hRr : (R : ℝ) = α * P + t * P * (W + 1) := by
    rw [hR]
    push_cast
    ring
  have e1 : α * (P * n + t * n) + t * (P * (W * n) + t' * (W * n)) = R * n := by
    have h3 : α * (P * n + t * n) + t * (P * (W * n) + t' * (W * n)) =
        (α * P + t * (α + t' * W) + t * P * W) * n := by ring
    rw [h3, hα, hR]
    ring
  have e2 : (α : ℤ) * (P * y) + t * (P * ((W + 1 : ℕ) * y)) = (R : ℤ) * y := by
    rw [hR]
    push_cast
    ring
  -- the rate of both together
  have h3 := rate_add_le ha hb (α * (P * n + t * n)) (t * (P * (W * n) + t' * (W * n)))
    (toll_mul_lt hα1 hS₁) (toll_mul_lt ht hS₂)
  rw [e1, e2, rate_mul ha hb _ hS₁ hα1, rate_mul ha hb _ hS₂ ht] at h3
  have h4 : rate a b (R * n) (R * y) (α * S₁ + t * S₂) ≤ κ * (t * P * n) := by
    have h5 := mul_le_mul_of_nonneg_left hr₁ hα'.le
    have h6 := mul_le_mul_of_nonneg_left hr₂ ht'.le
    have h7 : κ * (t * P * n) = α * (κ * (t * n)) + t * (κ * (t' * (W * n))) := by
      rw [← hαr]
      ring
    rw [h7]
    exact h3.trans (add_le_add h5 h6)
  -- the saving of both together
  have h5 := hsm α hα
  have e3 : ((α * (P * n + t * n) : ℕ) : ℝ) + (t * (P * (W * n) + t' * (W * n)) : ℕ) = R * n := by
    rw [← Nat.cast_add, e1, Nat.cast_mul]
  rw [e1, e2, e3, typical_mul ha hb _ _ hα1, typical_mul ha hb _ _ ht,
    typical_mul ha hb n y hR1] at h5
  have h6 : (R : ℝ) ≤ 4 * G * t * W * P := by
    have h7 : (1 : ℝ) ≤ G := by exact_mod_cast hG
    have h8 : (1 : ℝ) ≤ W := by exact_mod_cast hW
    have h9 : (α : ℝ) ≤ 2 * G * t * W :=
      le_trans (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t') hW'.le]) h2r
    have h10 : (t : ℝ) * (W + 1) ≤ 2 * G * t * W := by
      have h11 : (t : ℝ) * W ≤ G * (t * W) := le_mul_of_one_le_left (mul_pos ht' hW').le h7
      have h12 : (t : ℝ) * 1 ≤ t * W := mul_le_mul_of_nonneg_left h8 ht'.le
      linarith
    have h11 := mul_le_mul_of_nonneg_right (add_le_add h9 h10) hP'.le
    rw [hRr]
    linarith
  have h7 : r / (32 * G) * (2 / W) * (R * n) ≤ r / 4 * (t * P * n) := by
    have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 hn'.le)
      (show 0 ≤ r / (32 * G) * (2 / W) by positivity)
    refine h8.trans (le_of_eq ?_)
    field_simp
    ring
  have h8 : α * S₁ + t * S₂ + r / 4 * (t * P * n) ≤ R * typical a b n y := by
    have h9 := mul_le_mul_of_nonneg_left hF₁ hα'.le
    have h10 := mul_le_mul_of_nonneg_left hF₂ ht'.le
    have h11 : r / 2 * (t * P * n) = α * (r / 2 * (t * n)) + t * (r / 2 * (t' * (W * n))) := by
      rw [← hαr]
      ring
    linarith
  -- the saving for each unit of time
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = r / 4 * (t * P) / R := ⟨_, rfl⟩
  have hxR : R * x = r / 4 * (t * P) := by
    rw [hx, mul_div_cancel₀ _ hR'.ne']
  have h9 : α * S₁ + t * S₂ ≤ R * (typical a b n y - x * n) := by
    have h10 : R * (typical a b n y - x * n) = R * typical a b n y - R * x * n := by ring
    rw [h10, hxR]
    linarith
  have h10 : toll a b 0 (R * y) < α * S₁ + t * S₂ := by
    have h11 := toll_mul_lt hα1 hS₁
    have h12 := toll_mul_lt ht hS₂
    have h13 := toll_triangle a b 0 (α * (P * y)) (R * y)
    have h14 := toll_add a b 0 (t * (P * ((W + 1 : ℕ) * y))) (α * (P * y))
    rw [zero_add, add_comm ((t : ℤ) * _) _, e2] at h14
    rw [h14] at h13
    linarith
  have h11 : toll a b 0 y < typical a b n y - x * n := by
    have h12 := h10.trans_le h9
    rw [toll_mul] at h12
    exact lt_of_mul_lt_mul_left h12 hR'.le
  refine ⟨x, ?_, h11, ?_⟩
  · rw [hx, div_le_div_iff₀ (by positivity) hR']
    have h12 := mul_le_mul_of_nonneg_left h6 hr.le
    linarith
  · have h12 := (rate_anti ha hb (R * n) h10 h9).trans h4
    rw [rate_mul ha hb n h11 hR1] at h12
    refine le_of_mul_le_mul_left (h12.trans (le_of_eq ?_)) hR'
    have h13 : R * (4 * κ / r * (x * n)) = 4 * κ / r * (R * x) * n := by ring
    rw [h13, hxR]
    field_simp

/-! ### Many units of time for each block -/

/-- The choice of the channel is much cheaper than `q` units of time for each block. -/
theorem exists_log_codes_le (C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, 0 < q ∧ 2 * Real.log (codes (q ^ 2) C) + 15 ≤ δ * q := by
  obtain ⟨t, ht⟩ := exists_nat_ge (max 1 ((2 * C + 39) / δ))
  have ht1 : (1 : ℝ) ≤ t := (le_max_left _ _).trans ht
  have ht2 : 2 * C + 39 ≤ t * δ := (div_le_iff₀ hδ).1 ((le_max_right _ _).trans ht)
  have ht0 : 0 < t := by
    have h1 : (0 : ℝ) < t := zero_lt_one.trans_le ht1
    exact Nat.cast_pos.1 h1
  refine ⟨t ^ 2, pow_pos ht0 2, ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (t ^ 2) ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  have hM' : (0 : ℝ) < M := zero_lt_one.trans_le hM1
  rw [← hM]
  have h1 : (1 + 1 / (M : ℝ)) ^ (C * M + 1) ≤ Real.exp (C + 1) := by
    have h2 : 1 + 1 / (M : ℝ) ≤ Real.exp (1 / M) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (by positivity) h2 _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h3 : ((C * M + 1 : ℕ) : ℝ) * (1 / M) = C + 1 / M := by
      push_cast
      field_simp
    rw [h3]
    have h4 : 1 / (M : ℝ) ≤ 1 := (div_le_one hM').2 hM1
    linarith
  have h2 : codes M C ≤ 8 * M * Real.exp (C + 1) := by
    have h3 : 2 * (2 * ((M : ℝ) + 1)) ≤ 8 * M := by linarith
    have h4 := mul_le_mul h3 h1 (by positivity) (by positivity)
    unfold codes
    linarith
  have h3 := Real.log_le_log (codes_pos M C) h2
  have h4 : Real.log M = 4 * Real.log t := by
    rw [hM, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) hM'.ne', h4] at h3
  have h5 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
  have h6 := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ht1)
  have h7 : 2 * C + 39 ≤ (2 * C + 39) * (t : ℝ) :=
    le_mul_of_one_le_right (by positivity) ht1
  have h8 := mul_le_mul_of_nonneg_right ht2 (zero_le_one.trans ht1)
  have h9 : δ * ((t ^ 2 : ℕ) : ℝ) = t * δ * t := by
    push_cast
    ring
  have h10 : 0 ≤ (C : ℝ) * (t - 1) := mul_nonneg (Nat.cast_nonneg C) (sub_nonneg.2 ht1)
  rw [h9]
  linarith

/-! ### The theorem -/

/-- One lengthening, with what it saves. -/
theorem exists_longer (ha : 0 ≤ a) (hb : 0 ≤ b) {s J q n P : ℕ} {y : ℤ} {r K C' : ℝ} (hq : 0 < q)
    (hs : 0 < s) (hn : 0 < n) (hP : 1 ≤ P) (hr : 0 < r)
    (hroom : toll a b 0 y + r * n ≤ typical a b n y)
    (hC : typical a b n y + n ≤ C' * n)
    (hlong : ∀ S : ℝ, typical a b n y < S → S ≤ C' * n → ∃ i < J,
      rate a b (P * n + q * s ^ (J - 1 - i) * n) (P * y) (P * S) ≤
        K * (2 * s ^ (J - 1 - i) * n)) :
    ∃ i < J, ∃ S : ℝ, toll a b 0 (P * y) < S ∧
      rate a b (P * n + q * s ^ (J - 1 - i) * n) (P * y) S ≤
        2 * K / q * ((q * s ^ (J - 1 - i) : ℕ) * n) ∧
      S + r / 2 * ((q * s ^ (J - 1 - i) : ℕ) * n) ≤
        typical a b (P * n + q * s ^ (J - 1 - i) * n) (P * y) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hP' : (0 : ℝ) < P := Nat.cast_pos.2 hP
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 (r / (2 * P)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := hη.le.trans (min_le_left _ _)
  have hη2 : P * η ≤ r / 2 := by
    have h1 : η ≤ r / (2 * P) := hη.le.trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hP'.le
    refine h2.trans (le_of_eq ?_)
    field_simp
  have h1 : typical a b n y < typical a b n y + η * n :=
    lt_add_of_pos_right _ (mul_pos hη0 hn')
  have h2 : typical a b n y + η * n ≤ C' * n :=
    (add_le_add le_rfl (mul_le_of_le_one_left hn'.le hη1)).trans hC
  obtain ⟨i, hi, h3⟩ := hlong _ h1 h2
  refine ⟨i, hi, P * (typical a b n y + η * n),
    toll_mul_lt hP ((toll_le_typical ha hb n y).trans_lt h1), h3.trans (le_of_eq ?_), ?_⟩
  · push_cast
    field_simp
  · have h4 := add_mul_le_typical ha hb hP (q * s ^ (J - 1 - i)) n y
    obtain ⟨t, ht⟩ : ∃ t, t = q * s ^ (J - 1 - i) := ⟨_, rfl⟩
    have ht1 : (1 : ℝ) ≤ t := by
      have h5 : 1 ≤ t := by
        rw [ht]
        exact Nat.succ_le_of_lt (by positivity)
      exact_mod_cast h5
    rw [← ht] at h4 ⊢
    refine le_trans ?_ h4
    have h5 : t * (r * n) ≤ t * (typical a b n y - toll a b 0 y) :=
      mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans ht1)
    have h6 : P * η * n ≤ r / 2 * (t * n) := by
      have h7 := mul_le_mul_of_nonneg_right hη2 hn'.le
      have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht1 hn'.le) (half_pos hr).le
      linarith
    linarith

/-- **A small saving is cheap.** -/
theorem rate_saving_le (ha : 0 < a) (hb : 0 < b) {lo hi ε r : ℝ} (hlo : -1 ≤ lo) (hhi : hi ≤ 1)
    (hε : 0 < ε) (hr : 0 < r) (hroom : Roomy a b lo hi r) (hsm : Smooth a b lo hi) {β : ℝ}
    (hβ : 0 < β) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ (n : ℕ) (y : ℤ) (x : ℝ), 0 < n → (lo + ε) * n ≤ y → y ≤ (hi - ε) * n →
      0 < x → x ≤ x₀ → rate a b n y (typical a b n y - x * n) ≤ β * (x * n) := by
  obtain ⟨c, hc⟩ : ∃ c, c = min a b := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact lt_min ha hb
  have hca : c ≤ a := hc.le.trans (min_le_left _ _)
  have hcb : c ≤ b := hc.le.trans (min_le_right _ _)
  obtain ⟨C, hC⟩ := exists_nat_ge ((a + b + 2) / c)
  have hC1 : a + b + 2 ≤ c * C := by
    rw [mul_comm]
    exact (div_le_iff₀ hc0).1 hC
  have hC0 : 0 < C := by
    by_contra h
    have h1 : C = 0 := by omega
    rw [h1, Nat.cast_zero, mul_zero] at hC1
    linarith
  obtain ⟨q, hq, hq1⟩ := exists_log_codes_le C (show 0 < β * r / 16 by positivity)
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * Real.log (codes (q ^ 2) C) + 15 := ⟨_, rfl⟩
  rw [← hK] at hq1
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  obtain ⟨s, J, hs, hJ, hlong⟩ := exists_cheap_longer hc0 hca hcb hC0 hq
  rw [← hK] at hlong
  have hs0 : 0 < s := by omega
  obtain ⟨G, hG⟩ : ∃ G, G = s ^ J := ⟨_, rfl⟩
  have hG0 : 0 < G := by
    rw [hG]
    positivity
  have hG' : (0 : ℝ) < G := Nat.cast_pos.2 hG0
  obtain ⟨τ₀, hτ₀, hsm'⟩ := hsm (r / (32 * G)) (by positivity)
  obtain ⟨e, he⟩ := exists_nat_ge (max 1 (max (2 / ε) (2 / τ₀)))
  have he1 : (1 : ℝ) ≤ e := (le_max_left _ _).trans he
  have he0 : 0 < e := by
    have h1 : (0 : ℝ) < e := zero_lt_one.trans_le he1
    exact Nat.cast_pos.1 h1
  obtain ⟨W, hW⟩ : ∃ W, W = q * e * s := ⟨_, rfl⟩
  have hW0 : 0 < W := by
    rw [hW]
    positivity
  have hW' : (0 : ℝ) < W := Nat.cast_pos.2 hW0
  have heW : (e : ℝ) ≤ W := by
    have h1 : e ≤ W := by
      rw [hW]
      calc e = 1 * e * 1 := by ring
        _ ≤ q * e * s := Nat.mul_le_mul (Nat.mul_le_mul hq le_rfl) hs0
    exact Nat.cast_le.2 h1
  have hWε : 2 ≤ W * ε := by
    have h1 := ((le_max_left _ _).trans (le_max_right _ _)).trans (he.trans heW)
    exact (div_le_iff₀ hε).1 h1
  have hWτ : 2 / (W : ℝ) ≤ τ₀ := by
    have h1 := ((le_max_right _ _).trans (le_max_right _ _)).trans (he.trans heW)
    rw [div_le_iff₀ hτ₀] at h1
    rw [div_le_iff₀ hW', mul_comm]
    exact h1
  obtain ⟨P, hP⟩ : ∃ P, P = q ^ 2 * e * (2 * s ^ J) := ⟨_, rfl⟩
  have hP0 : 0 < P := by
    rw [hP]
    positivity
  have hP' : (0 : ℝ) < P := Nat.cast_pos.2 hP0
  -- the numbers of new units of time
  have ht : ∀ i < J, 2 * W * (q * s ^ (J - 1 - i)) ≤ P ∧
      P ≤ 2 * G * (q * s ^ (J - 1 - i)) * W := by
    intro i hi
    have h1 : s ^ J = s * s ^ i * s ^ (J - 1 - i) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    constructor
    · have h2 : 2 * W * (q * s ^ (J - 1 - i)) = q ^ 2 * e * (2 * (s * 1 * s ^ (J - 1 - i))) := by
        rw [hW]
        ring
      rw [h2, hP, h1]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hs0))))
    · have h2 : 2 * G * (q * s ^ (J - 1 - i)) * W =
          q ^ 2 * e * (2 * s ^ J) * (s ^ (J - 1 - i) * s) := by
        rw [hW, hG]
        ring
      rw [h2, hP]
      exact Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨r / (16 * G * W), by positivity, fun n y x hn hdn hup hx hx0 ↦ ?_⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hεn : 0 < ε * n := mul_pos hε hn'
  have hy1 : lo * n ≤ y := by linarith
  have hy1' : y ≤ hi * n := by linarith
  have hyn : -(n : ℝ) ≤ y := by linarith [mul_le_mul_of_nonneg_right hlo hn'.le]
  have hyn' : (y : ℝ) ≤ n := by linarith [mul_le_mul_of_nonneg_right hhi hn'.le]
  have hhi1 : -1 ≤ hi := by
    by_contra h
    linarith [mul_lt_mul_of_pos_right (not_le.1 h) hn']
  have hlo1 : lo ≤ 1 := by
    by_contra h
    linarith [mul_lt_mul_of_pos_right (not_le.1 h) hn']
  -- the farther place
  have hWn : 0 < W * n := Nat.mul_pos hW0 hn
  have hWεn : 2 * (n : ℝ) ≤ W * ε * n := mul_le_mul_of_nonneg_right hWε hn'.le
  have hWup := mul_le_mul_of_nonneg_left hup hW'.le
  have hWdn := mul_le_mul_of_nonneg_left hdn hW'.le
  have hy2 : lo * (W * n : ℕ) ≤ (((W + 1 : ℕ) * y : ℤ) : ℝ) := by
    push_cast
    linarith
  have hy2' : (((W + 1 : ℕ) * y : ℤ) : ℝ) ≤ hi * (W * n : ℕ) := by
    push_cast
    linarith
  have hbound : ∀ (n : ℕ) (y : ℤ), 0 < n → lo * n ≤ y → y ≤ hi * n →
      typical a b n y + n ≤ c * C * n := by
    intro n y hn hy hy'
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h1 := typical_le ha.le hb.le n y
    have h2 := toll_zero_le ha.le hb.le y
    have h3 : |(y : ℝ)| ≤ n := abs_le.2 ⟨by linarith [mul_le_mul_of_nonneg_right hlo hn'.le],
      by linarith [mul_le_mul_of_nonneg_right hhi hn'.le]⟩
    have h4 := mul_le_mul_of_nonneg_left h3 (add_pos ha hb).le
    have h5 := mul_le_mul_of_nonneg_right hC1 hn'.le
    linarith
  obtain ⟨i, hi, S₁, hS₁, hr₁, hF₁⟩ := exists_longer ha.le hb.le (s := s) (J := J) (K := K)
    (C' := c * C) hq hs0 hn hP0 hr (hroom n y hy1 hy1') (hbound n y hn hy1 hy1') fun S h1 h2 ↦
      hlong e n P he0 hn hP y S h1 (by rwa [← mul_assoc])
  obtain ⟨i', hi', S₂, hS₂, hr₂, hF₂⟩ := exists_longer ha.le hb.le (s := s) (J := J) (K := K)
    (C' := c * C) hq hs0 hWn hP0 hr (hroom _ _ hy2 hy2') (hbound _ _ hWn hy2 hy2') fun S h1 h2 ↦
      hlong e (W * n) P he0 hWn hP _ S h1 (by rwa [← mul_assoc])
  obtain ⟨t, htt⟩ : ∃ t, t = q * s ^ (J - 1 - i) := ⟨_, rfl⟩
  obtain ⟨t', htt'⟩ : ∃ t', t' = q * s ^ (J - 1 - i') := ⟨_, rfl⟩
  have ht1 := ht i hi
  have ht2 := ht i' hi'
  rw [← htt] at hr₁ hF₁ ht1
  rw [← htt'] at hr₂ hF₂ ht2
  rw [Nat.cast_mul W n] at hr₂ hF₂
  have ht0 : 0 < t := by
    rw [htt]
    positivity
  have ht0' : (0 : ℝ) < t := Nat.cast_pos.2 ht0
  obtain ⟨x', hx', hs', hr'⟩ := exists_mix ha.le hb.le (κ := 2 * K / q) hn hW0 hG0 ht0 hP0 hr ht2.1
    ht1.2 hS₁ hS₂ hr₁ hr₂ hF₁ hF₂ fun α hα ↦ by
      have h0 : 2 * (t' * W) ≤ P := le_trans (le_of_eq (by ring)) ht2.1
      have hα0 : 0 < α := by omega
      have hα' : (0 : ℝ) < α := Nat.cast_pos.2 hα0
      have hαr : (α : ℝ) + t' * W = P := by exact_mod_cast hα
      have h1r : 2 * (W : ℝ) * t ≤ P := by exact_mod_cast ht1.1
      have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW0
      have htε : 4 * (t : ℝ) ≤ P * ε := by
        have h1 := mul_le_mul_of_nonneg_right h1r hε.le
        have h2 := mul_le_mul_of_nonneg_left hWε (mul_pos two_pos ht0').le
        linarith
      have hPup := mul_le_mul_of_nonneg_left hup (mul_pos hα' hP').le
      have hPdn := mul_le_mul_of_nonneg_left hdn (mul_pos hα' hP').le
      have hαtn : (0 : ℝ) ≤ α * t * n := by positivity
      have hαtε := mul_le_mul_of_nonneg_left htε (mul_pos hα' hn').le
      have htP : (0 : ℝ) < t * P := mul_pos ht0' hP'
      have htW : (0 : ℝ) ≤ t * t' * W * n := by positivity
      have htP' : (t : ℝ) * (2 * (t' * W)) * n ≤ t * P * n := by
        have h1 : 2 * ((t' : ℝ) * W) ≤ P := by exact_mod_cast h0
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 ht0'.le) hn'.le
      have hTup' := mul_le_mul_of_nonneg_left hWup htP.le
      have hTdn' := mul_le_mul_of_nonneg_left hWdn htP.le
      have hTy := mul_le_mul_of_nonneg_left hyn htP.le
      have hTy' := mul_le_mul_of_nonneg_left hyn' htP.le
      have hTε := mul_le_mul_of_nonneg_left hWεn htP.le
      refine hsm' (2 / W) (α * (P * n + t * n)) (t * (P * (W * n) + t' * (W * n)))
        (α * (P * y)) (t * (P * ((W + 1 : ℕ) * y))) hWτ (by positivity) (by positivity)
        ?_ ?_ ?_ ?_ ?_
      · have h1 := mul_le_mul_of_nonneg_right hlo1 hαtn
        push_cast
        linarith
      · have h1 := mul_le_mul_of_nonneg_right hhi1 hαtn
        push_cast
        linarith
      · have h1 := mul_le_mul_of_nonneg_right hlo1 htW
        push_cast
        linarith
      · have h1 := mul_le_mul_of_nonneg_right hhi1 htW
        push_cast
        linarith
      · -- the two directions are close
        have h1 : ((α * (P * y) : ℤ) : ℝ) * (t * (P * (W * n) + t' * (W * n)) : ℕ) -
            ((t * (P * ((W + 1 : ℕ) * y)) : ℤ) : ℝ) * (α * (P * n + t * n) : ℕ) =
              -(α * t * P * n * (P - t' * W + (W + 1) * t)) * y := by
          push_cast
          ring
        have h2 : 0 ≤ (P : ℝ) - t' * W + (W + 1) * t := by
          have h3 : 0 ≤ ((W : ℝ) + 1) * t := by positivity
          linarith
        have h3 : (P : ℝ) - t' * W + (W + 1) * t ≤ 2 * P := by
          have h4 : (0 : ℝ) ≤ t' * W := by positivity
          have h5 : (t : ℝ) ≤ W * t := le_mul_of_one_le_left ht0'.le hW1
          linarith
        have h4 : |(y : ℝ)| ≤ n := abs_le.2 ⟨hyn, hyn'⟩
        have h5 : (0 : ℝ) ≤ α * t * P * n := by positivity
        rw [h1, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg h5 h2)]
        have h6 : α * t * P * n * ((P : ℝ) - t' * W + (W + 1) * t) * |(y : ℝ)| ≤
            α * t * P * n * (2 * P) * n :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 h5) h4 (abs_nonneg _)
            (mul_nonneg h5 (by positivity))
        have h7 : 2 / (W : ℝ) * (((α * (P * n + t * n) : ℕ) : ℝ) *
            (t * (P * (W * n) + t' * (W * n)) : ℕ)) = 2 * α * t * n * n * ((P + t) * (P + t')) := by
          push_cast
          field_simp
        have h8 : (P : ℝ) * P ≤ (P + t) * (P + t') :=
          mul_le_mul (le_add_of_nonneg_right ht0'.le)
            (le_add_of_nonneg_right (Nat.cast_nonneg t')) hP'.le (by positivity)
        have h9 := mul_le_mul_of_nonneg_left h8 (show (0 : ℝ) ≤ 2 * α * t * n * n by positivity)
        rw [h7]
        linarith
  -- smaller savings
  have hx1 : x ≤ x' := hx0.trans hx'
  have hx2 : 0 < x' := hx.trans_le hx1
  have h1 := rate_le_of_le ha.le hb.le n y (mul_pos hx hn') (mul_le_mul_of_nonneg_right hx1 hn'.le)
    hs'
  rw [mul_div_mul_right _ _ hn'.ne'] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left hr' (by positivity)).trans ?_)
  have h2 : 2 * (x / x') * (4 * (2 * K / q) / r * (x' * n)) = 16 * K / (q * r) * (x * n) := by
    field_simp
    ring
  rw [h2]
  refine mul_le_mul_of_nonneg_right ?_ (mul_pos hx hn').le
  rw [div_le_iff₀ (mul_pos hq' hr)]
  linarith

end KExclusionFlux.KExclusion.Price
