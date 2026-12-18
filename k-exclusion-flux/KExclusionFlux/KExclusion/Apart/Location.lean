/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.Nearby
public import KExclusionFlux.KExclusion.Price.Flat

set_option autoImplicit false

/-!
# Nearly best ways don't go far in a short time

A best way from `q` at the time `k` is considered for `R` units of time.  `Stays K p ω k R n Y q`
says: every place `z` on this way in these units of time is at a distance of at most `Y` from `q`.
This is asked for best ways, and also for ways that cost as much more than a best one as the clock
of `z` rings in the unit of time before.

`NearlyShortWays` is `ShortWays` for ways that are nearly best.  It is a hypothesis here.  From it
follows that `Stays` holds with `Y` a constant times `R`, up to a probability smaller than every
power of `R` (`NearlyShortWays.stays_le`).

*Proof.*  Let the way go on from `z` to its place `w` after the `R` units of time.  It is nearly
best, unless the clock of `z` rings very often.  So `w` is near `q`.  The steps from `q` to `z` cost
at most as much as to wait at `q` and then to go to `w`, and a little more.  So `z` is near `q` too.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

variable {K p : ℝ}

/-- **Short ways, also for nearly best ways.**  In the first `R` units of time a way from `x` that
costs at most `R + e * |y - x|` more than a best one doesn't go to a place `y` farther than
`B * R`. -/
def NearlyShortWays (K p : ℝ) : Prop :=
  ∃ B e : ℝ, 0 < B ∧ 0 < e ∧ ∀ A : ℕ, ∃ C : ℝ, ∀ R N : ℕ, 1 ≤ R → R ≤ N → ∀ x : ℤ,
    blockLaw.real {ω | ∃ y : ℤ, B * R ≤ |(y : ℝ) - x| ∧
      price (K - p) p Set.univ ω 0 R x y + flat K p ω R (N - R) y ≤
        flat K p ω 0 N x + R + e * |(y : ℝ) - x|} ≤ C / (R : ℝ) ^ A

/-- In the `R` units of time after `k`, best ways from `q` stay at a distance of at most `Y`.  The
same holds for a way over the place `z` at the time `k + t` that costs at most the rings of `z` in
the unit of time before `k + t` more. -/
def Stays (K p : ℝ) (ω : Blocks) (k R n : ℕ) (Y : ℝ) (q : ℤ) : Prop :=
  ∀ (t : ℕ) (z : ℤ) (ρ : ℝ), t ≤ R → (ρ ≤ 0 ∨ 1 ≤ t ∧ ρ ≤ ((ω (z, k + t - 1)).1 : ℝ)) →
    price (K - p) p Set.univ ω k t q z + flat K p ω (k + t) (R - t + n) z ≤
      flat K p ω k (R + n) q + ρ → |(z : ℝ) - q| ≤ Y

theorem summable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Summable fun u : ℤ ↦ Real.exp (-(c * |(u : ℝ)|)) := by
  have h1 : Summable fun n : ℕ ↦ Real.exp ((n : ℝ) * (-c)) :=
    Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hc)
  refine Summable.of_nat_of_neg (h1.congr fun n ↦ ?_) (h1.congr fun n ↦ ?_)
  · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    congr 1
    ring
  · rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
    congr 1
    ring

theorem heard_one (ω : Blocks) (z : ℤ) (k : ℕ) : heard ω z k 1 = ((ω (z, k)).1 : ℝ) := by
  unfold heard
  rw [Finset.sum_range_one, Nat.add_zero]

/-- With a small probability some clock near `q` or far away rings more often than it should. -/
theorem exists_many_rings_le {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (q : ℤ) (r : ℝ),
    blockLaw.real (⋃ z : ℤ, {ω | r + c * |(z : ℝ) - q| ≤ heard ω z k 1}) ≤ C * Real.exp (-r) := by
  obtain ⟨g, -, hg⟩ := exists_heard_tail
  obtain ⟨S, hS⟩ : ∃ S, S = ∑' u : ℤ, Real.exp (-(c * |(u : ℝ)|)) := ⟨_, rfl⟩
  have hs := summable_exp_neg_mul_abs hc
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact tsum_nonneg fun u ↦ (Real.exp_pos _).le
  refine ⟨Real.exp g * S, mul_nonneg (Real.exp_pos g).le hS0, fun k q r ↦ ?_⟩
  have h1 : ∀ z : ℤ, blockLaw {ω | r + c * |(z : ℝ) - q| ≤ heard ω z k 1} ≤
      ENNReal.ofReal (Real.exp g * Real.exp (-r) * Real.exp (-(c * |((z - q : ℤ) : ℝ)|))) := by
    intro z
    rw [← ofReal_measureReal (measure_ne_top blockLaw _)]
    refine ENNReal.ofReal_le_ofReal ((hg z k 1 (r + c * |(z : ℝ) - q|)).trans (le_of_eq ?_))
    rw [← Real.exp_add, ← Real.exp_add]
    refine congrArg Real.exp ?_
    push_cast
    ring
  have h2 : Summable fun z : ℤ ↦ Real.exp (-(c * |((z - q : ℤ) : ℝ)|)) :=
    (Equiv.subRight q).summable_iff.2 hs
  have h3 : ∑' z : ℤ, Real.exp (-(c * |((z - q : ℤ) : ℝ)|)) = S := by
    rw [hS]
    exact (Equiv.subRight q).tsum_eq fun u : ℤ ↦ Real.exp (-(c * |(u : ℝ)|))
  have h4 : 0 ≤ Real.exp g * Real.exp (-r) := (mul_pos (Real.exp_pos g) (Real.exp_pos _)).le
  have h5 : blockLaw (⋃ z : ℤ, {ω | r + c * |(z : ℝ) - q| ≤ heard ω z k 1}) ≤
      ENNReal.ofReal (Real.exp g * Real.exp (-r) * S) := by
    rw [← h3, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun z ↦ mul_nonneg h4 (Real.exp_pos _).le) (h2.mul_left _)]
    exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum h1)
  refine (ENNReal.toReal_le_of_le_ofReal (mul_nonneg h4 hS0) h5).trans (le_of_eq ?_)
  ring

/-- An exponentially small number times `R` is smaller than every power of `R`. -/
theorem mul_exp_neg_half_le (A : ℕ) {R : ℝ} (hR : 0 < R) :
    R * Real.exp (-(R / 2)) ≤ ((A + 1).factorial : ℝ) * 2 ^ (A + 1) / R ^ A := by
  have h0 : (0 : ℝ) < ((A + 1).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos (A + 1))
  have h1 := Real.pow_div_factorial_le_exp (R / 2) (half_pos hR).le (A + 1)
  rw [div_le_iff₀ h0] at h1
  have h2 : (R / 2) ^ (A + 1) * 2 ^ (A + 1) = R ^ (A + 1) := by
    rw [← mul_pow, div_mul_cancel₀ R two_ne_zero]
  have h3 : Real.exp (R / 2) * Real.exp (-(R / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : 0 ≤ (2 : ℝ) ^ (A + 1) * Real.exp (-(R / 2)) :=
    mul_nonneg (pow_nonneg zero_le_two _) (Real.exp_pos _).le
  rw [le_div_iff₀ (pow_pos hR A)]
  calc R * Real.exp (-(R / 2)) * R ^ A =
        (R / 2) ^ (A + 1) * (2 ^ (A + 1) * Real.exp (-(R / 2))) := by
          rw [← mul_assoc, h2]
          ring
    _ ≤ Real.exp (R / 2) * ((A + 1).factorial : ℝ) * (2 ^ (A + 1) * Real.exp (-(R / 2))) :=
        mul_le_mul_of_nonneg_right h1 h4
    _ = ((A + 1).factorial : ℝ) * 2 ^ (A + 1) * (Real.exp (R / 2) * Real.exp (-(R / 2))) := by ring
    _ = ((A + 1).factorial : ℝ) * 2 ^ (A + 1) := by rw [h3, mul_one]

/-- **Nearly best ways don't go far in a short time.** -/
theorem NearlyShortWays.stays_le (H : NearlyShortWays K p) (hp : 0 < p) (hpK : p < K) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ A : ℕ, ∃ C : ℝ, ∀ (R n k : ℕ) (q : ℤ), 1 ≤ R →
      blockLaw.real {ω | ¬ Stays K p ω k R n (Y * R) q} ≤ C / (R : ℝ) ^ A := by
  have ha : 0 ≤ K - p := (sub_pos.2 hpK).le
  have hK : 0 < K := hp.trans hpK
  obtain ⟨B, e, hB, he, h1⟩ := H
  obtain ⟨g, hg, h2⟩ := exists_heard_tail
  obtain ⟨d, hd⟩ : ∃ d, d = min (K - p) p := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact lt_min (sub_pos.2 hpK) hp
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = min (1 / (2 * (g + 2))) (e / (K + 1)) := ⟨_, rfl⟩
  have hg2 : 0 < 2 * (g + 2) := by linarith
  have hK1 : 0 < K + 1 := by linarith
  have hσ0 : 0 < σ := by
    rw [hσ]
    exact lt_min (one_div_pos.2 hg2) (div_pos he hK1)
  have hσ1 : σ * (2 * (g + 2)) ≤ 1 := (le_div_iff₀ hg2).1 (hσ.le.trans (min_le_left _ _))
  have hσ2 : σ * (K + 1) ≤ e := (le_div_iff₀ hK1).1 (hσ.le.trans (min_le_right _ _))
  have hσg : 0 ≤ σ * g := mul_nonneg hσ0.le hg
  have hσ3 : σ ≤ 1 := by linarith
  have hd2 : 0 < d / 2 := half_pos hd0
  have hc : 0 < σ * (d / 2) := mul_pos hσ0 hd2
  obtain ⟨S, hS, h3⟩ := exists_many_rings_le hc
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (g + 2 + K * B) / (d / 2) := ⟨_, rfl⟩
  have hKB : 0 < K * B := mul_pos hK hB
  refine ⟨Y, ?_, fun A ↦ ?_⟩
  · rw [hY]
    exact div_pos (by linarith) hd2
  obtain ⟨C, h4⟩ := h1 A
  refine ⟨(1 + S) * (((A + 1).factorial : ℝ) * 2 ^ (A + 1)) + C, fun R n k q hR ↦ ?_⟩
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hR0 : (0 : ℝ) < R := one_pos.trans_le hR1
  obtain ⟨E, hE⟩ : ∃ E : Set Blocks, E = {ω | ∃ y : ℤ, B * R ≤ |(y : ℝ) - q| ∧
      price (K - p) p Set.univ ω 0 R q y + flat K p ω R (R + n - R) y ≤
        flat K p ω 0 (R + n) q + R + e * |(y : ℝ) - q|} := ⟨_, rfl⟩
  have hcover : {ω | ¬ Stays K p ω k R n (Y * R) q} ⊆ {ω | (g + 1) * R ≤ heard ω q k R} ∪
      (shift 0 k ⁻¹' E ∪ ⋃ j ∈ Finset.range R, ⋃ z : ℤ,
        {ω | (R : ℝ) / 2 + σ * (d / 2) * |(z : ℝ) - q| ≤ heard ω z (k + j) 1}) := by
    intro ω hω
    by_contra hno
    have hω' : ¬ Stays K p ω k R n (Y * R) q := hω
    refine hω' fun t z ρ ht hρ hcost ↦ ?_
    have n1 : heard ω q k R < (g + 1) * R := not_le.1 fun h ↦ hno (Or.inl h)
    have n2 : ∀ y : ℤ, price (K - p) p Set.univ ω k R q y + flat K p ω (k + R) n y ≤
        flat K p ω k (R + n) q + R + e * |(y : ℝ) - q| → |(y : ℝ) - q| < B * R := by
      intro y hy
      by_contra h
      have s1 : price (K - p) p Set.univ (shift 0 k ω) 0 R q y =
          price (K - p) p Set.univ ω k R q y := by
        rw [price_shift_univ, Nat.zero_add, add_zero, add_zero]
      have s2 : flat K p (shift 0 k ω) R (R + n - R) y = flat K p ω (k + R) n y := by
        rw [flat_shift, add_zero, Nat.add_sub_cancel_left, Nat.add_comm R k]
      have s3 : flat K p (shift 0 k ω) 0 (R + n) q = flat K p ω k (R + n) q := by
        rw [flat_shift, Nat.zero_add, add_zero]
      have s4 : shift 0 k ω ∈ E := by
        rw [hE]
        refine ⟨y, not_lt.1 h, ?_⟩
        rw [s1, s2, s3]
        exact hy
      exact hno (Or.inr (Or.inl s4))
    have n3 : ∀ j < R, ((ω (z, k + j)).1 : ℝ) < (R : ℝ) / 2 + σ * (d / 2) * |(z : ℝ) - q| := by
      intro j hj
      rw [← heard_one]
      exact not_le.1 fun h ↦ hno (Or.inr (Or.inr (Set.mem_iUnion₂.2
        ⟨j, Finset.mem_range.2 hj, Set.mem_iUnion.2 ⟨z, h⟩⟩)))
    have hz0 : 0 ≤ |(z : ℝ) - q| := abs_nonneg _
    have hρ' : ρ ≤ (R : ℝ) / 2 + σ * (d / 2) * |(z : ℝ) - q| := by
      rcases hρ with h | ⟨h, h'⟩
      · exact h.trans (add_nonneg (half_pos hR0).le (mul_nonneg hc.le hz0))
      · have g1 := n3 (t - 1) (by omega)
        have g2 : k + (t - 1) = k + t - 1 := by omega
        rw [g2] at g1
        exact h'.trans g1.le
    obtain ⟨w, hw⟩ := exists_best hp hpK ω (k + t) (R - t) n z
    have hkR : k + t + (R - t) = k + R := by omega
    rw [hkR] at hw
    have a1 := price_add_le ha hp.le mem_all ω k t (R - t) q z w
    rw [Nat.add_sub_cancel' ht] at a1
    have a2 : price (K - p) p Set.univ ω k R q w + flat K p ω (k + R) n w ≤
        flat K p ω k (R + n) q + ρ := by linarith
    have a3 := flat_le_add hp hpK ω k R n q w
    have a4 := price_le_stay (z := q) (m := k) (n := R) ha hp.le
      (fun _ _ ↦ Set.mem_univ _ : ∀ j < R, (q, k + j) ∈ (Set.univ : Set (ℤ × ℕ))) ω q w
    rw [toll_self, zero_add] at a4
    have a5 := toll_le_sum_mul_abs hp.le hpK.le q w
    have a6 := (min_mul_le_toll (K - p) p q z).trans (toll_le_price ha hp.le mem_all ω k t q z)
    rw [← hd] at a6
    have a7 := price_nonneg (K - p) p Set.univ ω (k + t) (R - t) z w
    have a8 : σ * (d / 2 * |(z : ℝ) - q|) ≤ d / 2 * |(z : ℝ) - q| :=
      mul_le_of_le_one_left (mul_nonneg hd2.le hz0) hσ3
    have a9 : d / 2 * |(z : ℝ) - q| ≤ (g + 2) * R + K * |(w : ℝ) - q| := by linarith
    have a10 := mul_le_mul_of_nonneg_left a9 hσ0.le
    have a11 := mul_le_mul_of_nonneg_right hσ1 hR0.le
    have a12 := mul_le_mul_of_nonneg_right hσ2 (abs_nonneg ((w : ℝ) - q))
    have a13 := mul_nonneg hσ0.le (abs_nonneg ((w : ℝ) - q))
    have a14 : |(w : ℝ) - q| < B * R := n2 w (by linarith)
    have a15 := mul_le_mul_of_nonneg_left a14.le hK.le
    rw [hY, div_mul_eq_mul_div, le_div_iff₀ hd2]
    linarith
  have hD := mul_exp_neg_half_le A hR0
  have b1 : blockLaw.real {ω | (g + 1) * R ≤ heard ω q k R} ≤ R * Real.exp (-((R : ℝ) / 2)) := by
    refine (h2 q k R ((g + 1) * R)).trans ?_
    have g1 : Real.exp (g * R - (g + 1) * R) ≤ Real.exp (-((R : ℝ) / 2)) :=
      Real.exp_le_exp.2 (by linarith)
    exact g1.trans (le_mul_of_one_le_left (Real.exp_pos _).le hR1)
  have b2 : blockLaw.real (shift 0 k ⁻¹' E) ≤ C / (R : ℝ) ^ A := by
    have g1 : MeasurePreserving (shift 0 k) blockLaw blockLaw :=
      ⟨measurable_pi_iff.2 fun e ↦ measurable_pi_apply (e.1 + 0, e.2 + k), map_shift 0 k⟩
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (g1.measure_preimage_le E)).trans ?_
    have g2 := h4 R (R + n) hR (Nat.le_add_right R n) q
    rw [← hE] at g2
    exact g2
  have b3 : blockLaw.real (⋃ j ∈ Finset.range R, ⋃ z : ℤ,
      {ω | (R : ℝ) / 2 + σ * (d / 2) * |(z : ℝ) - q| ≤ heard ω z (k + j) 1}) ≤
        S * (R * Real.exp (-((R : ℝ) / 2))) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun j _ ↦ h3 (k + j) q ((R : ℝ) / 2)).trans (le_of_eq ?_))
    rw [Finset.card_range, nsmul_eq_mul]
    ring
  have b4 := mul_le_mul_of_nonneg_left hD (add_nonneg zero_le_one hS)
  calc blockLaw.real {ω | ¬ Stays K p ω k R n (Y * R) q} ≤
        R * Real.exp (-((R : ℝ) / 2)) + (C / (R : ℝ) ^ A +
          S * (R * Real.exp (-((R : ℝ) / 2)))) :=
        (measureReal_mono hcover (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
          (add_le_add b1 ((measureReal_union_le _ _).trans (add_le_add b2 b3))))
    _ = (1 + S) * (R * Real.exp (-((R : ℝ) / 2))) + C / (R : ℝ) ^ A := by ring
    _ ≤ (1 + S) * (((A + 1).factorial : ℝ) * 2 ^ (A + 1) / (R : ℝ) ^ A) + C / (R : ℝ) ^ A :=
        add_le_add b4 le_rfl
    _ = ((1 + S) * (((A + 1).factorial : ℝ) * 2 ^ (A + 1)) + C) / (R : ℝ) ^ A := by
        rw [← mul_div_assoc, ← add_div]

end KExclusionFlux.KExclusion.Price
