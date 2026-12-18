/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Near
public import KExclusionFlux.KExclusion.Price.Rate

/-!
# Cheap ways that stay in a region

A way with a low price can't go far.  So the probability that a price is lower than `s` hardly
depends on clocks far away.

* `lowProb_le_region`: if the region `A` has all clocks up to the distance `R` from the start, at
  the times of the way, and `s ≤ min a b * R`, then a way in `A` costs less than `s` at least with
  the probability `lowProb a b n (y - x) s`, which is about all clocks.
* `pow_le_chain`:  `q` such ways are put one after the other, each with the same step `Y`.  Their
  clocks are independent.  So the way in `A` to the end of this chain costs at most `q * s`, at
  least with the probability `lowProb a b n Y s ^ q`.
* `le_chain_rest`: the same with a rest at the end, a time in which the way stays where it is, and
  with steps to another end.

This is used for the statement (one) in Section 3 of the page
`k-exclusion-is-rough-at-every-density-proof` of this repository: "put blocks of a fixed length
along the chord".-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

variable {a b s : ℝ} {A B : Set (ℤ × ℕ)}

/-- Only the clocks at the times of a way matter. -/
theorem cost_le_of_time {ω : Blocks} {m : ℕ} (x : ℤ) (n : ℕ) :
    (∀ i k, m ≤ k → k < m + n → (i, k) ∈ A → (i, k) ∈ B) →
      ∀ y, cost a b B ω m n x y ≤ cost a b A ω m n x y := by
  induction n with
  | zero => exact fun _ y ↦ le_rfl
  | succ n ih =>
    intro h y
    rw [cost_succ a b B, cost_succ a b A]
    refine iInf_mono fun z ↦ add_le_add
      (ih (fun i k h1 h2 ↦ h i k h1 (h2.trans (Nat.lt_succ_self (m + n)))) z) ?_
    exact unitCost_le_unitCost
      (fun i hi ↦ h i (m + n) (Nat.le_add_right m n) (Nat.lt_succ_self (m + n)) hi) _ z y

/-- **A low price needs only the clocks nearby.** -/
theorem lowProb_le_region (ha : 0 ≤ a) (hb : 0 ≤ b) {m n R : ℕ} {x y : ℤ}
    (hs : s ≤ min a b * R)
    (hA : ∀ (j : ℤ) (t : ℕ), m ≤ t → t < m + n → |(j : ℝ) - x| ≤ R → (j, t) ∈ A) :
    lowProb a b n (y - x) s ≤ blockLaw.real {ω | price a b A ω m n x y < s} := by
  rw [← blockLaw_price_lt a b m n x y s]
  refine measureReal_mono fun ω hω ↦ ?_
  have h0 : price a b Set.univ ω m n x y < s := hω
  -- all clocks at other times are added to the region
  obtain ⟨A', hA'⟩ : ∃ A' : Set (ℤ × ℕ), A' = {e | m ≤ e.2 → e.2 < m + n → e ∈ A} := ⟨_, rfl⟩
  have h1 : ∀ e ∉ A', s ≤ toll a b x e.1 := by
    intro e he
    rw [hA'] at he
    have h2 : ¬ (m ≤ e.2 → e.2 < m + n → e ∈ A) := he
    push Not at h2
    obtain ⟨h3, h4, h5⟩ := h2
    have h6 : (R : ℝ) < |(e.1 : ℝ) - x| := by
      by_contra h7
      exact h5 (hA e.1 e.2 h3 h4 (not_lt.1 h7))
    exact (hs.trans (mul_le_mul_of_nonneg_left h6.le (le_min ha hb))).trans
      (min_mul_le_toll a b x e.1)
  have h2 : cost a b Set.univ ω m n x y < ENNReal.ofReal s :=
    (ENNReal.lt_ofReal_iff_toReal_lt
      (cost_ne_top (fun _ ↦ ⟨0, Set.mem_univ _⟩) ω m n x y)).2 h0
  have h3 : cost a b A' ω m n x y < ENNReal.ofReal s := by
    rcases min_le_iff.1 (min_le_cost ha hb h1 ω m n y) with h4 | h4
    · exact h4.trans_lt h2
    · exact absurd h2 (not_lt.2 h4)
  have h4 : cost a b A ω m n x y ≤ cost a b A' ω m n x y := by
    refine cost_le_of_time x n (fun i k h5 h6 h7 ↦ ?_) y
    rw [hA'] at h7
    have h8 : m ≤ k → k < m + n → (i, k) ∈ A := h7
    exact h8 h5 h6
  exact ENNReal.toReal_lt_of_lt_ofReal (h4.trans_lt h3)

/-- Prices at different times are independent. -/
theorem price_inter_eq {m n n' : ℕ} {x y y' z : ℤ} {S S' : Set ℝ} (hS : MeasurableSet S)
    (hS' : MeasurableSet S') :
    blockLaw.real ({ω | price a b A ω m n x y ∈ S} ∩ {ω | price a b A ω (m + n) n' y' z ∈ S'}) =
      blockLaw.real {ω | price a b A ω m n x y ∈ S} *
        blockLaw.real {ω | price a b A ω (m + n) n' y' z ∈ S'} := by
  have hd : Disjoint {e : ℤ × ℕ | e.2 < m + n} {e : ℤ × ℕ | m + n ≤ e.2} :=
    Set.disjoint_left.2 fun e (h1 : e.2 < m + n) (h2 : m + n ≤ e.2) ↦ absurd h1 (not_lt.2 h2)
  have h1 := blockLaw_inter hd
    (B := {ω | price a b A ω m n x y ∈ S})
    (B' := {ω | price a b A ω (m + n) n' y' z ∈ S'})
    (measurable_price a b A m n x y hS)
    (fun ω ω' h ↦ by
      have h2 := price_congr_time (a := a) (b := b) (A := A) (m := m) (n := n)
        (fun i k _ _ h3 ↦ h (i, k) h3) x y
      change price a b A ω m n x y ∈ S ↔ price a b A ω' m n x y ∈ S
      rw [h2])
    (measurable_price a b A (m + n) n' y' z hS')
    (fun ω ω' h ↦ by
      have h2 := price_congr_time (a := a) (b := b) (A := A) (m := m + n) (n := n')
        (fun i k _ h3 _ ↦ h (i, k) h3) y' z
      change price a b A ω (m + n) n' y' z ∈ S' ↔ price a b A ω' (m + n) n' y' z ∈ S'
      rw [h2])
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_mul] at h2
  exact h2

/-- **Cheap ways one after the other.** -/
theorem pow_le_chain (ha : 0 ≤ a) (hb : 0 ≤ b) (hA0 : ∀ k, ∃ i, (i, k) ∈ A) {m n R : ℕ} {z Y : ℤ}
    (hs : s ≤ min a b * R) (q : ℕ)
    (hA : ∀ i < q, ∀ (j : ℤ) (t : ℕ), m + i * n ≤ t → t < m + i * n + n →
      |(j : ℝ) - (z + i * Y : ℤ)| ≤ R → (j, t) ∈ A) :
    lowProb a b n Y s ^ q ≤
      blockLaw.real {ω | price a b A ω m (q * n) z (z + q * Y) ≤ q * s} := by
  induction q with
  | zero =>
    have h1 : {ω : Blocks | price a b A ω m (0 * n) z (z + (0 : ℕ) * Y) ≤ (0 : ℕ) * s} =
        Set.univ := by
      refine Set.eq_univ_of_forall fun ω ↦ ?_
      change price a b A ω m (0 * n) z (z + (0 : ℕ) * Y) ≤ (0 : ℕ) * s
      have h2 : price a b A ω m (0 * n) z (z + (0 : ℕ) * Y) = 0 := by
        rw [Nat.zero_mul, price_zero ha hb, Nat.cast_zero, zero_mul, add_zero, toll_self]
      exact h2.le.trans (le_of_eq (by rw [Nat.cast_zero, zero_mul]))
    rw [h1, pow_zero, probReal_univ]
  | succ q ih =>
    have h1 := ih fun i hi ↦ hA i (hi.trans (Nat.lt_succ_self q))
    have h2 := lowProb_le_region (a := a) (b := b) (m := m + q * n) (n := n) (x := z + q * Y)
      (y := z + q * Y + Y) ha hb hs (hA q (Nat.lt_succ_self q))
    rw [add_sub_cancel_left] at h2
    have h3 := price_inter_eq (a := a) (b := b) (A := A) (m := m) (n := q * n) (n' := n) (x := z)
      (y := z + q * Y) (y' := z + q * Y) (z := z + q * Y + Y) (S := Set.Iic (q * s))
      (S' := Set.Iio s) measurableSet_Iic measurableSet_Iio
    rw [pow_succ]
    refine (mul_le_mul h1 h2 measureReal_nonneg measureReal_nonneg).trans
      (h3.symm.le.trans (measureReal_mono fun ω hω ↦ ?_))
    have h4 : price a b A ω m (q * n) z (z + q * Y) ≤ q * s := hω.1
    have h5 : price a b A ω (m + q * n) n (z + q * Y) (z + q * Y + Y) < s := hω.2
    have h6 := price_add_le ha hb hA0 ω m (q * n) n z (z + q * Y) (z + q * Y + Y)
    have h7 : z + ((q + 1 : ℕ) : ℤ) * Y = z + q * Y + Y := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    change price a b A ω m ((q + 1) * n) z (z + ((q + 1 : ℕ) : ℤ) * Y) ≤ ((q + 1 : ℕ) : ℝ) * s
    rw [h7, Nat.add_mul, Nat.one_mul, Nat.cast_add, Nat.cast_one]
    linarith

/-- **Cheap ways one after the other, a rest, and steps to another end.** -/
theorem le_chain_rest (ha : 0 ≤ a) (hb : 0 ≤ b) (hA0 : ∀ k, ∃ i, (i, k) ∈ A) {m n R r R' : ℕ}
    {z Y y : ℤ} (hs : s ≤ min a b * R) (hR' : 1 ≤ min a b * R') (q : ℕ)
    (hA : ∀ i < q, ∀ (j : ℤ) (t : ℕ), m + i * n ≤ t → t < m + i * n + n →
      |(j : ℝ) - (z + i * Y : ℤ)| ≤ R → (j, t) ∈ A)
    (hA' : ∀ (j : ℤ) (t : ℕ), m + q * n ≤ t → t < m + q * n + r →
      |(j : ℝ) - (z + q * Y : ℤ)| ≤ R' → (j, t) ∈ A) {s' : ℝ}
    (hs' : q * s + 1 + toll a b (z + q * Y) y ≤ s') :
    lowProb a b n Y s ^ q * lowProb a b r 0 1 ≤
      blockLaw.real {ω | price a b A ω m (q * n + r) z y < s'} := by
  have h1 := pow_le_chain ha hb hA0 hs q hA
  have h2 := lowProb_le_region (a := a) (b := b) (m := m + q * n) (n := r) (x := z + q * Y)
    (y := z + q * Y) ha hb hR' hA'
  rw [sub_self] at h2
  have h3 := price_inter_eq (a := a) (b := b) (A := A) (m := m) (n := q * n) (n' := r) (x := z)
    (y := z + q * Y) (y' := z + q * Y) (z := z + q * Y) (S := Set.Iic (q * s))
    (S' := Set.Iio 1) measurableSet_Iic measurableSet_Iio
  refine (mul_le_mul h1 h2 measureReal_nonneg measureReal_nonneg).trans
    (h3.symm.le.trans (measureReal_mono fun ω hω ↦ ?_))
  have h4 : price a b A ω m (q * n) z (z + q * Y) ≤ q * s := hω.1
  have h5 : price a b A ω (m + q * n) r (z + q * Y) (z + q * Y) < 1 := hω.2
  have h6 := price_add_le ha hb hA0 ω m (q * n) r z (z + q * Y) (z + q * Y)
  have h7 := price_add_le ha hb hA0 ω m (q * n + r) 0 z (z + q * Y) y
  rw [price_zero ha hb, Nat.add_zero] at h7
  change price a b A ω m (q * n + r) z y < s'
  linarith

end KExclusionFlux.KExclusion.Price
