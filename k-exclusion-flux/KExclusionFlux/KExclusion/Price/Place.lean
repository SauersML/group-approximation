/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Chain
public import KExclusionFlux.KExclusion.Price.Flat
public import Mathlib.Analysis.PSeries

/-!
# A cheap way has a good step

Cut the time from `t` on into `I` slabs of the length `T`.  A way makes a step `d` in each slab.
Suppose that for each slab, each place and each step `d` with `|d| ≤ R₀` there is a good event.  It
depends on the clocks of the slab only and fails with probability at most `q₁`.  Suppose further
that on the good event only steps of a certain kind (`near`) cost less than `q`.

`blockLaw_no_good_step_le`: then it is unlikely that some way from a given place costs at most `Q`
in all slabs together, but has no slab with a good event, a step of this kind and `|d| ≤ R₀`.  The
bound is

`exp (θ * Q) * ((2 * R₀ + 1) * (exp (-θ * q) + q₁) + C * exp (-θ * κ * R₀ / 2)) ^ I`.

Here `κ` is the least price of a step to a neighbour, and `θ > 0` can be chosen.

`exists_best_places`: a best way to the flat end is somewhere at the beginning of each slab, and the
prices in the slabs add up.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

/-! ### Two sums over all steps -/

theorem tsum_near_le {R₀ : ℝ} (hR : 0 ≤ R₀) (q : ℝ≥0∞) :
    ∑' d : ℤ, (if |(d : ℝ)| ≤ R₀ then q else 0) ≤ ENNReal.ofReal (2 * R₀ + 1) * q := by
  have h1 : ∀ d ∉ Finset.Icc (-⌊R₀⌋) ⌊R₀⌋, (if |(d : ℝ)| ≤ R₀ then q else 0) = 0 := by
    intro d hd
    refine if_neg fun h2 ↦ hd (Finset.mem_Icc.2 ?_)
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    have h5 : -d ≤ ⌊R₀⌋ := Int.le_floor.2 (by rw [Int.cast_neg]; linarith)
    exact ⟨by omega, Int.le_floor.2 h4⟩
  rw [tsum_eq_sum h1]
  refine (Finset.sum_le_card_nsmul _ _ q fun d _ ↦ ?_).trans ?_
  · split_ifs
    · exact le_rfl
    · exact bot_le
  · rw [nsmul_eq_mul]
    refine mul_le_mul_left ?_ q
    rw [Int.card_Icc, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : 0 ≤ ⌊R₀⌋ := Int.floor_nonneg.2 hR
    have h3 : (((⌊R₀⌋ + 1 - -⌊R₀⌋).toNat : ℤ) : ℝ) = ((⌊R₀⌋ + 1 - -⌊R₀⌋ : ℤ) : ℝ) :=
      congrArg (fun k : ℤ ↦ (k : ℝ)) (Int.toNat_of_nonneg (by omega))
    rw [Int.cast_natCast] at h3
    rw [h3, Int.cast_sub, Int.cast_add, Int.cast_neg, Int.cast_one]
    have h4 := Int.floor_le R₀
    linarith

theorem exists_tsum_far_le {α : ℝ} (hα : 0 < α) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R₀ : ℝ, 0 ≤ R₀ →
    ∑' d : ℤ, (if |(d : ℝ)| ≤ R₀ then 0 else ENNReal.ofReal (Real.exp (-(α * |(d : ℝ)|)))) ≤
      ENNReal.ofReal (C * Real.exp (-(α / 2 * R₀))) := by
  have hs : Summable fun d : ℤ ↦ 1 / (d : ℝ) ^ 2 := Real.summable_one_div_int_pow.2 one_lt_two
  have h0 : ∀ d : ℤ, 0 ≤ 1 / (d : ℝ) ^ 2 := fun d ↦ by positivity
  refine ⟨8 / α ^ 2 * ∑' d : ℤ, 1 / (d : ℝ) ^ 2, mul_nonneg (by positivity) (tsum_nonneg h0),
    fun R₀ hR ↦ ?_⟩
  have h1 : ∀ d : ℤ, (if |(d : ℝ)| ≤ R₀ then 0 else ENNReal.ofReal (Real.exp (-(α * |(d : ℝ)|)))) ≤
      ENNReal.ofReal (8 / α ^ 2 * Real.exp (-(α / 2 * R₀)) * (1 / (d : ℝ) ^ 2)) := by
    intro d
    split_ifs with hd
    · exact bot_le
    · refine ENNReal.ofReal_le_ofReal ?_
      have h2 : R₀ < |(d : ℝ)| := not_le.1 hd
      have h3 : 0 < |(d : ℝ)| := hR.trans_lt h2
      obtain ⟨x, hx⟩ : ∃ x, x = α / 2 * |(d : ℝ)| := ⟨_, rfl⟩
      have hx0 : 0 < x := by
        rw [hx]
        exact mul_pos (half_pos hα) h3
      have h4 : x ^ 2 / 2 ≤ Real.exp x := by
        have h5 := Real.quadratic_le_exp_of_nonneg hx0.le
        linarith
      have h5 : Real.exp (-x) ≤ 2 / x ^ 2 := by
        rw [Real.exp_neg, ← inv_div]
        exact inv_anti₀ (by positivity) h4
      have h6 : 2 / x ^ 2 = 8 / α ^ 2 * (1 / (d : ℝ) ^ 2) := by
        have h7 : x ^ 2 = α ^ 2 / 4 * (d : ℝ) ^ 2 := by
          rw [hx, mul_pow, sq_abs]
          ring
        rw [h7]
        have h8 : (d : ℝ) ^ 2 ≠ 0 := by
          rw [← sq_abs]
          exact (pow_pos h3 2).ne'
        have h9 : α ^ 2 ≠ 0 := by positivity
        rw [div_eq_iff (mul_ne_zero (div_ne_zero h9 (by norm_num)) h8)]
        have h10 : 8 / α ^ 2 * α ^ 2 = 8 := div_mul_cancel₀ 8 h9
        have h11 : 1 / (d : ℝ) ^ 2 * (d : ℝ) ^ 2 = 1 := div_mul_cancel₀ 1 h8
        have h12 : 8 / α ^ 2 * (1 / (d : ℝ) ^ 2) * (α ^ 2 / 4 * (d : ℝ) ^ 2) =
            8 / α ^ 2 * α ^ 2 * (1 / (d : ℝ) ^ 2 * (d : ℝ) ^ 2) / 4 := by ring
        rw [h12, h10, h11]
        norm_num
      have h7 : Real.exp (-(α * |(d : ℝ)|)) = Real.exp (-x) * Real.exp (-x) := by
        rw [← Real.exp_add, hx]
        congr 1
        ring
      have h8 : Real.exp (-x) ≤ Real.exp (-(α / 2 * R₀)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [hx]
        exact mul_le_mul_of_nonneg_left h2.le (by positivity)
      rw [h7]
      calc Real.exp (-x) * Real.exp (-x) ≤
            Real.exp (-(α / 2 * R₀)) * (8 / α ^ 2 * (1 / (d : ℝ) ^ 2)) :=
            mul_le_mul h8 (h5.trans_eq h6) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = 8 / α ^ 2 * Real.exp (-(α / 2 * R₀)) * (1 / (d : ℝ) ^ 2) := by ring
  refine (ENNReal.tsum_le_tsum h1).trans_eq ?_
  have h2 : 0 ≤ 8 / α ^ 2 * Real.exp (-(α / 2 * R₀)) := by positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun d ↦ mul_nonneg h2 (h0 d)) (hs.mul_left _),
    tsum_mul_left]
  congr 1
  ring

/-! ### Chains without a good step -/

variable {a b κ : ℝ} {t T : ℕ} {R₀ q q₁ θ C : ℝ} {G : ℕ → ℤ → ℤ → Set Blocks} {near : ℤ → Prop}

/-- What a step costs at least.  The kind `true` is for steps that cost at least `q`. -/
noncomputable def stepCost (κ q : ℝ) (σ : ℤ × Bool) : ℝ :=
  if σ.2 then q else κ * |(σ.1 : ℝ)|

open scoped Classical in
/-- The event for a step: a short step is dear, or its good event fails.  A long step needs
nothing. -/
noncomputable def stepEvent (G : ℕ → ℤ → ℤ → Set Blocks) (R₀ : ℝ) (i : ℕ) (z : ℤ) (σ : ℤ × Bool) :
    Set Blocks :=
  if |(σ.1 : ℝ)| ≤ R₀ then (if σ.2 then univ else (G i z σ.1)ᶜ) else (if σ.2 then ∅ else univ)

section Steps

variable {d z : ℤ} {i : ℕ}

theorem stepCost_true : stepCost κ q (d, true) = q := by simp [stepCost]

theorem stepCost_false : stepCost κ q (d, false) = κ * |(d : ℝ)| := by simp [stepCost]

theorem stepEvent_near_true (h : |(d : ℝ)| ≤ R₀) : stepEvent G R₀ i z (d, true) = univ := by
  simp [stepEvent, h]

theorem stepEvent_near_false (h : |(d : ℝ)| ≤ R₀) :
    stepEvent G R₀ i z (d, false) = (G i z d)ᶜ := by
  simp [stepEvent, h]

theorem stepEvent_far_true (h : ¬ |(d : ℝ)| ≤ R₀) : stepEvent G R₀ i z (d, true) = ∅ := by
  simp [stepEvent, h]

theorem stepEvent_far_false (h : ¬ |(d : ℝ)| ≤ R₀) : stepEvent G R₀ i z (d, false) = univ := by
  simp [stepEvent, h]

end Steps

/-- The sum over all kinds of steps. -/
theorem tsum_stepEvent_le (hR : 0 ≤ R₀) (hθ : 0 < θ) (hκ : 0 < κ) (hq₁ : 0 ≤ q₁) (hC0 : 0 ≤ C)
    (hG : ∀ i z (d : ℤ), |(d : ℝ)| ≤ R₀ → blockLaw (G i z d)ᶜ ≤ ENNReal.ofReal q₁)
    (hC : ∑' d : ℤ, (if |(d : ℝ)| ≤ R₀ then 0 else
      ENNReal.ofReal (Real.exp (-(θ * κ * |(d : ℝ)|)))) ≤
        ENNReal.ofReal (C * Real.exp (-(θ * κ / 2 * R₀)))) (i : ℕ) (z : ℤ) :
    ∑' σ : ℤ × Bool, ENNReal.ofReal (Real.exp (-(θ * stepCost κ q σ))) *
      blockLaw (stepEvent G R₀ i z σ) ≤
        ENNReal.ofReal ((2 * R₀ + 1) * (Real.exp (-(θ * q)) + q₁) +
          C * Real.exp (-(θ * κ / 2 * R₀))) := by
  have h1 : ∀ d : ℤ, ∑' s : Bool, ENNReal.ofReal (Real.exp (-(θ * stepCost κ q (d, s)))) *
      blockLaw (stepEvent G R₀ i z (d, s)) ≤
        (if |(d : ℝ)| ≤ R₀ then ENNReal.ofReal (Real.exp (-(θ * q)) + q₁) else 0) +
          (if |(d : ℝ)| ≤ R₀ then 0 else ENNReal.ofReal (Real.exp (-(θ * κ * |(d : ℝ)|)))) := by
    intro d
    rw [tsum_fintype, Fintype.sum_bool, stepCost_true, stepCost_false]
    by_cases hd : |(d : ℝ)| ≤ R₀
    · rw [stepEvent_near_true hd, stepEvent_near_false hd, measure_univ, mul_one, if_pos hd,
        if_pos hd, add_zero, ENNReal.ofReal_add (Real.exp_pos _).le hq₁]
      refine add_le_add le_rfl ?_
      have h2 : ENNReal.ofReal (Real.exp (-(θ * (κ * |(d : ℝ)|)))) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
        have h3 := mul_nonneg hθ.le (mul_nonneg hκ.le (abs_nonneg (d : ℝ)))
        linarith
      exact (mul_le_mul' h2 (hG i z d hd)).trans_eq (one_mul _)
    · refine le_of_eq ?_
      rw [stepEvent_far_true hd, stepEvent_far_false hd, measure_empty, mul_zero, zero_add,
        measure_univ, mul_one, if_neg hd, if_neg hd, zero_add, mul_assoc θ κ]
  have h2 : 0 ≤ Real.exp (-(θ * q)) + q₁ := add_nonneg (Real.exp_pos _).le hq₁
  have h3 : 0 ≤ 2 * R₀ + 1 := by linarith
  have h4 : 0 ≤ C * Real.exp (-(θ * κ / 2 * R₀)) := mul_nonneg hC0 (Real.exp_pos _).le
  rw [ENNReal.tsum_prod']
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_add, ENNReal.ofReal_add (mul_nonneg h3 h2) h4, ENNReal.ofReal_mul h3]
  exact add_le_add (tsum_near_le hR _) hC

/-- **It is unlikely that a cheap way has no good step.** -/
theorem blockLaw_no_good_step_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hκ : 0 < κ) (hκa : κ ≤ a) (hκb : κ ≤ b)
    (hR : 0 ≤ R₀) (hθ : 0 < θ) (hq₁ : 0 ≤ q₁) (hC0 : 0 ≤ C)
    (hloc : ∀ (i : ℕ) (z d : ℤ) (ω ω' : Blocks), (∀ e : ℤ × ℕ, t + i * T ≤ e.2 →
      e.2 < t + (i + 1) * T → ω e = ω' e) → ω ∈ G i z d → ω' ∈ G i z d)
    (hG : ∀ i z (d : ℤ), |(d : ℝ)| ≤ R₀ → blockLaw (G i z d)ᶜ ≤ ENNReal.ofReal q₁)
    (hdear : ∀ (i : ℕ) (z d : ℤ), |(d : ℝ)| ≤ R₀ → ¬ near d → ∀ ω ∈ G i z d,
      q ≤ price a b univ ω (t + i * T) T z (z + d))
    (hC : ∑' d : ℤ, (if |(d : ℝ)| ≤ R₀ then 0 else
      ENNReal.ofReal (Real.exp (-(θ * κ * |(d : ℝ)|)))) ≤
        ENNReal.ofReal (C * Real.exp (-(θ * κ / 2 * R₀)))) (I : ℕ) (z : ℤ) (Q : ℝ) :
    blockLaw {ω | ∃ y : ℕ → ℤ, y 0 = z ∧
      ∑ i ∈ Finset.range I, price a b univ ω (t + i * T) T (y i) (y (i + 1)) ≤ Q ∧
        ∀ i < I, ¬ (|((y (i + 1) - y i : ℤ) : ℝ)| ≤ R₀ ∧ near (y (i + 1) - y i) ∧
          ω ∈ G i (y i) (y (i + 1) - y i))} ≤
      ENNReal.ofReal (Real.exp (θ * Q)) *
        ENNReal.ofReal ((2 * R₀ + 1) * (Real.exp (-(θ * q)) + q₁) +
          C * Real.exp (-(θ * κ / 2 * R₀))) ^ I := by
  classical
  refine (measure_mono ?_).trans (blockLaw_chain_le (go := fun u (σ : ℤ × Bool) ↦ u + σ.1)
    (c := stepCost κ q) (E := stepEvent G R₀) (t := t) (l := T) ?_
      (tsum_stepEvent_le hR hθ hκ hq₁ hC0 hG hC) I 0 z Q hθ.le)
  · rintro ω ⟨y, hy0, hyQ, hy⟩
    obtain ⟨s, hs⟩ : ∃ s : ℕ → ℤ × Bool, ∀ i, s i = (y (i + 1) - y i,
        decide (|((y (i + 1) - y i : ℤ) : ℝ)| ≤ R₀ ∧ ω ∈ G i (y i) (y (i + 1) - y i))) :=
      ⟨_, fun _ ↦ rfl⟩
    have hs1 : ∀ i, |((y (i + 1) - y i : ℤ) : ℝ)| ≤ R₀ ∧ ω ∈ G i (y i) (y (i + 1) - y i) →
        s i = (y (i + 1) - y i, true) := fun i h ↦
      (hs i).trans (congrArg (Prod.mk _) (decide_eq_true h))
    have hs0 : ∀ i, ¬ (|((y (i + 1) - y i : ℤ) : ℝ)| ≤ R₀ ∧ ω ∈ G i (y i) (y (i + 1) - y i)) →
        s i = (y (i + 1) - y i, false) := fun i h ↦
      (hs i).trans (congrArg (Prod.mk _) (decide_eq_false h))
    have hplace : ∀ i, chainPlace (fun u (σ : ℤ × Bool) ↦ u + σ.1) z s i = y i := by
      intro i
      induction i with
      | zero => exact hy0.symm
      | succ i ih =>
        have h1 : chainPlace (fun u (σ : ℤ × Bool) ↦ u + σ.1) z s (i + 1) =
            chainPlace (fun u (σ : ℤ × Bool) ↦ u + σ.1) z s i + (s i).1 := rfl
        rw [h1, ih, hs]
        exact add_sub_cancel (y i) (y (i + 1))
    refine ⟨s, fun i hi ↦ ?_, ?_⟩
    · rw [hplace, Nat.zero_add]
      by_cases h1 : |((y (i + 1) - y i : ℤ) : ℝ)| ≤ R₀
      · by_cases h2 : ω ∈ G i (y i) (y (i + 1) - y i)
        · rw [hs1 i ⟨h1, h2⟩, stepEvent_near_true h1]
          exact mem_univ ω
        · rw [hs0 i fun h3 ↦ h2 h3.2, stepEvent_near_false h1]
          exact h2
      · rw [hs0 i fun h3 ↦ h1 h3.1, stepEvent_far_false h1]
        exact mem_univ ω
    · refine (Finset.sum_le_sum fun i hi ↦ ?_).trans hyQ
      have hi' := Finset.mem_range.1 hi
      by_cases h1 : |((y (i + 1) - y i : ℤ) : ℝ)| ≤ R₀ ∧ ω ∈ G i (y i) (y (i + 1) - y i)
      · have h2 := hdear i (y i) (y (i + 1) - y i) h1.1 (fun h3 ↦ hy i hi' ⟨h1.1, h3, h1.2⟩) ω h1.2
        rw [add_sub_cancel] at h2
        rw [hs1 i h1, stepCost_true]
        exact h2
      · have h2 := min_mul_le_toll a b (y i) (y (i + 1))
        have h3 := toll_le_price ha hb mem_all ω (t + i * T) T (y i) (y (i + 1))
        rw [hs0 i h1, stepCost_false, Int.cast_sub]
        exact (mul_le_mul_of_nonneg_right (le_min hκa hκb) (abs_nonneg _)).trans (h2.trans h3)
  · rintro i u ⟨d, s⟩ ω ω' h hω
    by_cases h1 : |(d : ℝ)| ≤ R₀
    · cases s with
      | true =>
        rw [stepEvent_near_true h1]
        exact mem_univ ω'
      | false =>
        rw [stepEvent_near_false h1] at hω ⊢
        exact fun h2 ↦ hω (hloc i u d ω' ω (fun e h3 h4 ↦ (h e h3 h4).symm) h2)
    · cases s with
      | true =>
        rw [stepEvent_far_true h1] at hω
        exact absurd hω (notMem_empty ω)
      | false =>
        rw [stepEvent_far_false h1]
        exact mem_univ ω'

/-! ### The places of a best way -/

variable {K p : ℝ}

/-- **A best way to the flat end is somewhere at the beginning of each slab.** -/
theorem exists_best_places (hp : 0 < p) (hpK : p < K) (ω : Blocks) {k T I N : ℕ}
    (hN : k + I * T ≤ N) (z : ℤ) : ∃ y : ℕ → ℤ, y 0 = z ∧ ∀ i ≤ I,
      ∑ j ∈ Finset.range i, price (K - p) p univ ω (k + j * T) T (y j) (y (j + 1)) +
        flat K p ω (k + i * T) (N - (k + i * T)) (y i) = flat K p ω k (N - k) z := by
  have h1 : ∀ (i : ℕ) (u : ℤ), ∃ v : ℤ, i < I → price (K - p) p univ ω (k + i * T) T u v +
      flat K p ω (k + (i + 1) * T) (N - (k + (i + 1) * T)) v =
        flat K p ω (k + i * T) (N - (k + i * T)) u := by
    intro i u
    by_cases hi : i < I
    · obtain ⟨v, hv⟩ := exists_best hp hpK ω (k + i * T) T (N - (k + (i + 1) * T)) u
      have h2 : k + i * T + T = k + (i + 1) * T := by
        rw [Nat.succ_mul, Nat.add_assoc]
      have h3 : k + (i + 1) * T ≤ N :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right T hi) k).trans hN
      have h4 : T + (N - (k + (i + 1) * T)) = N - (k + i * T) := by omega
      rw [h2, h4] at hv
      exact ⟨v, fun _ ↦ hv⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose f hf using h1
  obtain ⟨y, hy0, hy⟩ : ∃ y : ℕ → ℤ, y 0 = z ∧ ∀ i, y (i + 1) = f i (y i) :=
    ⟨fun i ↦ Nat.rec (motive := fun _ ↦ ℤ) z (fun i u ↦ f i u) i, rfl, fun _ ↦ rfl⟩
  refine ⟨y, hy0, fun i ↦ ?_⟩
  induction i with
  | zero =>
    intro _
    rw [Finset.sum_range_zero, zero_add, Nat.zero_mul, Nat.add_zero, hy0]
  | succ i ih =>
    intro hi
    have h2 := ih (Nat.le_of_succ_le hi)
    have h3 := hf i (y i) hi
    rw [← hy i] at h3
    rw [Finset.sum_range_succ, ← h2]
    linarith

/-- A way over the places of all slabs costs at least as much as the best one. -/
theorem price_le_sum_slabs (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Blocks) (k T : ℕ) (y : ℕ → ℤ) (i : ℕ) :
    price a b univ ω k (i * T) (y 0) (y i) ≤
      ∑ j ∈ Finset.range i, price a b univ ω (k + j * T) T (y j) (y (j + 1)) := by
  induction i with
  | zero =>
    have h1 : price a b univ ω k 0 (y 0) (y 0) = toll a b (y 0) (y 0) := by
      unfold price
      rw [cost_zero, ENNReal.toReal_ofReal (toll_nonneg ha hb _ _)]
    rw [Finset.sum_range_zero, Nat.zero_mul]
    exact (h1.trans (toll_self a b (y 0))).le
  | succ i ih =>
    have h1 := price_add_le ha hb mem_all ω k (i * T) T (y 0) (y i) (y (i + 1))
    rw [Finset.sum_range_succ, Nat.succ_mul]
    linarith

end KExclusionFlux.KExclusion.Price
