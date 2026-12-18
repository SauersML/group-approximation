/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

/-!
# A scale from which a function looks like a power

Let `S n ≥ 0` lie between `n ^ α₁` and `n ^ α₂` for large `n`.  Nothing is known about how regular
`S` is.  Still there are arbitrarily large `n` from which `S` looks nearly like a power in both
directions (`exists_good_scale`): for all `m ≥ 1`

`S m ≤ S n * gauge β ε n m`, `gauge β ε n m = (m / n) ^ β * max (m / n) (n / m) ^ ε`,

as soon as `β - ε < α₁` and `α₂ < β + ε`.  The gauge is `(m / n) ^ (β - ε)` for `m ≤ n` and
`(m / n) ^ (β + ε)` for `m ≥ n`.

Proof.  The gauge is submultiplicative, `gauge k m ≤ gauge k n * gauge n m` (`gauge_le_mul`).  Given
`k`, let `n` be a place where `S m / gauge k m` is largest.  Then
`S m ≤ (S n / gauge k n) * gauge k m ≤ S n * gauge n m`.  And `n` goes to infinity with `k`, since
the quotient is at least `k ^ α₁` at `m = k`, and at most a constant times `k ^ (β - ε)` at any
fixed place.

The largest value of `S` up to such an `n` is `S n` itself, if `β - ε > 0` (`lt_of_good_scale`).
-/

@[expose] public section

set_option autoImplicit false

open Filter

namespace KExclusionFlux.KExclusion.Price

/-- How much a quantity may change from the scale `n` to the scale `m`. -/
noncomputable def gauge (β ε n m : ℝ) : ℝ :=
  (m / n) ^ β * max (m / n) (n / m) ^ ε

section Gauge

variable {β ε k n m : ℝ}

theorem gauge_pos (hn : 0 < n) (hm : 0 < m) : 0 < gauge β ε n m :=
  mul_pos (Real.rpow_pos_of_pos (div_pos hm hn) _)
    (Real.rpow_pos_of_pos (lt_max_of_lt_left (div_pos hm hn)) _)

theorem gauge_self (hn : 0 < n) : gauge β ε n n = 1 := by
  rw [gauge, div_self hn.ne', max_self, Real.one_rpow, Real.one_rpow, mul_one]

/-- **The gauge is submultiplicative.** -/
theorem gauge_le_mul (hε : 0 ≤ ε) (hk : 0 < k) (hn : 0 < n) (hm : 0 < m) :
    gauge β ε k m ≤ gauge β ε k n * gauge β ε n m := by
  have e₁ : m / k = n / k * (m / n) := by
    rw [div_mul_div_comm, mul_comm n m, mul_div_mul_right _ _ hn.ne']
  have e₂ : k / m = k / n * (n / m) := by
    rw [div_mul_div_comm, mul_comm n m, mul_div_mul_right _ _ hn.ne']
  have p₁ : 0 < n / k := div_pos hn hk
  have p₂ : 0 < m / n := div_pos hm hn
  have p₃ : 0 < k / n := div_pos hk hn
  have p₄ : 0 < n / m := div_pos hn hm
  have q₁ : 0 < max (n / k) (k / n) := lt_max_of_lt_left p₁
  have q₂ : 0 < max (m / n) (n / m) := lt_max_of_lt_left p₂
  have h₁ : max (m / k) (k / m) ≤ max (n / k) (k / n) * max (m / n) (n / m) := by
    refine max_le ?_ ?_
    · rw [e₁]
      exact mul_le_mul (le_max_left _ _) (le_max_left _ _) p₂.le q₁.le
    · rw [e₂]
      exact mul_le_mul (le_max_right _ _) (le_max_right _ _) p₄.le q₁.le
  have h₂ : max (m / k) (k / m) ^ ε ≤ max (n / k) (k / n) ^ ε * max (m / n) (n / m) ^ ε := by
    rw [← Real.mul_rpow q₁.le q₂.le]
    exact Real.rpow_le_rpow (lt_max_of_lt_left (div_pos hm hk)).le h₁ hε
  have h₃ : (m / k) ^ β = (n / k) ^ β * (m / n) ^ β := by
    rw [e₁, Real.mul_rpow p₁.le p₂.le]
  unfold gauge
  rw [h₃]
  refine (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (Real.rpow_nonneg p₁.le _)
    (Real.rpow_nonneg p₂.le _))).trans (le_of_eq ?_)
  ring

theorem inv_rpow_mul (hn : 0 < n) (hm : 0 < m) (β ε : ℝ) :
    (m / n) ^ β * (n / m) ^ ε = (m / n) ^ (β - ε) := by
  have h : 0 < m / n := div_pos hm hn
  rw [← inv_div m n, Real.inv_rpow h.le, Real.rpow_sub h]
  exact (div_eq_mul_inv _ _).symm

theorem gauge_of_le (hn : 0 < n) (hm : 0 < m) (h : m ≤ n) :
    gauge β ε n m = (m / n) ^ (β - ε) := by
  have h₁ : m / n ≤ n / m := ((div_le_one hn).2 h).trans ((one_le_div hm).2 h)
  rw [gauge, max_eq_right h₁, inv_rpow_mul hn hm]

theorem gauge_of_ge (hn : 0 < n) (hm : 0 < m) (h : n ≤ m) :
    gauge β ε n m = (m / n) ^ (β + ε) := by
  have h₁ : n / m ≤ m / n := ((div_le_one hm).2 h).trans ((one_le_div hn).2 h)
  rw [gauge, max_eq_left h₁, Real.rpow_add (div_pos hm hn)]

theorem rpow_le_gauge (hε : 0 ≤ ε) (hn : 0 < n) (hm : 0 < m) :
    (m / n) ^ (β - ε) ≤ gauge β ε n m := by
  rw [← inv_rpow_mul hn hm, gauge]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_pos hn hm).le (le_max_right _ _) hε)
    (Real.rpow_nonneg (div_pos hm hn).le _)

end Gauge

/-- **A good scale.** -/
theorem exists_good_scale {S : ℕ → ℝ} (hS : ∀ n, 0 ≤ S n) {α₁ α₂ β ε : ℝ} (hε : 0 ≤ ε)
    (h₁ : β - ε < α₁) (h₂ : α₂ < β + ε) (hl : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ α₁ ≤ S n)
    (hu : ∀ᶠ n : ℕ in atTop, S n ≤ (n : ℝ) ^ α₂) (N₀ : ℕ) :
    ∃ n : ℕ, N₀ ≤ n ∧ 1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → S m ≤ S n * gauge β ε n m := by
  -- a bound for the quotients at the places below `N₀`
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ m ∈ Finset.range N₀, S m * ((m : ℝ) ^ (β - ε))⁻¹ := ⟨_, rfl⟩
  have t₁ : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α₁ - (β - ε))) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 h₁)).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, ⟨hk₁, hk₂⟩, hk₃, hk₄⟩ := ((hl.and (t₁.eventually_gt_atTop Q)).and
    ((eventually_ge_atTop N₀).and (eventually_ge_atTop 1))).exists
  have hk : (0 : ℝ) < k := by exact_mod_cast hk₄
  have hSk : 0 < S k := (Real.rpow_pos_of_pos hk _).trans_le hk₁
  -- far out the quotient is smaller than at `k`
  have t₂ : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (β + ε - α₂)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 h₂)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((hu.and (t₂.eventually_gt_atTop ((k : ℝ) ^ (β + ε) / S k))).and (eventually_ge_atTop k))
  have far : ∀ m : ℕ, M ≤ m → S m / gauge β ε k m < S k := by
    intro m hm
    obtain ⟨⟨h₃, h₄⟩, h₅⟩ := hM m hm
    have hm₀ : (0 : ℝ) < m := by exact_mod_cast hk₄.trans h₅
    have h₅' : (k : ℝ) ≤ m := by exact_mod_cast h₅
    have hkp : 0 < (k : ℝ) ^ (β + ε) := Real.rpow_pos_of_pos hk _
    rw [div_lt_iff₀ (gauge_pos hk hm₀), gauge_of_ge hk hm₀ h₅', Real.div_rpow hm₀.le hk.le,
      mul_div_assoc', lt_div_iff₀ hkp]
    rw [div_lt_iff₀ hSk] at h₄
    have h₆ : (m : ℝ) ^ (β + ε) = (m : ℝ) ^ α₂ * (m : ℝ) ^ (β + ε - α₂) := by
      rw [← Real.rpow_add hm₀]
      congr 1
      ring
    have h₇ : 0 < (m : ℝ) ^ α₂ := Real.rpow_pos_of_pos hm₀ _
    calc S m * (k : ℝ) ^ (β + ε) ≤ (m : ℝ) ^ α₂ * (k : ℝ) ^ (β + ε) :=
          mul_le_mul_of_nonneg_right h₃ hkp.le
      _ < (m : ℝ) ^ α₂ * ((m : ℝ) ^ (β + ε - α₂) * S k) := mul_lt_mul_of_pos_left h₄ h₇
      _ = S k * (m : ℝ) ^ (β + ε) := by
          rw [h₆]
          ring
  -- the place of the largest quotient
  have hkI : k ∈ Finset.Icc 1 (max M k) := Finset.mem_Icc.2 ⟨hk₄, le_max_right _ _⟩
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 (max M k))
    (fun m : ℕ ↦ S m / gauge β ε k m) ⟨k, hkI⟩
  have hn₁ : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn₁
  have hkn : S k ≤ S n / gauge β ε k n := by
    have h₃ : S k / gauge β ε k k ≤ S n / gauge β ε k n := hmax k hkI
    rwa [gauge_self hk, div_one] at h₃
  have hall : ∀ m : ℕ, 1 ≤ m → S m / gauge β ε k m ≤ S n / gauge β ε k n := by
    intro m hm
    by_cases h : m ≤ max M k
    · exact hmax m (Finset.mem_Icc.2 ⟨hm, h⟩)
    · exact ((far m ((le_max_left M k).trans (not_le.1 h).le)).le).trans hkn
  refine ⟨n, ?_, hn₁, fun m hm ↦ ?_⟩
  · by_contra h
    have h₃ : n < N₀ := not_le.1 h
    have h₄ : (n : ℝ) ≤ k := by exact_mod_cast h₃.le.trans hk₃
    have hnp : 0 < (n : ℝ) ^ (β - ε) := Real.rpow_pos_of_pos hn₀ _
    have hkp : 0 < (k : ℝ) ^ (β - ε) := Real.rpow_pos_of_pos hk _
    have h₅ : S n * ((n : ℝ) ^ (β - ε))⁻¹ ≤ Q := by
      rw [hQ]
      exact Finset.single_le_sum (f := fun m : ℕ ↦ S m * ((m : ℝ) ^ (β - ε))⁻¹)
        (fun m _ ↦ mul_nonneg (hS m) (inv_nonneg.2 (Real.rpow_nonneg (Nat.cast_nonneg m) _)))
        (Finset.mem_range.2 h₃)
    have h₆ : S n / gauge β ε k n = S n * ((n : ℝ) ^ (β - ε))⁻¹ * (k : ℝ) ^ (β - ε) := by
      rw [gauge_of_le hk hn₀ h₄, Real.div_rpow hn₀.le hk.le, div_div_eq_mul_div, div_eq_mul_inv]
      ring
    have h₇ : (k : ℝ) ^ α₁ = (k : ℝ) ^ (α₁ - (β - ε)) * (k : ℝ) ^ (β - ε) := by
      rw [← Real.rpow_add hk, sub_add_cancel]
    have h₈ := hk₁.trans hkn
    rw [h₆, h₇] at h₈
    exact absurd ((le_of_mul_le_mul_right h₈ hkp).trans h₅) (not_le.2 hk₂)
  · have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
    have g₁ := gauge_pos (β := β) (ε := ε) hk hm₀
    have g₂ := gauge_pos (β := β) (ε := ε) hk hn₀
    have h₃ := (div_le_iff₀ g₁).1 (hall m hm)
    refine h₃.trans ((mul_le_mul_of_nonneg_left (gauge_le_mul hε hk hn₀ hm₀)
      (div_nonneg (hS n) g₂.le)).trans (le_of_eq ?_))
    rw [← mul_assoc, div_mul_cancel₀ _ g₂.ne']

/-- Below a good scale all values are smaller. -/
theorem lt_of_good_scale {S : ℕ → ℝ} {β ε : ℝ} (hβ : 0 < β - ε) {n : ℕ} (hSn : 0 < S n)
    (h : ∀ m : ℕ, 1 ≤ m → S m ≤ S n * gauge β ε n m) {m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    S m < S n := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have hn₀ : (0 : ℝ) < n := hm₀.trans hmn'
  refine (h m hm).trans_lt ?_
  rw [gauge_of_le hn₀ hm₀ hmn'.le]
  exact mul_lt_of_lt_one_right hSn
    (Real.rpow_lt_one (div_pos hm₀ hn₀).le ((div_lt_one hn₀).2 hmn') hβ)

/-- From a good scale the unit at any place is at least a power of the place. -/
theorem rpow_le_mul_gauge {β ε s n m : ℝ} (hε : 0 ≤ ε) (hn : 0 < n) (hm : 0 < m)
    (hs : n ^ (β - ε) ≤ s) : m ^ (β - ε) ≤ s * gauge β ε n m := by
  have h₁ : m ^ (β - ε) = n ^ (β - ε) * (m / n) ^ (β - ε) := by
    rw [← Real.mul_rpow hn.le (div_pos hm hn).le, mul_div_cancel₀ _ hn.ne']
  rw [h₁]
  exact mul_le_mul hs (rpow_le_gauge hε hn hm) (Real.rpow_nonneg (div_pos hm hn).le _)
    ((Real.rpow_nonneg hn.le _).trans hs)

end KExclusionFlux.KExclusion.Price
