/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Excess
public import KExclusionFlux.KExclusion.Price.Scale

/-!
# The unit for excesses in a cone

Let `S n` be the largest root mean square of the excess of a way inside the cone, for all times up
to `n`.  By assumption it lies between two powers of `n`, with exponents between 0 and 1.  From a
good scale `n` (see `Scale`) put `R m = S n * gauge β ε n m`.  This is the *unit* for the time `m`:
no excess inside the cone is larger than `R m` in the mean square, and at the time `n` itself one of
them is as large (`Cone.exists_gauged`).  All later constants depend on the cone and on `β` and `ε`,
but not on `n` or `R`.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace KExclusionFlux.KExclusion.Price

variable {a b w lo hi β ε : ℝ} {g : ℝ → ℝ} {R : ℕ → ℝ}

/-! ### Directions inside the cone -/

theorem inner_div {d t : ℝ} (ht : 0 < t) (h : |d - (lo + hi) / 2 * t| ≤ (hi - lo) / 4 * t) :
    Inner lo hi (d / t) := by
  have e : d / t - (lo + hi) / 2 = (d - (lo + hi) / 2 * t) / t := by
    rw [sub_div, mul_div_cancel_right₀ _ ht.ne']
  unfold Inner
  rw [e, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  exact h

theorem Inner.abs_sub_mul_le {v t : ℝ} (h : Inner lo hi v) (ht : 0 ≤ t) :
    |v * t - (lo + hi) / 2 * t| ≤ (hi - lo) / 4 * t := by
  rw [← sub_mul, abs_mul, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_right h ht

theorem Inner.abs_lt_one {v : ℝ} (h : Inner lo hi v) (h₀ : lo < hi) (h₁ : -1 < lo) (h₂ : hi < 1) :
    |v| < 1 := by
  have h₃ := abs_le.1 h
  exact abs_lt.2 ⟨by linarith [h₃.1], by linarith [h₃.2]⟩

/-- Near every point inside the cone there is a whole number inside the cone. -/
theorem exists_int_inner {v t : ℝ} (h : Inner lo hi v) (ht : 0 < t) (h₁ : 4 ≤ (hi - lo) * t) :
    ∃ d : ℤ, Inner lo hi (d / t) ∧ |(d : ℝ) - v * t| ≤ 1 := by
  have h₂ := abs_le.1 (h.abs_sub_mul_le ht.le)
  rcases le_total ((lo + hi) / 2 * t) (v * t) with h₃ | h₃
  · have h₄ := Int.floor_le (v * t)
    have h₅ := Int.lt_floor_add_one (v * t)
    exact ⟨⌊v * t⌋, inner_div ht (abs_le.2 ⟨by linarith, by linarith [h₂.2]⟩),
      abs_le.2 ⟨by linarith, by linarith⟩⟩
  · have h₄ := Int.le_ceil (v * t)
    have h₅ := Int.ceil_lt_add_one (v * t)
    exact ⟨⌈v * t⌉, inner_div ht (abs_le.2 ⟨by linarith [h₂.1], by linarith⟩),
      abs_le.2 ⟨by linarith, by linarith⟩⟩

/-! ### The unit -/

/-- `R` is a unit for the excesses inside the cone. -/
structure Gauged (a b w lo hi β ε : ℝ) (R : ℕ → ℝ) : Prop where
  one_le : ∀ m, 1 ≤ m → 1 ≤ R m
  /-- The unit changes from one time to another at most by the gauge. -/
  le_mul : ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → R m ≤ R k * gauge β ε k m
  /-- Inside the cone the excess is at most the unit in the mean square. -/
  size : ∀ (m : ℕ) (y : ℤ), 1 ≤ m → Inner lo hi (y / m) →
    ∫ ω, excess a b w ω 0 m 0 y ^ 2 ∂blockLaw ≤ R m ^ 2

namespace Gauged

theorem pos (h : Gauged a b w lo hi β ε R) {m : ℕ} (hm : 1 ≤ m) : 0 < R m :=
  zero_lt_one.trans_le (h.one_le m hm)

/-- The unit for a shorter time. -/
theorem le_of_le (h : Gauged a b w lo hi β ε R) {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    R m ≤ R k * ((m : ℝ) / k) ^ (β - ε) := by
  have h₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have h₁ : (m : ℝ) ≤ k := by exact_mod_cast hmk
  have h₂ := h.le_mul k m (hm.trans hmk) hm
  rwa [gauge_of_le (h₀.trans_le h₁) h₀ h₁] at h₂

/-- The unit for a longer time. -/
theorem le_of_ge (h : Gauged a b w lo hi β ε R) {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    R m ≤ R k * ((m : ℝ) / k) ^ (β + ε) := by
  have h₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have h₁ : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have h₂ := h.le_mul k m hk (hk.trans hkm)
  rwa [gauge_of_ge h₀ (h₀.trans_le h₁) h₁] at h₂

/-- If `m ≤ x * k` with `x ≤ 1`, the unit for `m` is at most `x ^ (β - ε)` times that for `k`. -/
theorem le_mul_rpow (h : Gauged a b w lo hi β ε R) (hβ : 0 ≤ β - ε) {k m : ℕ} {x : ℝ} (hm : 1 ≤ m)
    (hmk : m ≤ k) (hx : (m : ℝ) ≤ x * k) : R m ≤ x ^ (β - ε) * R k := by
  have h₀ : (0 : ℝ) < k := by exact_mod_cast hm.trans hmk
  rw [mul_comm]
  exact (h.le_of_le hm hmk).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg m) h₀.le) ((div_le_iff₀ h₀).2 hx) hβ)
    (h.pos (hm.trans hmk)).le)

/-- The unit does not decrease. -/
theorem mono (h : Gauged a b w lo hi β ε R) (hβ : 0 ≤ β - ε) {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    R m ≤ R k := by
  have h₁ := h.le_mul_rpow hβ (x := 1) hm hmk (by
    rw [one_mul]
    exact_mod_cast hmk)
  rwa [Real.one_rpow, one_mul] at h₁

/-- If `m ≤ x * k` with `1 ≤ x`, the unit for `m` is at most `x ^ (β + ε)` times that for `k`. -/
theorem le_mul_rpow' (h : Gauged a b w lo hi β ε R) (hβ : 0 ≤ β - ε) (hε : 0 ≤ ε) {k m : ℕ} {x : ℝ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (h₁ : 1 ≤ x) (hx : (m : ℝ) ≤ x * k) : R m ≤ x ^ (β + ε) * R k := by
  have h₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have h₂ : 0 ≤ β + ε := by linarith
  rcases le_total k m with h₃ | h₃
  · rw [mul_comm]
    exact (h.le_of_ge hk h₃).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg m) h₀.le) ((div_le_iff₀ h₀).2 hx) h₂)
      (h.pos hk).le)
  · refine (h.mono hβ hm h₃).trans (le_mul_of_one_le_left (h.pos hk).le ?_)
    exact Real.one_le_rpow h₁ h₂

end Gauged

/-- **There are arbitrarily large times with a unit that is reached.** -/
theorem Cone.exists_gauged (h : Cone a b w lo hi g) : ∃ β ε : ℝ, 0 ≤ ε ∧ 0 < β - ε ∧ β + ε < 1 ∧
    ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ 1 ≤ n ∧ ∃ R : ℕ → ℝ, Gauged a b w lo hi β ε R ∧
      ∃ y : ℤ, Inner lo hi (y / n) ∧ ∫ ω, excess a b w ω 0 n 0 y ^ 2 ∂blockLaw = R n ^ 2 := by
  classical
  obtain ⟨C, hC'⟩ := h.size_le
  -- the exponents
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 31 / 60 := ⟨_, rfl⟩
  have hC : ∀ (n : ℕ) (y : ℤ), 1 ≤ n → Inner lo hi (y / n) →
      ∫ ω, excess a b w ω 0 n 0 y ^ 2 ∂blockLaw ≤ C * (n : ℝ) ^ (2 * p) := by
    have e : 2 * p = 31 / 30 := by
      rw [hp]
      norm_num
    rw [e]
    exact hC'
  have hp₃ : p < 1 := by
    rw [hp]
    norm_num
  obtain ⟨α₁, hα₁⟩ : ∃ x : ℝ, x = 1 / 4 := ⟨_, rfl⟩
  have hl : ∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (y : ℤ), 1 ≤ m ∧ m ≤ n ∧ Inner lo hi (y / m) ∧
      (n : ℝ) ^ (2 * α₁) ≤ ∫ ω, excess a b w ω 0 m 0 y ^ 2 ∂blockLaw := by
    have e : 2 * α₁ = 1 - 1 / 2 := by
      rw [hα₁]
      norm_num
    rw [e]
    exact h.size_ge (1 / 2) (by norm_num)
  have h₁₃ : 0 < α₁ := by
    rw [hα₁]
    norm_num
  have h₁₂ : α₁ < p := by
    rw [hα₁, hp]
    norm_num
  obtain ⟨α₂, hα₂⟩ : ∃ x : ℝ, x = (p + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ x : ℝ, x = min α₁ (1 - α₂) / 2 := ⟨_, rfl⟩
  have ht₁ : t ≤ α₁ / 2 := by
    rw [ht]
    exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have ht₂ : t ≤ (1 - α₂) / 2 := by
    rw [ht]
    exact div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  have ht₃ : 0 < t := by
    rw [ht]
    exact half_pos (lt_min h₁₃ (by linarith))
  obtain ⟨β, hβ⟩ : ∃ x : ℝ, x = (α₁ + α₂) / 2 := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ x : ℝ, x = (α₂ - α₁) / 2 + t := ⟨_, rfl⟩
  have e₁ : β - ε = α₁ - t := by
    rw [hβ, hε]
    ring
  have e₂ : β + ε = α₂ + t := by
    rw [hβ, hε]
    ring
  have hε₀ : 0 ≤ ε := by linarith
  have hβ₀ : 0 < β - ε := by linarith
  refine ⟨β, ε, hε₀, hβ₀, by linarith, fun N₀ ↦ ?_⟩
  -- the largest root mean square up to the time `n`
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℤ → ℝ, V = fun m y ↦ ∫ ω, excess a b w ω 0 m 0 y ^ 2 ∂blockLaw :=
    ⟨_, rfl⟩
  have hV₀ : ∀ m y, 0 ≤ V m y := fun m y ↦ by
    rw [hV]
    exact integral_nonneg fun ω ↦ sq_nonneg _
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℤ → ℝ, F = fun p ↦
      if 1 ≤ p.1 ∧ Inner lo hi (p.2 / p.1) then √(V p.1 p.2) else 0 := ⟨_, rfl⟩
  have hF₁ : ∀ (m : ℕ) (y : ℤ), 1 ≤ m → Inner lo hi (y / m) → F (m, y) = √(V m y) := by
    intro m y h₁ h₂
    rw [hF]
    exact if_pos ⟨h₁, h₂⟩
  have hF₂ : ∀ p, ¬ (1 ≤ p.1 ∧ Inner lo hi (p.2 / p.1)) → F p = 0 := by
    intro p h₁
    rw [hF]
    exact if_neg h₁
  have hne : ∀ n : ℕ, (Finset.range (n + 1) ×ˢ Finset.Icc (-(n : ℤ)) n).Nonempty := fun n ↦
    ⟨(0, 0), Finset.mem_product.2 ⟨Finset.mem_range.2 n.succ_pos, Finset.mem_Icc.2
      ⟨neg_nonpos.2 (Int.natCast_nonneg n), Int.natCast_nonneg n⟩⟩⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun n ↦
      (Finset.range (n + 1) ×ˢ Finset.Icc (-(n : ℤ)) n).sup' (hne n) F := ⟨_, rfl⟩
  have hS₀ : ∀ n, 0 ≤ S n := by
    intro n
    have h₁ : F (0, 0) = 0 := hF₂ _ fun h₂ ↦ absurd h₂.1 (by norm_num)
    rw [hS, ← h₁]
    exact Finset.le_sup' F (Finset.mem_product.2 ⟨Finset.mem_range.2 n.succ_pos, Finset.mem_Icc.2
      ⟨neg_nonpos.2 (Int.natCast_nonneg n), Int.natCast_nonneg n⟩⟩)
  have hS₁ : ∀ (n m : ℕ) (y : ℤ), 1 ≤ m → m ≤ n → Inner lo hi (y / m) → √(V m y) ≤ S n := by
    intro n m y h₁ h₂ h₃
    have h₄ : (0 : ℝ) < m := by exact_mod_cast h₁
    have h₅ := h₃.abs_lt_one h.lo_lt_hi h.neg_one_lt h.lt_one
    rw [abs_div, abs_of_pos h₄, div_lt_one h₄] at h₅
    have h₆ : |y| < (m : ℤ) := by exact_mod_cast h₅
    have h₇ := abs_lt.1 h₆
    rw [← hF₁ m y h₁ h₃, hS]
    exact Finset.le_sup' F (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
      Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩)
  -- the two bounds
  have low : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ α₁ ≤ S n := by
    filter_upwards [hl, eventually_ge_atTop 1] with n h₁ h₂
    obtain ⟨m, y, h₃, h₄, h₅, h₆⟩ := h₁
    have h₇ : (1 : ℝ) ≤ n := by exact_mod_cast h₂
    have h₈ : (0 : ℝ) ≤ n := zero_le_one.trans h₇
    refine ((Real.le_sqrt (Real.rpow_nonneg h₈ _) (hV₀ m y)).2 ?_).trans (hS₁ n m y h₃ h₄ h₅)
    rw [← Real.rpow_mul_natCast h₈, hV]
    refine le_trans (le_of_eq ?_) h₆
    rw [Nat.cast_ofNat, mul_comm]
  have t₁ : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α₂ - p)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have upp : ∀ᶠ n : ℕ in atTop, S n ≤ (n : ℝ) ^ α₂ := by
    filter_upwards [t₁.eventually_ge_atTop (√|C|), eventually_ge_atTop 1] with n h₁ h₂
    have h₇ : (1 : ℝ) ≤ n := by exact_mod_cast h₂
    have h₀ : (0 : ℝ) < n := zero_lt_one.trans_le h₇
    rw [hS]
    refine Finset.sup'_le _ _ fun q hq ↦ ?_
    by_cases h₃ : 1 ≤ q.1 ∧ Inner lo hi (q.2 / q.1)
    · have h₄ : (1 : ℝ) ≤ q.1 := by exact_mod_cast h₃.1
      have h₅ : (q.1 : ℝ) ≤ n := by
        have h₆ := Finset.mem_range.1 (Finset.mem_product.1 hq).1
        exact_mod_cast Nat.lt_succ_iff.1 h₆
      have h₆ : V q.1 q.2 ≤ |C| * ((q.1 : ℝ) ^ p) ^ 2 := by
        rw [hV, ← Real.rpow_mul_natCast (zero_le_one.trans h₄), Nat.cast_ofNat, mul_comm p]
        exact (hC q.1 q.2 h₃.1 h₃.2).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (Real.rpow_nonneg (zero_le_one.trans h₄) _))
      have h₈ : (0 : ℝ) ≤ (q.1 : ℝ) ^ p := Real.rpow_nonneg (zero_le_one.trans h₄) _
      have h₉ : (q.1 : ℝ) ^ p ≤ (n : ℝ) ^ p :=
        Real.rpow_le_rpow (zero_le_one.trans h₄) h₅ (by linarith)
      have e : (n : ℝ) ^ α₂ = (n : ℝ) ^ (α₂ - p) * (n : ℝ) ^ p := by
        rw [← Real.rpow_add h₀, sub_add_cancel]
      have h₁₀ : F q = √(V q.1 q.2) := hF₁ q.1 q.2 h₃.1 h₃.2
      rw [h₁₀, e]
      refine (Real.sqrt_le_sqrt h₆).trans ?_
      rw [Real.sqrt_mul (abs_nonneg C), Real.sqrt_sq h₈]
      exact mul_le_mul h₁ h₉ h₈ (Real.rpow_nonneg h₀.le _)
    · rw [hF₂ q h₃]
      exact Real.rpow_nonneg h₀.le _
  -- a good scale
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 low
  obtain ⟨n, hn, hn₁, hgood⟩ := exists_good_scale hS₀ hε₀ (by linarith : β - ε < α₁)
    (by linarith : α₂ < β + ε) low upp (max N₀ N₁)
  have hn₂ : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₂
  have hSn : (n : ℝ) ^ α₁ ≤ S n := hN₁ n ((le_max_right _ _).trans hn)
  have hSn₀ : 0 < S n := (Real.rpow_pos_of_pos hn₀ _).trans_le hSn
  have hSn₁ : (n : ℝ) ^ (β - ε) ≤ S n :=
    (Real.rpow_le_rpow_of_exponent_le hn₂ (by linarith)).trans hSn
  refine ⟨n, (le_max_left _ _).trans hn, hn₁, fun m ↦ S n * gauge β ε n m, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro m hm
    have h₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact (Real.one_le_rpow h₁ hβ₀.le).trans
      (rpow_le_mul_gauge hε₀ hn₀ (zero_lt_one.trans_le h₁) hSn₁)
  · intro k m hk hm
    have h₁ : (0 : ℝ) < k := by exact_mod_cast hk
    have h₂ : (0 : ℝ) < m := by exact_mod_cast hm
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (gauge_le_mul hε₀ hn₀ h₁ h₂) hSn₀.le
  · intro m y hm hy
    have h₁ := (hS₁ m m y hm le_rfl hy).trans (hgood m hm)
    have h₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2
    rw [Real.sq_sqrt (hV₀ m y), hV] at h₂
    exact h₂
  · obtain ⟨q, hq, hq₁⟩ := Finset.exists_mem_eq_sup' (hne n) F
    have h₁ : S n = F q := by
      rw [hS]
      exact hq₁
    have h₂ : 1 ≤ q.1 ∧ Inner lo hi (q.2 / q.1) := by
      by_contra h₃
      rw [hF₂ q h₃] at h₁
      exact hSn₀.ne' h₁
    have h₃ : F q = √(V q.1 q.2) := hF₁ q.1 q.2 h₂.1 h₂.2
    have h₄ : q.1 = n := by
      by_contra h₅
      have h₆ : q.1 < n :=
        lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hq).1)) h₅
      have h₇ := lt_of_good_scale hβ₀ hSn₀ hgood h₂.1 h₆
      rw [h₁, h₃] at h₇
      exact absurd (hS₁ q.1 q.1 q.2 h₂.1 le_rfl h₂.2) (not_le.2 h₇)
    rw [h₄] at h₂ h₃
    refine ⟨q.2, h₂.2, ?_⟩
    change ∫ ω, excess a b w ω 0 n 0 q.2 ^ 2 ∂blockLaw = (S n * gauge β ε n n) ^ 2
    rw [gauge_self hn₀, mul_one, h₁, h₃, Real.sq_sqrt (hV₀ n q.2), hV]

end KExclusionFlux.KExclusion.Price
