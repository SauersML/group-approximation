/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Uniform

/-!
# The exponential bound for the Poisson side of the kernel

With a fixed radius `1 - c δ` the rescaled integral is at most a multiple of
`exp (-c z + |z| / 2)`, uniformly in the integer power `q = q₀ + z / δ`.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology Real

namespace FiniteRangeExclusion.Tasep

theorem gauss_factor_le {G δ g : ℝ} (hδ : 0 < δ) (hg : 0 < g) (hG : g ≤ δ ^ 2 * G) :
    Real.sqrt (π / (G / π ^ 2)) / (2 * π) ≤ δ * (Real.sqrt (π / g) / 2) := by
  have hG0 : 0 < G := pos_of_mul_pos_right (hg.trans_le hG) (sq_nonneg δ)
  have e3 : Real.sqrt (π / (G / π ^ 2)) = π * Real.sqrt (π / G) := by
    have : π / (G / π ^ 2) = π ^ 2 * (π / G) := by
      field_simp
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
  have e4 : π * Real.sqrt (π / G) / (2 * π) = Real.sqrt (π / G) / 2 := by
    field_simp
  have e5 : δ * Real.sqrt (π / g) = Real.sqrt (π / (g / δ ^ 2)) := by
    have : π / (g / δ ^ 2) = δ ^ 2 * (π / g) := by
      field_simp
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ.le]
  rw [e3, e4, ← mul_div_assoc, e5]
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num)
  refine div_le_div_of_nonneg_left Real.pi_pos.le (div_pos hg (pow_pos hδ 2)) ?_
  rw [div_le_iff₀ (pow_pos hδ 2), mul_comm]
  exact hG

/-- `x + x²/2 + x³/3 ≤ -log (1 - x)`. -/
theorem cubic_le_neg_log_one_sub {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    x + x ^ 2 / 2 + x ^ 3 / 3 ≤ -Real.log (1 - x) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, hx1⟩)
  have h3 := sum_le_hasSum (Finset.range 3)
    (fun i _ => div_nonneg (pow_nonneg hx _) (by positivity)) hs
  have e : ∑ i ∈ Finset.range 3, x ^ (i + 1) / ((i : ℝ) + 1) = x + x ^ 2 / 2 + x ^ 3 / 3 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [e] at h3
  exact h3

/-- The value at the saddle for an integer power. -/
theorem value_le_exp_int (p : ℕ) (q : ℤ) (t : ℝ) {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    (1 + x) ^ p * (1 - x) ^ q * Real.exp (-(t * x) / 2)
      ≤ Real.exp (-x * (t / 2 - p + q) - x ^ 2 * ((p : ℝ) + q) / 2
          + x ^ 3 * ((p : ℝ) - q) / 3 + |(q : ℝ)| * x ^ 4 / 2) := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 - x := by linarith
  have e1 : (1 + x) ^ p = Real.exp (p * Real.log (1 + x)) := by
    rw [Real.exp_nat_mul, Real.exp_log h1]
  have e2 : (1 - x) ^ q = Real.exp (q * Real.log (1 - x)) := by
    rw [mul_comm, ← Real.rpow_def_of_pos h2, Real.rpow_intCast]
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h3 := mul_le_mul_of_nonneg_left (log_one_add_le_cubic hx) (Nat.cast_nonneg (α := ℝ) p)
  have hl := cubic_le_neg_log_one_sub hx (by linarith)
  have hu := neg_log_one_sub_le_quartic hx hx2
  have h4 : (q : ℝ) * Real.log (1 - x)
      ≤ -(q * (x + x ^ 2 / 2 + x ^ 3 / 3)) + |(q : ℝ)| * x ^ 4 / 2 := by
    have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx 4
    rcases le_total 0 (q : ℝ) with hq | hq
    · have := mul_le_mul_of_nonneg_left (show Real.log (1 - x)
          ≤ -(x + x ^ 2 / 2 + x ^ 3 / 3) by linarith) hq
      have h5 : 0 ≤ |(q : ℝ)| * x ^ 4 := mul_nonneg (abs_nonneg _) hx4
      linarith
    · have := mul_le_mul_of_nonpos_left (show -(x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 2)
          ≤ Real.log (1 - x) by linarith) hq
      rw [abs_of_nonpos hq]
      linarith
  have e3 : -x * (t / 2 - p + q) - x ^ 2 * ((p : ℝ) + q) / 2 + x ^ 3 * ((p : ℝ) - q) / 3
      + |(q : ℝ)| * x ^ 4 / 2
      = p * (x - x ^ 2 / 2 + x ^ 3 / 3) + (-(q * (x + x ^ 2 / 2 + x ^ 3 / 3))
        + |(q : ℝ)| * x ^ 4 / 2) + -(t * x) / 2 := by ring
  rw [e3]
  linarith

set_option maxHeartbeats 1600000 in
/-- **The exponential bound.** -/
theorem exists_bound_core_exp {α : Type*} {l : Filter α} {δ t : α → ℝ} {p : α → ℕ}
    {q : α → ℤ} {T X D c : ℝ} (h : Scaling l δ p q t T X D) (hT : 0 < T) (hc1 : 1 ≤ c)
    (hc : T ≤ T * c + X) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, c * δ i ≤ 1 / 2 ∧ ∀ n : ℤ,
      (δ i)⁻¹ * ‖core (p i) (q i + n) (t i) (1 - c * δ i)‖
        ≤ M * Real.exp (-c * (δ i * n) + |δ i * n| / 2) := by
  have hc0 : 0 < c := by linarith
  set M0 : ℝ := c ^ 2 * (|X| + 1) + c ^ 3 * (2 * T + 1) + c ^ 4 * (2 * T + |X| + 2)
    + (c + 1) * (|D| + 1) with hM0
  refine ⟨Real.sqrt (π / T) / 2 * Real.exp M0, by positivity, ?_⟩
  have hcδ : Tendsto (fun i => c * δ i) l (𝓝 0) := by
    simpa using h.zero.const_mul c
  have hgap : ∀ᶠ i in l, T ≤ δ i ^ 2 * (t i / 2 - 2 * p i / (1 + c * δ i) ^ 2) := by
    have h1 : Tendsto (fun i => 2 * (δ i ^ 2 * (t i / 4 - p i))
        + 2 * (δ i ^ 3 * p i) * (c * (2 + c * δ i) / (1 + c * δ i) ^ 2)) l
        (𝓝 (2 * X + 2 * (T / 2) * (c * (2 + 0) / (1 + 0) ^ 2))) :=
      (h.two.const_mul 2).add ((h.pow.const_mul 2).mul
        (((hcδ.const_add 2).const_mul c).div ((hcδ.const_add 1).pow 2) (by norm_num)))
    have h2 : T < 2 * X + 2 * (T / 2) * (c * (2 + 0) / (1 + 0) ^ 2) := by
      have : 2 * (T / 2) * (c * (2 + 0) / (1 + 0) ^ 2) = 2 * (T * c) := by ring
      rw [this]
      linarith
    filter_upwards [h1.eventually_const_le h2, h.pos] with i hi hp
    have hne : 1 + c * δ i ≠ 0 := by
      have : 0 < c * δ i := mul_pos hc0 hp
      positivity
    refine hi.trans (le_of_eq ?_)
    field_simp
    ring
  have hsmall : ∀ᶠ i in l, c ^ 2 * δ i / 2 + c ^ 3 * δ i ^ 2 / 3 + c ^ 4 * δ i ^ 3 / 2
      ≤ 1 / 2 := by
    have := (((h.zero.const_mul (c ^ 2)).div_const 2).add
      (((h.zero.pow 2).const_mul (c ^ 3)).div_const 3)).add
      (((h.zero.pow 3).const_mul (c ^ 4)).div_const 2)
    refine this.eventually_le_const ?_
    norm_num
  have near1 : ∀ (f : α → ℝ) (x : ℝ), Tendsto f l (𝓝 x) → ∀ᶠ i in l, |f i - x| ≤ 1 := by
    intro f x hf
    filter_upwards [Metric.tendsto_nhds.1 hf 1 one_pos] with i hi
    exact (Real.dist_eq (f i) x ▸ hi).le
  filter_upwards [h.pos, hgap, hsmall, hcδ.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    h.zero.eventually_le_const one_pos, near1 _ _ h.time, near1 _ _ h.two, near1 _ _ h.one]
    with i hd hg hsm hx2 hd1 ht hX hD
  refine ⟨hx2, fun n => ?_⟩
  set x : ℝ := c * δ i with hx
  have hx0 : 0 ≤ x := (mul_pos hc0 hd).le
  have hg' : T ≤ δ i ^ 2 * (t i / 2 - 2 * p i / (2 - (1 - x)) ^ 2) := by
    have e : 2 - (1 - x) = 1 + x := by ring
    rwa [e]
  have hG0 : 0 < t i / 2 - 2 * p i / (2 - (1 - x)) ^ 2 :=
    pos_of_mul_pos_right (hT.trans_le hg') (sq_nonneg _)
  have h1 := norm_core_le_sqrt (p i) (q i + n) (t := t i) (r := 1 - x) (by linarith)
    (by linarith) hG0
  have h2 := gauss_factor_le hd hT hg'
  have e1 : 2 - (1 - x) = 1 + x := by ring
  have e2 : t i * (1 - x - 1) / 2 = -(t i * x) / 2 := by ring
  rw [e2] at h1
  rw [e1] at h1 h2
  have h3 := value_le_exp_int (p i) (q i + n) (t i) hx0 hx2
  have h4 := h1.trans (mul_le_mul h3 h2 (by positivity) (Real.exp_nonneg _))
  set D' : ℝ := δ i * (t i / 2 - p i + (q i + n : ℤ)) with hD'
  set X' : ℝ := δ i ^ 2 * (t i / 4 - p i) with hX'
  set τ : ℝ := δ i ^ 3 * t i with hτ
  have hexp : -x * (t i / 2 - p i + (q i + n : ℤ)) - x ^ 2 * ((p i : ℝ) + (q i + n : ℤ)) / 2
      + x ^ 3 * ((p i : ℝ) - (q i + n : ℤ)) / 3 + |((q i + n : ℤ) : ℝ)| * x ^ 4 / 2
      ≤ M0 + (-c * (δ i * n) + |δ i * n| / 2) := by
    have hq : ((q i + n : ℤ) : ℝ) = D' / δ i - τ / 4 / δ i ^ 3 - X' / δ i ^ 2 := by
      rw [hD', hX', hτ]
      field_simp
      ring
    have hp : (p i : ℝ) = τ / 4 / δ i ^ 3 - X' / δ i ^ 2 := by
      rw [hX', hτ]
      field_simp
      ring
    have ht' : t i = τ / δ i ^ 3 := by
      rw [hτ]
      field_simp
    have hτ1 := abs_le.1 ht
    have hτ0 : 0 ≤ τ := by
      have h5 : T ≤ δ i ^ 2 * (t i / 2) := by
        refine hg'.trans (mul_le_mul_of_nonneg_left (sub_le_self _ ?_) (sq_nonneg _))
        positivity
      have h6 : 0 < t i / 2 := pos_of_mul_pos_right (hT.trans_le h5) (sq_nonneg _)
      rw [hτ]
      exact mul_nonneg (pow_nonneg hd.le 3) (by linarith)
    have hXa : |X'| ≤ |X| + 1 := by
      have := abs_sub_abs_le_abs_sub X' X
      linarith
    have habs : |((q i + n : ℤ) : ℝ)| ≤ |D'| / δ i + τ / 4 / δ i ^ 3 + |X'| / δ i ^ 2 := by
      rw [hq]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_div, abs_of_pos hd]
      · rw [abs_of_nonneg (div_nonneg (by linarith) (pow_nonneg hd.le 3))]
      · rw [abs_div, abs_of_pos (pow_pos hd 2)]
    have h7 := mul_le_mul_of_nonneg_right habs (pow_nonneg hx0 4)
    have e3 : -x * (t i / 2 - p i + (q i + n : ℤ)) = -c * D' := by
      rw [hD', hx]; ring
    have e4 : -x ^ 2 * ((p i : ℝ) + (q i + n : ℤ)) / 2 = c ^ 2 * X' - c ^ 2 * δ i * D' / 2 := by
      rw [hp, hq, hx]
      field_simp
      ring
    have e5 : x ^ 3 * ((p i : ℝ) - (q i + n : ℤ)) / 3
        = c ^ 3 * τ / 6 - c ^ 3 * δ i ^ 2 * D' / 3 := by
      rw [hp, hq, hx]
      field_simp
      ring
    have e6 : (|D'| / δ i + τ / 4 / δ i ^ 3 + |X'| / δ i ^ 2) * x ^ 4
        = c ^ 4 * δ i ^ 3 * |D'| + c ^ 4 * δ i * τ / 4 + c ^ 4 * δ i ^ 2 * |X'| := by
      rw [hx]
      field_simp
    rw [e6] at h7
    have hD2 : D' = δ i * (t i / 2 - p i + q i) + δ i * n := by
      rw [hD']; push_cast; ring
    have hDa : |δ i * (t i / 2 - p i + q i)| ≤ |D| + 1 := by
      have := abs_sub_abs_le_abs_sub (δ i * (t i / 2 - p i + q i)) D
      linarith
    set D0 : ℝ := δ i * (t i / 2 - p i + q i) with hD0
    set z : ℝ := δ i * n with hz
    have hD'abs : |D'| ≤ |D0| + |z| := by
      rw [hD2]; exact abs_add_le _ _
    set E : ℝ := c ^ 2 * δ i / 2 + c ^ 3 * δ i ^ 2 / 3 + c ^ 4 * δ i ^ 3 / 2 with hE
    have hE0 : 0 ≤ E := by positivity
    have h8 : -(c ^ 2 * δ i * D' / 2) - c ^ 3 * δ i ^ 2 * D' / 3 + c ^ 4 * δ i ^ 3 * |D'| / 2
        ≤ E * |D'| := by
      have a1 := mul_le_mul_of_nonneg_left (neg_le_abs D')
        (show 0 ≤ c ^ 2 * δ i / 2 by positivity)
      have a2 := mul_le_mul_of_nonneg_left (neg_le_abs D')
        (show 0 ≤ c ^ 3 * δ i ^ 2 / 3 by positivity)
      rw [hE]
      linarith
    have h9 : E * |D'| ≤ |D0| / 2 + |z| / 2 := by
      refine (mul_le_mul hsm hD'abs (abs_nonneg _) (by norm_num)).trans_eq ?_
      ring
    have h10 : -c * D' ≤ c * |D0| - c * z := by
      have := mul_le_mul_of_nonneg_left (neg_le_abs D0) hc0.le
      rw [hD2]
      linarith
    have h11 : c ^ 2 * X' ≤ c ^ 2 * (|X| + 1) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hXa) (sq_nonneg _)
    have h12 : c ^ 3 * τ / 6 ≤ c ^ 3 * (2 * T + 1) := by
      have := mul_le_mul_of_nonneg_left (show τ ≤ 2 * T + 1 by linarith)
        (pow_nonneg hc0.le 3)
      have : 0 ≤ c ^ 3 * τ := mul_nonneg (pow_nonneg hc0.le 3) hτ0
      linarith
    have h13 : c ^ 4 * δ i * τ / 4 + c ^ 4 * δ i ^ 2 * |X'|
        ≤ c ^ 4 * (2 * T + |X| + 2) := by
      have a1 : δ i * τ ≤ 2 * T + 1 :=
        (mul_le_of_le_one_left hτ0 hd1).trans (by linarith)
      have a2 : δ i ^ 2 * |X'| ≤ |X| + 1 :=
        (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hd.le hd1)).trans hXa
      have a3 : δ i * τ / 4 + δ i ^ 2 * |X'| ≤ 2 * T + |X| + 2 := by
        have : 0 ≤ δ i * τ := mul_nonneg hd.le hτ0
        linarith
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a3 (pow_nonneg hc0.le 4))
      ring
    have h14 : (c + 1) * |D0| ≤ (c + 1) * (|D| + 1) :=
      mul_le_mul_of_nonneg_left hDa (by linarith)
    have h15 : 0 ≤ c ^ 4 * δ i * τ / 4 + c ^ 4 * δ i ^ 2 * |X'| := by
      have : 0 ≤ c ^ 4 * δ i * τ := mul_nonneg (by positivity) hτ0
      have : 0 ≤ c ^ 4 * δ i ^ 2 * |X'| := by positivity
      linarith
    have := abs_nonneg D0
    rw [e3, hM0]
    linarith
  have h5 := h4.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexp) (by positivity))
  rw [inv_mul_le_iff₀ hd]
  refine h5.trans_eq ?_
  rw [Real.exp_add]
  ring

end FiniteRangeExclusion.Tasep
