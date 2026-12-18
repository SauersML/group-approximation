/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Sums
public import KExclusionFlux.KExclusion.Price.Unit
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# High moments of large excesses

`Cone.exists_upper`: inside a cone every even moment of `max (excess) 0` is at most a constant times
the same power of the unit, although the unit is given by the second moment only.

Cut the way into `M` pieces of nearly the same time.  Their excesses are independent, and each has
the unit `(2 / M) ^ (β - ε) * R m` at most.  By the inequality for sums of independent variables
(`integral_sum_pow_le_of_nonneg`) the moment of order `q` for the time `m` is at most a constant
plus `const * M * (2 / M) ^ ((β - ε) * q)` times the moment for shorter times.  For
`q * (β - ε) > 1` this factor is below `1 / 2` if `M` is large.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open Finset (range)
open scoped Topology

namespace KExclusionFlux.KExclusion.Price

variable {a b w lo hi β ε : ℝ} {g : ℝ → ℝ} {R : ℕ → ℝ}

/-- `m` units of time in `M` parts that are nearly equal. -/
theorem exists_times (m : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∃ t : ℕ → ℕ, ∑ i ∈ range M, t i = m ∧ ∀ i, m / M ≤ t i ∧ t i ≤ m / M + 1 := by
  have hm : Monotone fun i ↦ i * m / M := fun i j hij ↦
    Nat.div_le_div_right (Nat.mul_le_mul_right m hij)
  refine ⟨fun i ↦ (i + 1) * m / M - i * m / M, ?_, fun i ↦ ?_⟩
  · have h := Finset.sum_range_tsub hm M
    refine h.trans ?_
    rw [Nat.mul_div_cancel_left m hM, Nat.zero_mul, Nat.zero_div, Nat.sub_zero]
  · obtain ⟨e, he⟩ : ∃ e, e = i * m / M := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, k = m / M := ⟨_, rfl⟩
    have h₁ : e * M ≤ i * m := by
      rw [he]
      exact Nat.div_mul_le_self _ _
    have h₂ : i * m < (e + 1) * M := (Nat.div_lt_iff_lt_mul hM).1 (by omega)
    have h₃ : k * M ≤ m := by
      rw [hk]
      exact Nat.div_mul_le_self _ _
    have h₄ : m < (k + 1) * M := (Nat.div_lt_iff_lt_mul hM).1 (by omega)
    have h₅ : (i + 1) * m = i * m + m := Nat.succ_mul i m
    have h₆ : e + k ≤ (i + 1) * m / M := by
      rw [Nat.le_div_iff_mul_le hM, h₅, Nat.add_mul]
      exact Nat.add_le_add h₁ h₃
    have h₇ : (i + 1) * m / M < e + k + 2 := by
      rw [Nat.div_lt_iff_lt_mul hM, h₅]
      have h₈ : (e + k + 2) * M = (e + 1) * M + (k + 1) * M := by ring
      rw [h₈]
      exact Nat.add_lt_add h₂ h₄
    change m / M ≤ (i + 1) * m / M - i * m / M ∧ (i + 1) * m / M - i * m / M ≤ m / M + 1
    rw [← he, ← hk]
    omega

/-- The pieces of time of a sequence are disjoint. -/
theorem sum_add_le_sum (t : ℕ → ℕ) {i j : ℕ} (h : i < j) :
    ∑ l ∈ range i, t l + t i ≤ ∑ l ∈ range j, t l := by
  rw [← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- Excesses in pieces of time one after the other are independent. -/
theorem iIndepFun_pieces (a b w : ℝ) (t : ℕ → ℕ) (x y : ℕ → ℤ) :
    iIndepFun (fun (i : ℕ) (ω : Blocks) ↦
      max (excess a b w ω (0 + ∑ l ∈ range i, t l) (t i) (x i) (y i)) 0) blockLaw := by
  refine iIndepFun_of_disjoint (A := fun i ↦ {e | ∑ l ∈ range i, t l ≤ e.2 ∧
    e.2 < ∑ l ∈ range i, t l + t i}) (fun i j hij ↦ ?_)
    (fun i ↦ (measurable_excess a b w _ _ _ _).max measurable_const) fun i ω ω' h ↦ ?_
  · refine Set.disjoint_left.2 fun e h₁ h₂ ↦ ?_
    have h₃ := h₁.1
    have h₄ := h₁.2
    have h₅ := h₂.1
    have h₆ := h₂.2
    rcases lt_or_gt_of_ne hij with h | h
    · have h₇ := sum_add_le_sum t h
      omega
    · have h₇ := sum_add_le_sum t h
      omega
  · have h₁ : excess a b w ω (0 + ∑ l ∈ range i, t l) (t i) (x i) (y i) =
        excess a b w ω' (0 + ∑ l ∈ range i, t l) (t i) (x i) (y i) :=
      excess_congr_time (fun j k h₂ h₃ ↦ h (j, k) ⟨(Nat.zero_add _).ge.trans h₂,
        h₃.trans_eq (by rw [Nat.zero_add])⟩) _ _
    change max _ _ = max _ _
    rw [h₁]

/-- One step of the induction: the moment for the time `m` from those for shorter times. -/
theorem Cone.upper_step (h : Cone a b w lo hi g) (hβ : 0 < β - ε) {r M m₀ : ℕ} {C : ℝ}
    (hM : 2 ≤ M) (hm₀ : 2 ≤ m₀) (hm₁ : 4 ≤ (hi - lo) * m₀) (hC : 0 ≤ C)
    (hR : Gauged a b w lo hi β ε R) {m : ℕ} (hm : M * m₀ ≤ m)
    (ih : ∀ (k : ℕ) (y : ℤ), 1 ≤ k → k < m → Inner lo hi (y / k) →
      ∫ ω, max (excess a b w ω 0 k 0 y) 0 ^ (2 * r + 2) ∂blockLaw ≤ C * R k ^ (2 * r + 2))
    {y : ℤ} (hy : Inner lo hi (y / m)) :
    ∫ ω, max (excess a b w ω 0 m 0 y) 0 ^ (2 * r + 2) ∂blockLaw ≤
      2 ^ (2 * r + 1) * (2 ^ (2 * r + 1) * (sumConst r + 1) * (2 * (M : ℝ) ^ (2 * r + 2) +
        M * (((2 / M : ℝ) ^ (β - ε)) ^ (2 * r + 2) * C)) + (max a b * M) ^ (2 * r + 2)) *
        R m ^ (2 * r + 2) := by
  have ha := h.a_pos.le
  have hb := h.b_pos.le
  have hM₁ : 1 ≤ M := by omega
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast hM₁
  have hd : 0 < hi - lo := sub_pos.2 h.lo_lt_hi
  obtain ⟨t, ht, htb⟩ := exists_times m hM₁
  -- the times of the pieces
  have k₁ : m₀ ≤ m / M := by
    rw [Nat.le_div_iff_mul_le hM₁, Nat.mul_comm]
    exact hm
  have k₂ : m / M * M ≤ m := Nat.div_mul_le_self _ _
  have k₃ : m / M * 2 ≤ m / M * M := Nat.mul_le_mul_left _ hM
  have hm' : 1 ≤ m := by omega
  have hm₂ : (0 : ℝ) < m := by exact_mod_cast hm'
  have t₁ : ∀ i, 1 ≤ t i := fun i ↦ by
    have := (htb i).1
    omega
  have t₂ : ∀ i, t i < m := fun i ↦ by
    have := (htb i).2
    omega
  have t₃ : ∀ i, (t i : ℝ) ≤ 2 / M * m := fun i ↦ by
    have h₁ : t i * M ≤ 2 * m := by
      have h₂ : t i * M ≤ (m / M * 2) * M := Nat.mul_le_mul_right M (by
        have := (htb i).2
        omega)
      have h₃ : (m / M * 2) * M = 2 * (m / M * M) := by ring
      omega
    rw [div_mul_eq_mul_div, le_div_iff₀ hM₀]
    exact_mod_cast h₁
  have t₄ : ∀ i, (0 : ℝ) < t i := fun i ↦ by exact_mod_cast t₁ i
  -- their numbers of steps
  have h₁ : ∀ i, ∃ d : ℤ, Inner lo hi (d / t i) ∧ |(d : ℝ) - y / m * t i| ≤ 1 := fun i ↦
    exists_int_inner hy (t₄ i) (hm₁.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast k₁.trans (htb i).1) hd.le))
  choose d hd₁ hd₂ using h₁
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℤ, z = fun j ↦ ∑ l ∈ range j, d l := ⟨_, rfl⟩
  have hz₀ : z 0 = 0 := by
    rw [hz]
    exact Finset.sum_range_zero _
  have hz₁ : ∀ i, z (i + 1) - z i = d i := fun i ↦ by
    rw [hz]
    change ∑ l ∈ range (i + 1), d l - ∑ l ∈ range i, d l = d i
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hz₂ : |(y : ℝ) - z M| ≤ M := by
    have e₁ : (y : ℝ) = ∑ i ∈ range M, (y : ℝ) / m * t i := by
      rw [← Finset.mul_sum, ← Nat.cast_sum, ht, div_mul_cancel₀ _ hm₂.ne']
    have e₂ : (z M : ℝ) = ∑ i ∈ range M, (d i : ℝ) := by
      rw [hz, Int.cast_sum]
    rw [abs_sub_comm, e₂]
    nth_rw 1 [e₁]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hd₂ i).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  -- the excesses of the pieces
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → Blocks → ℝ, Y = fun i ω ↦
      max (excess a b w ω (0 + ∑ l ∈ range i, t l) (t i) (z i) (z (i + 1))) 0 := ⟨_, rfl⟩
  have hYind : iIndepFun Y blockLaw := by
    rw [hY]
    exact iIndepFun_pieces a b w t z fun i ↦ z (i + 1)
  have hYm : ∀ i, HasMoments (Y i) := fun i ↦ by
    rw [hY]
    exact (hasMoments_excess ha hb w _ _ _ _).max_zero
  have hY₀ : ∀ i ω, 0 ≤ Y i ω := fun i ω ↦ by
    rw [hY]
    exact le_max_right _ _
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (2 / M : ℝ) ^ (β - ε) := ⟨_, rfl⟩
  have h2M : (0 : ℝ) ≤ 2 / M := div_nonneg zero_le_two hM₀.le
  have hθ₀ : 0 < θ := by
    rw [hθ]
    exact Real.rpow_pos_of_pos (div_pos two_pos hM₀) _
  have hθ₁ : θ ≤ 1 := by
    rw [hθ]
    exact Real.rpow_le_one h2M ((div_le_one hM₀).2 (by exact_mod_cast hM)) hβ.le
  have hRm := hR.pos hm'
  have hRm₁ := hR.one_le m hm'
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = θ * R m := ⟨_, rfl⟩
  have hρ₀ : 0 < ρ := by
    rw [hρ]
    exact mul_pos hθ₀ hRm
  have hρ₁ : ρ ≤ R m := by
    rw [hρ]
    exact mul_le_of_le_one_left hRm.le hθ₁
  have hRt : ∀ i, R (t i) ≤ ρ := fun i ↦ by
    rw [hρ, hθ]
    exact hR.le_mul_rpow hβ.le (t₁ i) (t₂ i).le (t₃ i)
  have law : ∀ i (F : ℝ → ℝ), Measurable F → ∫ ω, F (excess a b w ω (0 + ∑ l ∈ range i, t l) (t i)
      (z i) (z (i + 1))) ∂blockLaw = ∫ ω, F (excess a b w ω 0 (t i) 0 (d i)) ∂blockLaw := by
    intro i F hF
    have h₂ := ((identDistrib_excess a b w (0 + ∑ l ∈ range i, t l) (t i) (z i)
      (z (i + 1))).comp hF).integral_eq
    rw [hz₁] at h₂
    exact h₂
  have s₂ : ∀ i, ∫ ω, Y i ω ^ 2 ∂blockLaw ≤ ρ ^ 2 := by
    intro i
    have h₂ : ∫ ω, Y i ω ^ 2 ∂blockLaw ≤ ∫ ω, excess a b w ω (0 + ∑ l ∈ range i, t l) (t i)
        (z i) (z (i + 1)) ^ 2 ∂blockLaw := by
      refine integral_mono ((hYm i).integrable_pow 2)
        ((hasMoments_excess ha hb w _ _ _ _).integrable_pow 2) fun ω ↦ ?_
      rw [hY]
      refine sq_le_sq.2 ?_
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    refine h₂.trans ((law i (fun u ↦ u ^ 2) (measurable_id.pow_const 2)).le.trans ?_)
    exact (hR.size (t i) (d i) (t₁ i) (hd₁ i)).trans
      (pow_le_pow_left₀ (hR.pos (t₁ i)).le (hRt i) 2)
  have s₁ : ∀ i, ∫ ω, Y i ω ∂blockLaw ≤ ρ := by
    intro i
    have h₂ : ∫ ω, 2 * ρ * Y i ω ∂blockLaw ≤ ∫ ω, (Y i ω ^ 2 + ρ ^ 2) ∂blockLaw := by
      refine integral_mono ((hYm i).integrable.const_mul _)
        (((hYm i).integrable_pow 2).add (integrable_const _)) fun ω ↦ ?_
      change 2 * ρ * Y i ω ≤ Y i ω ^ 2 + ρ ^ 2
      linarith [two_mul_le_add_sq ρ (Y i ω)]
    rw [integral_const_mul, integral_add ((hYm i).integrable_pow 2) (integrable_const _),
      integral_const, probReal_univ, one_smul] at h₂
    have h₃ : 2 * ρ * ∫ ω, Y i ω ∂blockLaw ≤ 2 * ρ * ρ := by linarith [s₂ i, sq ρ]
    exact le_of_mul_le_mul_left h₃ (by linarith)
  have s₃ : ∀ i, ∫ ω, Y i ω ^ (2 * r + 2) ∂blockLaw ≤ C * ρ ^ (2 * r + 2) := by
    intro i
    have h₂ := law i (fun u ↦ max u 0 ^ (2 * r + 2))
      ((measurable_id.max measurable_const).pow_const _)
    have h₃ : ∫ ω, Y i ω ^ (2 * r + 2) ∂blockLaw =
        ∫ ω, max (excess a b w ω 0 (t i) 0 (d i)) 0 ^ (2 * r + 2) ∂blockLaw := by
      rw [hY]
      exact h₂
    rw [h₃]
    exact (ih (t i) (d i) (t₁ i) (t₂ i) (hd₁ i)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hR.pos (t₁ i)).le (hRt i) _) hC)
  -- the sum of the pieces
  have hsum := integral_sum_pow_le_of_nonneg hYind (fun i ↦ (hYm i).1) hY₀ (r := r)
    (fun i ↦ (hYm i).integrable_pow _) (range M)
  have card : ∀ c : ℝ, ∑ _i ∈ range M, c = M * c := fun c ↦ by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have u₁ : (∑ i ∈ range M, ∫ ω, Y i ω ∂blockLaw) ^ (2 * r + 2) ≤
      (M : ℝ) ^ (2 * r + 2) * R m ^ (2 * r + 2) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ integral_nonneg (hY₀ i)) ?_ _
    exact ((Finset.sum_le_sum fun i _ ↦ (s₁ i).trans hρ₁).trans (card _).le)
  have u₂ : (∑ i ∈ range M, ∫ ω, Y i ω ^ 2 ∂blockLaw) ^ (r + 1) ≤
      (M : ℝ) ^ (2 * r + 2) * R m ^ (2 * r + 2) := by
    have h₂ : ∑ i ∈ range M, ∫ ω, Y i ω ^ 2 ∂blockLaw ≤ (M * R m) ^ 2 := by
      refine ((Finset.sum_le_sum fun i _ ↦ (s₂ i).trans
        (pow_le_pow_left₀ hρ₀.le hρ₁ 2)).trans (card _).le).trans ?_
      rw [mul_pow, sq (M : ℝ), mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg hM₀.le (sq_nonneg _)) (by exact_mod_cast hM₁)
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦
      integral_nonneg fun ω ↦ sq_nonneg _) h₂ _).trans (le_of_eq ?_)
    rw [← pow_mul, ← mul_pow, show 2 * (r + 1) = 2 * r + 2 by ring]
  have u₃ : ∑ i ∈ range M, ∫ ω, Y i ω ^ (2 * r + 2) ∂blockLaw ≤
      M * (θ ^ (2 * r + 2) * C) * R m ^ (2 * r + 2) := by
    refine ((Finset.sum_le_sum fun i _ ↦ s₃ i).trans (card _).le).trans (le_of_eq ?_)
    rw [hρ, mul_pow]
    ring
  -- the whole way
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max a b * M := ⟨_, rfl⟩
  have hB₀ : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg (ha.trans (le_max_left a b)) hM₀.le
  have pw : ∀ ω, max (excess a b w ω 0 m 0 y) 0 ≤ ∑ i ∈ range M, Y i ω + B := by
    intro ω
    have h₂ := excess_sum_le ha hb w ω 0 t z M
    rw [ht, hz₀] at h₂
    have h₃ : ∑ i ∈ range M, excess a b w ω (0 + ∑ l ∈ range i, t l) (t i) (z i) (z (i + 1)) ≤
        ∑ i ∈ range M, Y i ω := Finset.sum_le_sum fun i _ ↦ by
      rw [hY]
      exact le_max_left _ _
    have h₄ := price_le_add_toll ha hb exists_mem_univ ω 0 m 0 (z M) y
    have h₅ := (toll_le_mul_abs ha hb (z M) y).trans
      (mul_le_mul_of_nonneg_left hz₂ (ha.trans (le_max_left a b)))
    rw [← hB] at h₅
    refine max_le ?_ (add_nonneg (Finset.sum_nonneg fun i _ ↦ hY₀ i ω) hB₀)
    unfold excess at h₂ h₃ ⊢
    linarith
  have hmom : HasMoments fun ω ↦ ∑ i ∈ range M, Y i ω := HasMoments.sum _ fun i _ ↦ hYm i
  have fin : ∫ ω, max (excess a b w ω 0 m 0 y) 0 ^ (2 * r + 2) ∂blockLaw ≤
      2 ^ (2 * r + 1) * (∫ ω, (∑ i ∈ range M, Y i ω) ^ (2 * r + 2) ∂blockLaw +
        B ^ (2 * r + 2)) := by
    have h₂ : ∫ ω, max (excess a b w ω 0 m 0 y) 0 ^ (2 * r + 2) ∂blockLaw ≤ ∫ ω,
        2 ^ (2 * r + 1) * ((∑ i ∈ range M, Y i ω) ^ (2 * r + 2) + B ^ (2 * r + 2)) ∂blockLaw := by
      refine integral_mono ((hasMoments_excess ha hb w 0 m 0 y).max_zero.integrable_pow _)
        (((hmom.integrable_pow _).add (integrable_const _)).const_mul _) fun ω ↦ ?_
      exact (pow_le_pow_left₀ (le_max_right _ _) (pw ω) _).trans
        (add_pow_le (Finset.sum_nonneg fun i _ ↦ hY₀ i ω) hB₀ (2 * r + 2))
    rwa [integral_const_mul, integral_add (hmom.integrable_pow _) (integrable_const _),
      integral_const, probReal_univ, one_smul] at h₂
  refine fin.trans ?_
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = R m ^ (2 * r + 2) := ⟨_, rfl⟩
  have hP₁ : 1 ≤ P := by
    rw [hP]
    exact one_le_pow₀ hRm₁
  have hK : 0 ≤ 2 ^ (2 * r + 1) * (sumConst r + 1) :=
    mul_nonneg (pow_nonneg zero_le_two _) (by linarith [sumConst_nonneg r])
  have hBq : B ^ (2 * r + 2) ≤ B ^ (2 * r + 2) * P :=
    le_mul_of_one_le_right (pow_nonneg hB₀ _) hP₁
  have h₆ := hsum.2.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add u₁ u₂) u₃) hK)
  rw [← hP] at h₆
  rw [← hθ, ← hB, ← hP, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg zero_le_two _)
  refine (add_le_add h₆ hBq).trans (le_of_eq ?_)
  ring

/-- For `q * γ > 1` enough pieces make the factor of the induction small. -/
theorem exists_pieces (c : ℝ) {γ : ℝ} {q : ℕ} (h : 1 < q * γ) (M₀ : ℕ) :
    ∃ M : ℕ, 2 ≤ M ∧ M₀ ≤ M ∧ c * (M * ((2 / M : ℝ) ^ γ) ^ q) ≤ 1 / 2 := by
  have t₁ : Tendsto (fun x : ℝ ↦ x ^ (-(q * γ - 1))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have t₂ := ((t₁.comp tendsto_natCast_atTop_atTop).const_mul (c * 2 ^ (γ * q)))
  rw [mul_zero] at t₂
  obtain ⟨M, h₁, h₂⟩ := ((t₂.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).and
    (eventually_ge_atTop (max 2 M₀))).exists
  have h₃ : 2 ≤ M := (le_max_left _ _).trans h₂
  refine ⟨M, h₃, (le_max_right _ _).trans h₂, le_trans (le_of_eq ?_) h₁.le⟩
  have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have e₁ : ((2 / M : ℝ) ^ γ) ^ q = 2 ^ (γ * q) * ((M : ℝ) ^ (γ * q))⁻¹ := by
    rw [← Real.rpow_mul_natCast (div_nonneg zero_le_two hM.le), Real.div_rpow zero_le_two hM.le,
      div_eq_mul_inv]
  have e₂ : (M : ℝ) ^ (-(q * γ - 1)) = M * ((M : ℝ) ^ (γ * q))⁻¹ := by
    rw [neg_sub, Real.rpow_sub hM, Real.rpow_one, div_eq_mul_inv, mul_comm (q : ℝ) γ]
  change _ = c * 2 ^ (γ * q) * (M : ℝ) ^ (-(q * γ - 1))
  rw [e₁, e₂]
  ring

/-- **High moments of large excesses.** -/
theorem Cone.exists_upper (h : Cone a b w lo hi g) (hβ : 0 < β - ε) {r : ℕ}
    (hr : 1 < ((2 * r + 2 : ℕ) : ℝ) * (β - ε)) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ R : ℕ → ℝ, Gauged a b w lo hi β ε R → ∀ (m : ℕ) (y : ℤ), 1 ≤ m → Inner lo hi (y / m) →
        ∫ ω, max (excess a b w ω 0 m 0 y) 0 ^ (2 * r + 2) ∂blockLaw ≤ C * R m ^ (2 * r + 2) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ (2 * r + 1) * (sumConst r + 1) := ⟨_, rfl⟩
  have hK₀ : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (pow_nonneg zero_le_two _) (by linarith [sumConst_nonneg r])
  obtain ⟨M, hM, -, hM₁⟩ := exists_pieces (2 ^ (2 * r + 1) * K) hr 0
  have hd : 0 < hi - lo := sub_pos.2 h.lo_lt_hi
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (4 / (hi - lo) + 2)
  have hm₁ : 4 ≤ (hi - lo) * m₀ := by
    have h₁ : 4 / (hi - lo) ≤ m₀ := by linarith
    rwa [div_le_iff₀ hd, mul_comm] at h₁
  have hm₂ : 2 ≤ m₀ := by
    have h₁ : (2 : ℝ) ≤ m₀ := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hd]
    exact_mod_cast h₁
  have hB₀ : 0 ≤ max a b * (M : ℝ) :=
    mul_nonneg (h.a_pos.le.trans (le_max_left a b)) (Nat.cast_nonneg M)
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 2 ^ (2 * r + 1) * (K * (2 * (M : ℝ) ^ (2 * r + 2)) +
      (max a b * M) ^ (2 * r + 2)) := ⟨_, rfl⟩
  have hC₂₀ : 0 ≤ C₂ := by
    rw [hC₂]
    exact mul_nonneg (pow_nonneg zero_le_two _) (add_nonneg
      (mul_nonneg hK₀ (mul_nonneg zero_le_two (pow_nonneg (Nat.cast_nonneg M) _)))
      (pow_nonneg hB₀ _))
  -- the finitely many short ways
  obtain ⟨I, hI⟩ : ∃ I : ℕ → ℤ → ℝ, I = fun m y ↦
      ∫ ω, max (excess a b w ω 0 m 0 y) 0 ^ (2 * r + 2) ∂blockLaw := ⟨_, rfl⟩
  have hI₀ : ∀ m y, 0 ≤ I m y := fun m y ↦ by
    rw [hI]
    exact integral_nonneg fun ω ↦ pow_nonneg (le_max_right _ _) _
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, C₃ = ∑ m ∈ range (M * m₀), ∑ y ∈ Finset.Icc (-(m : ℤ)) m, I m y :=
    ⟨_, rfl⟩
  have hC₃₀ : 0 ≤ C₃ := by
    rw [hC₃]
    exact Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun y _ ↦ hI₀ m y
  have hC₀ : 0 ≤ 2 * C₂ + C₃ := by linarith
  refine ⟨2 * C₂ + C₃, hC₀, fun R hR m ↦ ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y hm hy
    have hP₁ : 1 ≤ R m ^ (2 * r + 2) := one_le_pow₀ (hR.one_le m hm)
    rcases lt_or_ge m (M * m₀) with h₁ | h₁
    · have h₂ : (0 : ℝ) < m := by exact_mod_cast hm
      have h₃ := hy.abs_lt_one h.lo_lt_hi h.neg_one_lt h.lt_one
      rw [abs_div, abs_of_pos h₂, div_lt_one h₂] at h₃
      have h₄ : |y| < (m : ℤ) := by exact_mod_cast h₃
      have h₅ := abs_lt.1 h₄
      have h₆ : I m y ≤ C₃ := by
        rw [hC₃]
        refine (Finset.single_le_sum (f := fun y ↦ I m y) (fun y _ ↦ hI₀ m y)
          (Finset.mem_Icc.2 ⟨h₅.1.le, h₅.2.le⟩)).trans ?_
        exact Finset.single_le_sum (f := fun m : ℕ ↦ ∑ y ∈ Finset.Icc (-(m : ℤ)) m, I m y)
          (fun m _ ↦ Finset.sum_nonneg fun y _ ↦ hI₀ m y) (Finset.mem_range.2 h₁)
      rw [hI] at h₆
      have h₇ : C₃ ≤ 2 * C₂ + C₃ := by linarith
      exact h₆.trans (h₇.trans (le_mul_of_one_le_right hC₀ hP₁))
    · refine (h.upper_step hβ hM hm₂ hm₁ hC₀ hR h₁ (fun k y hk hkm hy ↦ ih k hkm y hk hy)
        hy).trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hP₁))
      rw [← hK]
      have h₂ := mul_le_mul_of_nonneg_right hM₁ hC₀
      have e : 2 ^ (2 * r + 1) * (K * (2 * (M : ℝ) ^ (2 * r + 2) +
          M * (((2 / M : ℝ) ^ (β - ε)) ^ (2 * r + 2) * (2 * C₂ + C₃))) +
            (max a b * M) ^ (2 * r + 2)) = C₂ + 2 ^ (2 * r + 1) * K *
              (M * ((2 / M : ℝ) ^ (β - ε)) ^ (2 * r + 2)) * (2 * C₂ + C₃) := by
        rw [hC₂]
        ring
      rw [e]
      linarith

end KExclusionFlux.KExclusion.Price
