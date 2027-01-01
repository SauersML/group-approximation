/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A sum that bounds the tails of the block around a window

A block reaches `a` sites to the left and `b` sites to the right of a window with `m` sites, so it has
at most `n = a + m + b` sites.  The probability of this is at most `4 ^ (-(a + b))`, and if more than
`K` clocks have to ring inside, it is also at most `n / (K + 1)`.  The sum over all `a` and `b` of the
smaller of the two numbers, times `n * (A * n * 2 ^ n)`, tends to zero as `K` grows.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped NNReal

namespace FiniteRangeExclusion.Growth.Quiet

/-- The bound for the probability of a block that reaches `p.1` sites to the left and `p.2` sites to
the right of the window, and is too large or has too many rings inside. -/
noncomputable def tailProb (m K : ℕ) (p : ℕ × ℕ) : ℝ≥0 :=
  min ((1 / 4) ^ (p.1 + p.2)) (((p.1 + m + p.2 : ℕ) : ℝ≥0) / ((K + 1 : ℕ) : ℝ≥0))

/-- The factor that goes with the size of the block. -/
noncomputable def sizeFactor (m : ℕ) (A : ℝ≥0) (p : ℕ × ℕ) : ℝ≥0 :=
  ((p.1 + m + p.2 : ℕ) : ℝ≥0) *
    (((p.1 + m + p.2 : ℕ) : ℝ≥0) * (A * 2 ^ (p.1 + m + p.2)))

/-- The bound for the tails. -/
noncomputable def tailBound (m : ℕ) (A : ℝ≥0) (K : ℕ) : ℝ≥0 :=
  ∑' p : ℕ × ℕ, sizeFactor m A p * tailProb m K p

theorem pow_cancel (t q : ℝ≥0) (h : t * q = 1) (a m b : ℕ) :
    t ^ (a + m + b) * (q * q) ^ (a + b) = t ^ m * (q ^ a * q ^ b) := by
  calc t ^ (a + m + b) * (q * q) ^ (a + b) = t ^ m * (q ^ a * q ^ b) * (t * q) ^ (a + b) := by ring
    _ = t ^ m * (q ^ a * q ^ b) := by rw [h, one_pow, mul_one]

theorem one_div_four_eq : (1 / 4 : ℝ≥0) = 1 / 2 * (1 / 2) :=
  NNReal.coe_injective (by norm_num)

theorem two_mul_half : (2 : ℝ≥0) * (1 / 2) = 1 :=
  NNReal.coe_injective (by norm_num)

/-- A summable sequence for one side of the window. -/
noncomputable def sideTerm (k : ℕ) : ℝ≥0 :=
  ((k + 1 : ℕ) : ℝ≥0) ^ 2 * (1 / 2) ^ k

theorem summable_sideTerm : Summable fun k : ℕ ↦ (sideTerm k : ℝ) := by
  have h : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num)
  have h1 := ((summable_nat_add_iff 1).2 h).mul_left 2
  have e : (fun k : ℕ ↦ (sideTerm k : ℝ)) =
      fun k : ℕ ↦ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (k + 1)) := by
    funext k
    simp only [sideTerm]
    push_cast
    ring
  rw [e]
  exact h1

theorem sizeFactor_mul_le (m : ℕ) (A : ℝ≥0) (p : ℕ × ℕ) :
    sizeFactor m A p * (1 / 4) ^ (p.1 + p.2) ≤
      A * ((m + 1 : ℕ) : ℝ≥0) ^ 2 * 2 ^ m * (sideTerm p.1 * sideTerm p.2) := by
  obtain ⟨a, b⟩ := p
  have h0 : a + m + b ≤ (m + 1) * (a + 1) * (b + 1) := by
    calc a + m + b ≤ a + m + b + (m * a * b + m * a + m * b + a * b + 1) := Nat.le_add_right _ _
      _ = (m + 1) * (a + 1) * (b + 1) := by ring
  have h1 : ((a + m + b : ℕ) : ℝ≥0) ≤
      ((m + 1 : ℕ) : ℝ≥0) * ((a + 1 : ℕ) : ℝ≥0) * ((b + 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast h0
  have h2 := pow_cancel 2 (1 / 2) two_mul_half a m b
  rw [← one_div_four_eq] at h2
  calc sizeFactor m A (a, b) * (1 / 4) ^ (a + b)
      = ((a + m + b : ℕ) : ℝ≥0) ^ 2 * (A * (2 ^ (a + m + b) * (1 / 4) ^ (a + b))) := by
        simp only [sizeFactor]
        ring
    _ = ((a + m + b : ℕ) : ℝ≥0) ^ 2 * (A * (2 ^ m * ((1 / 2) ^ a * (1 / 2) ^ b))) := by rw [h2]
    _ ≤ (((m + 1 : ℕ) : ℝ≥0) * ((a + 1 : ℕ) : ℝ≥0) * ((b + 1 : ℕ) : ℝ≥0)) ^ 2 *
          (A * (2 ^ m * ((1 / 2) ^ a * (1 / 2) ^ b))) :=
        mul_le_mul_left (pow_le_pow_left₀ zero_le h1 2) _
    _ = A * ((m + 1 : ℕ) : ℝ≥0) ^ 2 * 2 ^ m * (sideTerm a * sideTerm b) := by
        simp only [sideTerm]
        ring

theorem summable_dominating (m : ℕ) (A : ℝ≥0) :
    Summable fun p : ℕ × ℕ ↦ sizeFactor m A p * (1 / 4) ^ (p.1 + p.2) := by
  have h := summable_sideTerm.mul_of_nonneg summable_sideTerm (fun k ↦ (sideTerm k).coe_nonneg)
    fun k ↦ (sideTerm k).coe_nonneg
  have h1 : Summable fun p : ℕ × ℕ ↦ sideTerm p.1 * sideTerm p.2 := by
    refine NNReal.summable_coe.1 ?_
    simp only [NNReal.coe_mul]
    exact h
  exact NNReal.summable_of_le (sizeFactor_mul_le m A) (h1.mul_left _)

theorem term_le (m : ℕ) (A : ℝ≥0) (K : ℕ) (p : ℕ × ℕ) :
    sizeFactor m A p * tailProb m K p ≤ sizeFactor m A p * (1 / 4) ^ (p.1 + p.2) :=
  mul_le_mul_right (min_le_left _ _) _

theorem summable_term (m : ℕ) (A : ℝ≥0) (K : ℕ) :
    Summable fun p : ℕ × ℕ ↦ sizeFactor m A p * tailProb m K p :=
  NNReal.summable_of_le (term_le m A K) (summable_dominating m A)

theorem tendsto_term (m : ℕ) (A : ℝ≥0) (p : ℕ × ℕ) :
    Tendsto (fun K : ℕ ↦ ((sizeFactor m A p * tailProb m K p : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun K : ℕ ↦
      ((sizeFactor m A p * ((p.1 + m + p.2 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) / ((K + 1 : ℕ) : ℝ)) atTop
        (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
  refine squeeze_zero (fun K ↦ NNReal.coe_nonneg _) (fun K ↦ ?_) h
  have h1 : sizeFactor m A p * tailProb m K p ≤
      sizeFactor m A p * ((p.1 + m + p.2 : ℕ) : ℝ≥0) / ((K + 1 : ℕ) : ℝ≥0) := by
    rw [mul_div_assoc]
    exact mul_le_mul_right (min_le_right _ _) _
  have h2 := NNReal.coe_le_coe.2 h1
  rwa [NNReal.coe_div, NNReal.coe_natCast (K + 1)] at h2

/-- **The bound for the tails tends to zero.** -/
theorem tendsto_tailBound (m : ℕ) (A : ℝ≥0) : Tendsto (tailBound m A) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (K : ℕ) (p : ℕ × ℕ) ↦ ((sizeFactor m A p * tailProb m K p : ℝ≥0) : ℝ))
    (g := fun _ ↦ (0 : ℝ))
    (bound := fun p ↦ ((sizeFactor m A p * (1 / 4) ^ (p.1 + p.2) : ℝ≥0) : ℝ))
    (NNReal.summable_coe.2 (summable_dominating m A)) (tendsto_term m A)
    (Eventually.of_forall fun K p ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact NNReal.coe_le_coe.2 (term_le m A K p))
  rw [tsum_zero] at h
  refine NNReal.tendsto_coe.1 ?_
  simp only [tailBound, NNReal.coe_tsum, NNReal.coe_zero]
  exact h

end FiniteRangeExclusion.Growth.Quiet
