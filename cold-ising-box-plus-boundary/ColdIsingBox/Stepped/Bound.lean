/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Relevance

/-!
# The bound for `Θ_R`

Lemma L4 of `DESIGN-P7.md`: `|Θ_R| ≤ ψ_R · n_R` with `ψ_R = exp (-c |R| / 2)` and `n_R` the
relevance weight.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas Finset
open Contours (Site Bond)

theorem relevance_empty {k : ℕ} (r N₀ : ℕ) (b₀ : Cell k → Col) (S : Finset (Cell k → Col)) :
    relevance r N₀ b₀ S ∅ = 0 := by
  have h₁ : ∀ b : Cell k → Col, relPlaq r ∅ b = ∅ := fun b ↦
    Set.eq_empty_of_forall_notMem fun q ⟨_, _, _, _, w, hw, _⟩ ↦ notMem_empty w hw
  have h₂ : relBig N₀ ∅ (sload b₀ S) = ∅ :=
    Set.eq_empty_of_forall_notMem fun p hp ↦ notMem_empty p.2 hp.1
  unfold relevance
  rw [h₂, Set.ncard_empty, add_zero]
  exact sum_eq_zero fun b _ ↦ by rw [h₁, Set.ncard_empty]

/-- The load next to `R` is at most the relevance weight. -/
theorem sload_le_relevance {k H L M Rm r N₀ : ℕ} {g : Cell k → ℤ} {Q : Finset (Site k)}
    {b₀ : Cell k → Col} {S : Finset (Cell k → Col)} (h : Env g Q H L M Rm b₀ S) (hr : 1 ≤ r)
    {R : Finset (Site k)} {v : Site k} (hv : v ∈ grow R) :
    sload b₀ S v ≤ relevance r N₀ b₀ S R := by
  obtain ⟨w, hw, hvw⟩ := mem_biUnion.1 hv
  refine le_trans (sum_le_sum fun b hb ↦ ?_) (Nat.le_add_right _ _)
  refine Set.ncard_le_ncard (fun q hq ↦ ?_) (finite_relPlaq (special_column h hb) r R)
  refine ⟨hq.1, hq.2.1, v, hq.2.2, w, hw, ?_⟩
  rw [Groups.gap_comm]
  exact (Groups.mem_cube.1 hvw).trans hr

theorem large_exp {c : ℝ} (hc : 24 ≤ c) {m : ℕ} (hm : 1 ≤ m) :
    8642 * (m : ℝ) ^ 2 ≤ Real.exp (c / 2 * m) := by
  have h₁ : (8642 : ℝ) ≤ Real.exp 10 := by
    have a := Real.exp_one_gt_d9
    have e : Real.exp 10 = Real.exp 1 ^ 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [e]
    exact le_trans (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (show (2.7 : ℝ) ≤ Real.exp 1 by linarith) 10)
  have h₂ : (m : ℝ) ^ 2 ≤ Real.exp (2 * m) := by
    have a : (m : ℝ) ≤ Real.exp m := by linarith [Real.add_one_le_exp (m : ℝ)]
    have e : Real.exp (2 * m) = Real.exp m ^ 2 := by
      rw [sq, ← Real.exp_add, two_mul]
    rw [e]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) a 2
  have h₃ : 10 + 2 * (m : ℝ) ≤ c / 2 * m := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have := mul_le_mul_of_nonneg_right (show (12 : ℝ) ≤ c / 2 by linarith) (Nat.cast_nonneg (α := ℝ) m)
    linarith
  refine le_trans ?_ (Real.exp_le_exp.2 h₃)
  rw [Real.exp_add]
  exact mul_le_mul h₁ h₂ (sq_nonneg _) (Real.exp_pos _).le

/-- **L4.**  `|Θ_R| ≤ exp (-c |R| / 2) · n_R`. -/
theorem abs_theta_le {c : ℝ} (hc : 24 ≤ c) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (g : Cell 2 → ℤ) (Q : Finset (Site 2)) (H L M Rm : ℕ) (b₀ : Cell 2 → Col)
      (S : Finset (Cell 2 → Col)), Env g Q H L M Rm b₀ S → ∀ (r N₀ : ℕ), Nat.sqrt N₀ + 1 ≤ r →
      ∀ R : Finset (Site 2), |Theta g Q H M β b₀ S R| ≤
        Real.exp (-(c / 2) * R.card) * relevance r N₀ b₀ S R := by
  obtain ⟨β₀, hθ⟩ := exists_theta (k := 2) le_rfl (c := c) (by linarith)
  refine ⟨β₀, fun β hβ g Q H L M Rm b₀ S h r N₀ hr R ↦ ?_⟩
  have h1r : 1 ≤ r := le_trans (Nat.le_add_left 1 _) hr
  obtain ⟨n, hn⟩ : ∃ n, n = relevance r N₀ b₀ S R := ⟨_, rfl⟩
  rw [← hn]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [theta_irrelevant h β hr (hn.symm.trans h0), h0, abs_zero, Nat.cast_zero, mul_zero]
  have hR : 1 ≤ R.card := by
    refine card_pos.2 (nonempty_iff_ne_empty.2 fun e ↦ ?_)
    rw [e, relevance_empty] at hn
    omega
  have hb := (hθ β hβ g Q H L M Rm b₀ S h).2.2 R
  have hsum : ∑ v ∈ grow R, (Groups.load Groups.plaqs (insert b₀ S) v : ℝ) ≤
      9 * R.card * n := by
    have h₁ : ∑ v ∈ grow R, sload b₀ S v ≤ (grow R).card * n := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun v hv ↦ hn ▸ sload_le_relevance h h1r hv
    have h₂ : ∑ v ∈ grow R, sload b₀ S v ≤ 9 * R.card * n := by
      refine h₁.trans (Nat.mul_le_mul_right _ ?_)
      have := card_grow_le R
      omega
    exact_mod_cast h₂
  have hm : (1 : ℝ) ≤ R.card := by exact_mod_cast hR
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
  have poly : 2 + 32 * (((2 : ℕ) + 1 : ℕ) : ℝ) * 3 ^ 2 * R.card *
      (1 + ∑ v ∈ grow R, (Groups.load Groups.plaqs (insert b₀ S) v : ℝ)) ≤
      8642 * (R.card : ℝ) ^ 2 * n := by
    have e : 32 * (((2 : ℕ) + 1 : ℕ) : ℝ) * 3 ^ 2 = 864 := by norm_num
    rw [e]
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add_right hsum 1)
      (show (0 : ℝ) ≤ 864 * R.card by positivity)
    have h₂ : (1 : ℝ) ≤ R.card * n := one_le_mul_of_one_le_of_one_le hm hn1
    have h₃ : (R.card : ℝ) ≤ R.card ^ 2 * n := by
      have := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) R.card)
      nlinarith
    have h₄ : (1 : ℝ) ≤ R.card ^ 2 * n := hm.trans h₃
    nlinarith
  refine hb.trans ?_
  have h₁ := poly.trans (mul_le_mul_of_nonneg_right (large_exp hc hR) (Nat.cast_nonneg n))
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_right_comm, ← Real.exp_add]
  congr 2
  ring

end ColdIsing.Stepped
