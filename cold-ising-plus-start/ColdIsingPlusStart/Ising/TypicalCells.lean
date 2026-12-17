/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# What is seen from a cell of `ℤ^k`

The load of a set of cells in `Ising/Typical` counts a wall over the cell `v` for the cell `u` with
the weight `exp (-dist u v)`.  Here it is shown that these weights have a bounded sum over `v` and
over `u` (`exists_sum_exp_neg_dist_le`).  The proof is elementary: a geometric series for each
coordinate.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace ColdIsing.Typical

/-- **What is seen from a cell of `ℤ^k`.**  `dist` is the largest difference of two coordinates. -/
theorem exists_sum_exp_neg_dist_le (k : ℕ) : ∃ A : ℝ, 0 < A ∧
    (∀ (u : Fin k → ℤ) (U : Finset (Fin k → ℤ)), ∑ v ∈ U, Real.exp (-dist u v) ≤ A) ∧
    ∀ (v : Fin k → ℤ) (U : Finset (Fin k → ℤ)), ∑ u ∈ U, Real.exp (-dist u v) ≤ A := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℝ, ∀ z, f z = Real.exp (-(|(z : ℝ)| / (k + 1))) :=
    ⟨_, fun _ ↦ rfl⟩
  have hf0 : ∀ z, 0 < f z := fun z ↦ by
    rw [hf]
    exact Real.exp_pos _
  -- one coordinate
  have hsum : Summable f := by
    have h1 : Summable fun n : ℕ ↦ Real.exp (n * -(1 / ((k : ℝ) + 1))) :=
      Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 (by positivity))
    have h2 : (fun n : ℕ ↦ f (n : ℤ)) = fun n : ℕ ↦ Real.exp (n * -(1 / ((k : ℝ) + 1))) := by
      funext n
      rw [hf, Int.cast_natCast, Nat.abs_cast]
      congr 1
      ring
    have h3 : (fun n : ℕ ↦ f (-(n : ℤ))) = fun n : ℕ ↦ Real.exp (n * -(1 / ((k : ℝ) + 1))) := by
      funext n
      rw [hf, Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast]
      congr 1
      ring
    exact Summable.of_nat_of_neg (by rw [h2]; exact h1) (by rw [h3]; exact h1)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑' z, f z := ⟨_, rfl⟩
  have hBpos : 0 < B := by
    have h1 := hsum.sum_le_tsum {0} fun z _ ↦ (hf0 z).le
    rw [sum_singleton, ← hB] at h1
    exact (hf0 0).trans_le h1
  have hone : ∀ (a : ℤ) (T : Finset ℤ), ∑ z ∈ T, f (a - z) ≤ B := by
    intro a T
    have h1 : ∑ y ∈ T.image (fun z ↦ a - z), f y = ∑ z ∈ T, f (a - z) := by
      refine sum_image fun x _ y _ hxy ↦ ?_
      have h2 : a - x = a - y := hxy
      omega
    rw [← h1, hB]
    exact hsum.sum_le_tsum _ fun z _ ↦ (hf0 z).le
  -- all coordinates
  have hall : ∀ (u : Fin k → ℤ) (U : Finset (Fin k → ℤ)),
      ∑ v ∈ U, Real.exp (-dist u v) ≤ B ^ k := by
    intro u U
    have h1 : ∀ v ∈ U, Real.exp (-dist u v) ≤ ∏ i, f (u i - v i) := by
      intro v _
      have h2 : ∏ i, f (u i - v i) =
          Real.exp (-((∑ i, |((u i - v i : ℤ) : ℝ)|) / (k + 1))) := by
        simp only [hf]
        rw [← Real.exp_sum, sum_neg_distrib, ← sum_div]
      have h3 : ∀ i ∈ (univ : Finset (Fin k)), |((u i - v i : ℤ) : ℝ)| ≤ dist u v := by
        intro i _
        have h4 := dist_le_pi_dist u v i
        rwa [Int.dist_eq, ← Int.cast_sub] at h4
      have h5 := sum_le_sum h3
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
      have h6 : 0 ≤ dist u v := dist_nonneg
      rw [h2]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [div_le_iff₀ hk]
      linarith
    have h2 : U ⊆ Fintype.piFinset fun i ↦ U.image fun v ↦ v i := fun v hv ↦
      Fintype.mem_piFinset.2 fun i ↦ mem_image_of_mem (fun v : Fin k → ℤ ↦ v i) hv
    calc ∑ v ∈ U, Real.exp (-dist u v)
        ≤ ∑ v ∈ U, ∏ i, f (u i - v i) := sum_le_sum h1
      _ ≤ ∑ v ∈ Fintype.piFinset (fun i ↦ U.image fun v ↦ v i), ∏ i, f (u i - v i) :=
          sum_le_sum_of_subset_of_nonneg h2 fun v _ _ ↦ prod_nonneg fun i _ ↦ (hf0 _).le
      _ = ∏ i, ∑ z ∈ U.image (fun v ↦ v i), f (u i - z) :=
          (prod_univ_sum (fun i ↦ U.image fun v ↦ v i) fun i z ↦ f (u i - z)).symm
      _ ≤ ∏ _i : Fin k, B :=
          prod_le_prod₀ (fun i _ ↦ sum_nonneg fun z _ ↦ (hf0 _).le) fun i _ ↦ hone (u i) _
      _ = B ^ k := by rw [prod_const, card_univ, Fintype.card_fin]
  refine ⟨B ^ k, pow_pos hBpos k, hall, fun v U ↦ ?_⟩
  have h1 : ∑ u ∈ U, Real.exp (-dist u v) = ∑ u ∈ U, Real.exp (-dist v u) :=
    sum_congr rfl fun u _ ↦ by rw [dist_comm]
  exact h1.le.trans (hall v U)

end ColdIsing.Typical
