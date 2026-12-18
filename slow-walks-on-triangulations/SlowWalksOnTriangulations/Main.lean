/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Estimates
public import SlowWalksOnTriangulations.Gap

/-!
# The flip walk on triangulations is slower than `n ^ (3/2)`

The relaxation time of the flip walk on the triangulations of the polygon with `n` corners is at
least a constant times `n ^ (3/2) * log n` (`slowerThanThreeHalves`). So the upper bound of order
`n ^ (3/2)` that David Aldous asks for ("Mixing Times for the Branch-Rotation Chain on Cladograms (or
the Triangulation Walk)", May 2003) does not hold for this walk (`not_atMostThreeHalves`).

The test functions are the sums of the square roots of the sizes of all side branches along the path
from the root of the binary tree to one fixed leaf. The variational bound is used for every leaf, and
the sum over all leaves is computed exactly.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset Filter
open scoped BinaryTree

section Transfer

/-- The trees with `m + 1` inner nodes and the triangulations of the polygon with `m + 3` corners. -/
noncomputable abbrev eqv (m : ℕ) : {t // t ∈ trees (m + 1)} ≃ Triangulation (m + 1 + 2) :=
  treeEquiv (m + 1) (Nat.succ_le_succ (Nat.zero_le m))

theorem walk_eqv (m : ℕ) (t t' : {t // t ∈ trees (m + 1)}) :
    walk (m + 1 + 2) (eqv m t) (eqv m t') = if t'.1 ∈ nb t.1 then 1 / (m : ℝ) else 0 := by
  have h := isFlip_iff (Nat.succ_le_succ (Nat.zero_le m)) t t'
  rw [mem_nb_iff t.1 t'.1 0 ((BinaryTree.mem_treesOfNumNodesEq.1 t.2).trans
    (BinaryTree.mem_treesOfNumNodesEq.1 t'.2).symm)] at h
  have e : ((m + 1 + 2 : ℕ) : ℝ) - 3 = m := by
    push_cast
    ring
  rw [walk, e]
  by_cases hx : t'.1 ∈ nb t.1
  · rw [if_pos hx, if_pos (h.2 hx)]
  · rw [if_neg hx, if_neg fun h' => hx (h.1 h')]

theorem sum_walk_mul (m : ℕ) (t : {t // t ∈ trees (m + 1)}) (g : BinaryTree Unit → ℝ) :
    ∑ T', walk (m + 1 + 2) (eqv m t) T' * g ((eqv m).symm T').1 =
      (∑ x ∈ nb t.1, g x) * (1 / (m : ℝ)) := by
  rw [← (eqv m).sum_comp fun T' => walk (m + 1 + 2) (eqv m t) T' * g ((eqv m).symm T').1]
  simp only [Equiv.symm_apply_apply, walk_eqv]
  rw [sum_coe_sort (trees (m + 1)) fun x => (if x ∈ nb t.1 then 1 / (m : ℝ) else 0) * g x]
  simp only [ite_mul, zero_mul]
  have e : (trees (m + 1)).filter (fun x => x ∈ nb t.1) = nb t.1 := by
    ext x
    rw [mem_filter, BinaryTree.mem_treesOfNumNodesEq]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [numNodes_of_mem_nb _ _ h]
    exact BinaryTree.mem_treesOfNumNodesEq.1 t.2
  rw [← sum_filter, e, sum_mul]
  exact sum_congr rfl fun x _ => mul_comm _ _

theorem isWalk_walk {m : ℕ} (hm : 1 ≤ m) : IsWalk (walk (m + 1 + 2)) where
  symm T T' := by
    obtain ⟨t, rfl⟩ := (eqv m).surjective T
    obtain ⟨t', rfl⟩ := (eqv m).surjective T'
    rw [walk_eqv, walk_eqv]
    exact if_congr mem_nb_comm rfl rfl
  nonneg T T' _ := by
    obtain ⟨t, rfl⟩ := (eqv m).surjective T
    obtain ⟨t', rfl⟩ := (eqv m).surjective T'
    rw [walk_eqv]
    split_ifs
    · positivity
    · exact le_rfl
  row_sum T := by
    obtain ⟨t, rfl⟩ := (eqv m).surjective T
    have h := sum_walk_mul m t fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at h
    rw [h, card_nb, BinaryTree.mem_treesOfNumNodesEq.1 t.2, Nat.add_sub_cancel]
    exact mul_one_div_cancel (by exact_mod_cast (show m ≠ 0 by omega))

/-- The rows of the transition matrix have the sum 1, for every polygon with a diagonal. -/
theorem walk_row_sum {n : ℕ} (hn : 4 ≤ n) (T : Triangulation n) : ∑ T', walk n T T' = 1 := by
  obtain ⟨m, hm, rfl⟩ : ∃ m, 1 ≤ m ∧ n = m + 1 + 2 := ⟨n - 3, by omega, by omega⟩
  exact (isWalk_walk hm).row_sum T

/-- Only the constants are fixed by the walk. -/
theorem walk_connected {m : ℕ} (hm : 1 ≤ m) (f : Triangulation (m + 1 + 2) → ℝ)
    (hf : (walk (m + 1 + 2)).mulVec f = f) (T T' : Triangulation (m + 1 + 2)) : f T = f T' := by
  obtain ⟨G, hG⟩ : ∃ G : BinaryTree Unit → ℝ,
      ∀ t : {t // t ∈ trees (m + 1)}, G t.1 = f (eqv m t) :=
    ⟨fun t => if h : t ∈ trees (m + 1) then f (eqv m ⟨t, h⟩) else 0, fun t => dif_pos t.2⟩
  have hinv : ∀ t : BinaryTree Unit, t.numNodes = m + 1 → ∀ x ∈ nb t, G x = G t := by
    intro t ht x hx
    have h1 : t ∈ trees (m + 1) := BinaryTree.mem_treesOfNumNodesEq.2 ht
    have h2 : x ∈ trees (m + 1) :=
      BinaryTree.mem_treesOfNumNodesEq.2 ((numNodes_of_mem_nb t x hx).trans ht)
    have hp : 0 < walk (m + 1 + 2) (eqv m ⟨t, h1⟩) (eqv m ⟨x, h2⟩) := by
      rw [walk_eqv, if_pos hx]
      have : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    have h3 := eq_of_fixed (isWalk_walk hm) hf hp
    exact (hG ⟨x, h2⟩).trans (h3.symm.trans (hG ⟨t, h1⟩).symm)
  obtain ⟨t, rfl⟩ := (eqv m).surjective T
  obtain ⟨t', rfl⟩ := (eqv m).surjective T'
  rw [← hG t, ← hG t', eq_comb (m + 1) G hinv t.1 (BinaryTree.mem_treesOfNumNodesEq.1 t.2),
    eq_comb (m + 1) G hinv t'.1 (BinaryTree.mem_treesOfNumNodesEq.1 t'.2)]

theorem sum_tree (m : ℕ) (g : BinaryTree Unit → ℝ) :
    ∑ T : Triangulation (m + 1 + 2), g ((eqv m).symm T).1 = ∑ t ∈ trees (m + 1), g t := by
  rw [(eqv m).symm.sum_comp fun t => g t.1]
  exact sum_coe_sort (trees (m + 1)) g

theorem energy_tree (m : ℕ) (g : BinaryTree Unit → ℝ) :
    energy (walk (m + 1 + 2)) (fun T => g ((eqv m).symm T).1) =
      (∑ t ∈ trees (m + 1), ∑ x ∈ nb t, (g t - g x) ^ 2) * (1 / (m : ℝ)) / 2 := by
  rw [energy, sum_mul, ← sum_tree m fun t => (∑ x ∈ nb t, (g t - g x) ^ 2) * (1 / (m : ℝ))]
  congr 1
  refine sum_congr rfl fun T _ => ?_
  obtain ⟨t, rfl⟩ := (eqv m).surjective T
  simp only [Equiv.symm_apply_apply]
  exact sum_walk_mul m t fun x => (g t.1 - g x) ^ 2

end Transfer

section Bound

/-- The variational bound for all leaves together, for every function `ψ` of trees. -/
theorem gap_mul_sum_variance_le_path (ψ : BinaryTree Unit → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (1 - secondEigenvalue (walk (m + 1 + 2))) *
      ∑ h ∈ range (m + 1 + 1), ∑ t ∈ trees (m + 1),
        (path ψ t h - treeMean (path ψ) (m + 1) h) ^ 2 ≤
      (∑ ij ∈ antidiagonal m, 2 * (∑ t ∈ trees ij.1, (inside ψ t + 2 * join ψ t)) * 4 ^ ij.2) *
        (1 / (m : ℝ)) / 2 := by
  have h1 : ∀ h ∈ range (m + 1 + 1), (1 - secondEigenvalue (walk (m + 1 + 2))) *
      ∑ t ∈ trees (m + 1), (path ψ t h - treeMean (path ψ) (m + 1) h) ^ 2 ≤
      (∑ t ∈ trees (m + 1), path (fun s => inside ψ s + 2 * join ψ s) t h) *
        (1 / (m : ℝ)) / 2 := by
    intro h hh
    rw [mem_range] at hh
    have h2 := gap_mul_variance_le (isWalk_walk hm) (walk_connected hm)
      (fun T => path ψ ((eqv m).symm T).1 h) (treeMean (path ψ) (m + 1) h)
      ((sum_tree m fun t => path ψ t h - treeMean (path ψ) (m + 1) h).trans
        (sum_sub_treeMean (path ψ) (m + 1) h))
    rw [energy_tree m fun t => path ψ t h, sum_energy ψ (m + 1) (by omega)] at h2
    rw [← sum_tree m fun t => (path ψ t h - treeMean (path ψ) (m + 1) h) ^ 2]
    exact h2
  rw [mul_sum]
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [← sum_div, ← sum_mul, sum_comm, sum_path]

/-- The same for the square root of the number of leaves. -/
theorem gap_mul_sum_variance_le {m : ℕ} (hm : 1 ≤ m) :
    (1 - secondEigenvalue (walk (m + 1 + 2))) *
      ∑ h ∈ range (m + 1 + 1), ∑ t ∈ trees (m + 1),
        (path rt t h - treeMean (path rt) (m + 1) h) ^ 2 ≤
      4 ^ (m + 1) * harm m * (1 / (m : ℝ)) / 2 := by
  have h4 : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have h5 := mul_le_mul_of_nonneg_right (sum_join_rt_le m) h4
  refine (gap_mul_sum_variance_le_path rt hm).trans ?_
  linarith

/-- The numbers in the last step. -/
theorem final_numbers {g V Q H m z s : ℝ} (hg : 0 ≤ g) (hQ : 0 < Q) (hH : 320 ≤ H) (hm : 1 ≤ m)
    (hz0 : 0 ≤ z) (hz : z ^ 2 * (2 * m + 3) ≤ 1) (hs : 0 < s) (hss : s ^ 2 = m + 3)
    (hA : g * V ≤ Q * H * (1 / m) / 2)
    (hB : (Q * (m / 8 * H - 10 * (m + 1))) ^ 2 ≤ V * (6 * ((m + 2) * (2 * m + 3) * (Q * z)))) :
    g * ((m + 3) * s) * H ≤ 98304 := by
  have hm0 : 0 < m := by linarith
  have hH0 : 0 < H := by linarith
  have h1 : m * H / 16 ≤ m / 8 * H - 10 * (m + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hH hm0.le]
  have h2 : (Q * (m * H / 16)) ^ 2 ≤ V * (6 * ((m + 2) * (2 * m + 3) * (Q * z))) :=
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1 hQ.le) 2).trans hB
  have h3 : g * (Q * (m * H / 16)) ^ 2 ≤
      Q * H * (1 / m) / 2 * (6 * ((m + 2) * (2 * m + 3) * (Q * z))) := by
    calc g * (Q * (m * H / 16)) ^ 2
        ≤ g * (V * (6 * ((m + 2) * (2 * m + 3) * (Q * z)))) := mul_le_mul_of_nonneg_left h2 hg
      _ = g * V * (6 * ((m + 2) * (2 * m + 3) * (Q * z))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity)
  have h4 : (2 * m + 3) * z ≤ 2 * s := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    have e1 : ((2 * m + 3) * z) ^ 2 = (2 * m + 3) * (z ^ 2 * (2 * m + 3)) := by ring
    have e2 : (2 * s) ^ 2 = 4 * (m + 3) := by linear_combination 4 * hss
    have e3 := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2 * m + 3 by positivity)
    rw [e1, e2]
    linarith
  have h5 : g * m ^ 3 * H ≤ 768 * ((m + 2) * ((2 * m + 3) * z)) := by
    have hc : 0 < Q ^ 2 * H * (1 / m) / 256 := by positivity
    have hi : 1 / m * m = 1 := one_div_mul_cancel hm0.ne'
    have e1 : Q ^ 2 * H * (1 / m) / 256 * (g * m ^ 3 * H) = g * (Q * (m * H / 16)) ^ 2 := by
      linear_combination (Q ^ 2 * H ^ 2 * g * m ^ 2 / 256) * hi
    have e2 : Q ^ 2 * H * (1 / m) / 256 * (768 * ((m + 2) * ((2 * m + 3) * z))) =
        Q * H * (1 / m) / 2 * (6 * ((m + 2) * (2 * m + 3) * (Q * z))) := by ring
    refine le_of_mul_le_mul_left ?_ hc
    rw [e1, e2]
    exact h3
  have h6 : g * m ^ 3 * H ≤ 1536 * ((m + 3) * s) := by
    have h := mul_le_mul_of_nonneg_left h4 (show 0 ≤ m + 2 by positivity)
    linarith
  have h7 : (m + 3) ^ 3 ≤ 64 * m ^ 3 := by
    have h := pow_le_pow_left₀ (show 0 ≤ m + 3 by positivity) (show m + 3 ≤ 4 * m by linarith) 3
    linarith
  have h8 : g * ((m + 3) * s) * H * ((m + 3) * s) ≤ 98304 * ((m + 3) * s) := by
    calc g * ((m + 3) * s) * H * ((m + 3) * s) = g * (m + 3) ^ 3 * H := by
          linear_combination g * H * (m + 3) ^ 2 * hss
      _ ≤ g * (64 * m ^ 3) * H :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 hg) hH0.le
      _ ≤ 98304 * ((m + 3) * s) := by linarith
  exact le_of_mul_le_mul_right h8 (by positivity)

/-- A variational bound for all leaves together gives a bound for the gap `g`. -/
theorem bound_of_variance {m : ℕ} {g : ℝ} (hg : 0 ≤ g) (hm : 1 ≤ m) (hH : 320 ≤ harm m)
    (hA : g * ∑ h ∈ range (m + 1 + 1), ∑ t ∈ trees (m + 1),
        (path rt t h - treeMean (path rt) (m + 1) h) ^ 2 ≤
      4 ^ (m + 1) * harm m * (1 / (m : ℝ)) / 2) :
    g * (((m : ℝ) + 3) * √((m : ℝ) + 3)) * harm m ≤ 98304 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < 4 ^ (m + 1) := by positivity
  have hQ : (4 : ℝ) ^ (m + 1) * zz (m + 1) = (m + 1).centralBinom := by
    rw [zz]
    exact mul_div_same_eq _ hp.ne'
  have hz : zz (m + 1) ^ 2 * (2 * (m : ℝ) + 3) ≤ 1 := by
    have h := zz_sq_le (m + 1)
    push_cast at h
    linarith
  have hL : 0 ≤ (4 : ℝ) ^ (m + 1) * ((m : ℝ) / 8 * harm m - 10 * (m + 1)) := by
    refine mul_nonneg hp.le ?_
    nlinarith [mul_le_mul_of_nonneg_left hH (show (0 : ℝ) ≤ m by linarith)]
  have hB := sq_le_variance rt rt_nonneg m hL (sum_rt_ge m)
  rw [← hQ] at hB
  exact final_numbers hg hp hH hm1 (zz_pos _).le hz (Real.sqrt_pos.2 (by positivity))
    (Real.sq_sqrt (by positivity)) hA hB

theorem gap_bound {m : ℕ} (hm : 1 ≤ m) (hH : 320 ≤ harm m) :
    (1 - secondEigenvalue (walk (m + 1 + 2))) * (((m : ℝ) + 3) * √((m : ℝ) + 3)) * harm m ≤
      98304 :=
  bound_of_variance
    (sub_pos.2 (secondEigenvalue_lt_one (isWalk_walk hm) (walk_connected hm))).le hm hH
    (gap_mul_sum_variance_le hm)

end Bound

theorem tendsto_log_nat : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- **The relaxation time of the flip walk on triangulations is at least of order
`n ^ (3/2) * log n`.** -/
theorem slowerThanThreeHalves : SlowerThanThreeHalves := by
  refine ⟨1 / 200000, by norm_num, ?_⟩
  filter_upwards [tendsto_log_nat.eventually_ge_atTop 640, eventually_ge_atTop 4] with n hn h4
  obtain ⟨m, hm, rfl⟩ : ∃ m, 1 ≤ m ∧ n = m + 1 + 2 := ⟨n - 3, by omega, by omega⟩
  have hcast : ((m + 1 + 2 : ℕ) : ℝ) = (m : ℝ) + 3 := by
    push_cast
    ring
  rw [hcast] at hn ⊢
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : Real.log ((m : ℝ) + 3) ≤ 2 * harm m := by
    have h2 : Real.log ((m : ℝ) + 3) ≤ Real.log (((m : ℝ) + 2) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have h3 := log_le_harm m
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have h5 := gap_bound hm (by linarith)
  have h6 : 0 < 1 - secondEigenvalue (walk (m + 1 + 2)) :=
    sub_pos.2 (secondEigenvalue_lt_one (isWalk_walk hm) (walk_connected hm))
  have h7 : ((m : ℝ) + 3) ^ (3 / 2 : ℝ) = ((m : ℝ) + 3) * √((m : ℝ) + 3) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by positivity), Real.rpow_one]
  have h8 := mul_le_mul_of_nonneg_left h1
    (mul_nonneg h6.le (show 0 ≤ ((m : ℝ) + 3) * √((m : ℝ) + 3) by positivity))
  rw [h7, relaxationTime, le_div_iff₀ h6]
  linarith

/-- A sequence of order at least `n ^ (3/2) * log n` is not of order at most `n ^ (3/2)`. -/
theorem not_atMost_of_slower {τ : ℕ → ℝ} (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n ≤ τ n) :
    ¬∃ C : ℝ, ∀ᶠ n : ℕ in atTop, τ n ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) := by
  rintro ⟨C, hC⟩
  obtain ⟨c, hc, hslow⟩ := h
  obtain ⟨n, h1, h2, h3, h4⟩ := (hC.and (hslow.and
    ((tendsto_log_nat.eventually_gt_atTop (C / c)).and (eventually_ge_atTop 1)))).exists
  have hpos : (0 : ℝ) < (n : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast h4) _
  rw [div_lt_iff₀ hc] at h3
  have h5 := mul_lt_mul_of_pos_right h3 hpos
  linarith

/-- **The upper bound of order `n ^ (3/2)` does not hold for the walk on triangulations.** -/
theorem not_atMostThreeHalves : ¬AtMostThreeHalves :=
  not_atMost_of_slower (τ := fun n => relaxationTime (walk n)) slowerThanThreeHalves

end SlowWalksOnTriangulations
