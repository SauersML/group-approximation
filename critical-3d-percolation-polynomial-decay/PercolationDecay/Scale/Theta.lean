/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercolationDecay.Scale.Build

/-!
# The percolation probability above the critical point
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Topology
open OAI OAI.CriticalZ3

namespace PercolationDecay

theorem infinite_subset_arm (n : ℕ) : bondInfiniteAt 0 ⊆ arm 0 n := by
  intro ω hω
  obtain ⟨y, hy, out⟩ := Set.Infinite.exists_notMem_finset hω (cube_finite 0 n).toFinset
  rw [Set.Finite.mem_toFinset, mem_cube_iff_dist, not_le] at out
  exact arm_of_connected hy out.le

theorem card_bonds_zero (n : ℕ) : (bonds 0 n).card ≤ 3 * (2 * n + 1) ^ 3 := by
  have sub : bonds 0 n ⊆
      (Finset.Icc (fun _ : Fin 3 => -(n : ℤ)) (fun _ => (n : ℤ))) ×ˢ univ := by
    intro e he
    rw [bonds, mem_internalBonds, mem_cube] at he
    refine mem_product.2 ⟨Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩, mem_univ _⟩
    · simpa using (he.1 i).1
    · simpa using (he.1 i).2
  refine (card_le_card sub).trans_eq ?_
  have side : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [card_product, Pi.card_Icc]
  simp only [Int.card_Icc, side, prod_const, card_univ, Fintype.card_fin]
  ring

/-- The percolation probability grows at most like a power of `p - p_c`. -/
theorem bond_theta_le_power : ∃ C β : ℝ, 0 < β ∧ ∀ p ∈ Set.Icc bondCritical 1,
    (bondLaw p).real (bondInfiniteAt 0) ≤ C * (p - bondCritical) ^ β := by
  obtain ⟨C, α, α0, decay⟩ := bond_one_arm_decay
  set D := max C 0 with hD
  have D0 : 0 ≤ D := le_max_right _ _
  set β := min α 1 / 4 with hβ
  have β0 : 0 < β := div_pos (lt_min α0 one_pos) (by norm_num)
  refine ⟨D + 375, β, β0, fun p hp => ?_⟩
  have pc0 : 0 ≤ bondCritical := bondCritical_mem.1
  set ε := p - bondCritical with hε
  have ε0 : 0 ≤ ε := sub_nonneg.2 hp.1
  have ε1 : ε ≤ 1 := by have := hp.2; linarith
  have main : ∀ n : ℕ, 1 ≤ n → (bondLaw p).real (bondInfiniteAt 0)
      ≤ D * (n : ℝ) ^ (-α) + (3 * (2 * (n : ℝ) + 1) ^ 3) * ε := by
    intro n hn
    have crit : (bondLaw bondCritical).real (arm 0 n) ≤ D * (n : ℝ) ^ (-α) := by
      have e : arm 0 n = {ω | ∃ y ∈ cubeBoundary 0 n, BondConnected ω 0 y} := by
        ext ω
        constructor
        · intro h
          obtain ⟨y, hy, c⟩ := mem_reach.1 h
          exact ⟨y, hy, connected_of_within c⟩
        · rintro ⟨y, hy, c⟩
          exact arm_of_connected c (mem_cubeBoundary_iff.1 hy).ge
      rw [e]
      exact (decay n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have lip := law_lipschitz (bonds 0 n) (parameter p) (parameter bondCritical)
      (arm 0 n) (det_reach 0 n _)
    have a : (parameter p : ℝ) = p := parameter_coe ⟨pc0.trans hp.1, hp.2⟩
    have b : (parameter bondCritical : ℝ) = bondCritical := parameter_coe bondCritical_mem
    rw [a, b, ← hε, abs_of_nonneg ε0] at lip
    have card : ((bonds 0 n).card : ℝ) ≤ 3 * (2 * (n : ℝ) + 1) ^ 3 := by
      exact_mod_cast card_bonds_zero n
    refine (measureReal_mono (infinite_subset_arm n)).trans ?_
    exact lip.trans (add_le_add crit (mul_le_mul_of_nonneg_right card ε0))
  rcases eq_or_lt_of_le ε0 with z | pos
  · rw [← z, Real.zero_rpow β0.ne', mul_zero]
    have lim : Tendsto (fun n : ℕ => D * (n : ℝ) ^ (-α)) atTop (𝓝 (D * 0)) :=
      ((tendsto_rpow_neg_atTop α0).comp tendsto_natCast_atTop_atTop).const_mul D
    rw [mul_zero] at lim
    refine ge_of_tendsto lim ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := main n hn
    rwa [← z, mul_zero, add_zero] at this
  set t := ε ^ (-(1 / 4) : ℝ) with ht
  have t1 : 1 ≤ t := Real.one_le_rpow_of_pos_of_le_one_of_nonpos pos ε1 (by norm_num)
  set n := ⌈t⌉₊ with hn
  have nt : t ≤ n := Nat.le_ceil _
  have n1 : 1 ≤ n := by exact_mod_cast t1.trans nt
  have n2 : (n : ℝ) ≤ 2 * t := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans t1)
    rw [← hn] at this
    linarith
  have first : (n : ℝ) ^ (-α) ≤ ε ^ β := by
    refine (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le t1) nt
      (neg_nonpos.2 α0.le)).trans ?_
    rw [ht, ← Real.rpow_mul pos.le]
    refine Real.rpow_le_rpow_of_exponent_ge pos ε1 ?_
    have := min_le_left α 1
    rw [hβ]
    linarith
  have second : (3 * (2 * (n : ℝ) + 1) ^ 3) * ε ≤ 375 * ε ^ β := by
    have le : 2 * (n : ℝ) + 1 ≤ 5 * t := by linarith
    have cube := pow_le_pow_left₀ (by positivity) le 3
    have t3 : t ^ 3 * ε = ε ^ (1 / 4 : ℝ) := by
      rw [ht, ← Real.rpow_natCast (ε ^ (-(1 / 4) : ℝ)) 3, ← Real.rpow_mul pos.le]
      nth_rewrite 2 [← Real.rpow_one ε]
      rw [← Real.rpow_add pos]
      norm_num
    have quarter : ε ^ (1 / 4 : ℝ) ≤ ε ^ β := by
      refine Real.rpow_le_rpow_of_exponent_ge pos ε1 ?_
      have := min_le_right α 1
      rw [hβ]
      linarith
    have := mul_le_mul_of_nonneg_right cube ε0
    rw [mul_pow, mul_assoc (5 ^ 3), t3] at this
    linarith
  have := main n n1
  have := mul_le_mul_of_nonneg_left first D0
  linarith

end PercolationDecay
