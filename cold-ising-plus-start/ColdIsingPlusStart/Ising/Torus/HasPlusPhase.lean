/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Torus.Above
public import ColdIsingPlusStart.Ising.Torus.Contours
public import ColdIsingPlusStart.Ising.Torus.Peierls
public import ColdIsingPlusStart.Ising.Torus.Phase

/-!
# The torus has a plus phase at low temperature

* `above_plusPhase`: given the set `plusPhase d n m`, the chance of a plus at any site is almost as
  large as in the middle of a box of radius `2 * m` with plus outside.
* `exists_size`: the size `m` of the islands can be chosen for each error `δ` between `exp (-a * n)`
  and `1`.
* `hasPlusPhase`: **for each `d ≥ 2` there is a plus phase at low temperature.**

For the first point the spins in a cube around the site are changed.  This does not lead out of
`plusPhase d n m`, as long as no large component appears, by `mem_of_agree`.  Configurations with a
large component are rare, by `chance_not_short_le`.

The property in the first point is a form of *weak spatial mixing within a phase*.  This notion is
due to R. Gheissari and A. Sinclair, arXiv:2106.11296v4, who prove it at every temperature below the
critical one (Theorem 1.4).  The proof here uses contours and needs a low temperature.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace ColdIsing.Torus

noncomputable section

/-! ## 1. The size of the islands -/

/-- For large `n` there is a number `m` that is large enough for the error `δ` and small against
`n`. -/
theorem exists_size {d n : ℕ} {δ : ℝ} (hn : 1024 * (d + 1) ^ 2 + 48 ≤ n)
    (hδ : Real.exp (-(1 / (16 * ((d : ℝ) + 1)) * (n : ℝ))) ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ m : ℕ, 1 ≤ m ∧ 8 * m + 4 ≤ n ∧
      2 * ((d : ℝ) * (n : ℝ) ^ d * Real.exp (-(m : ℝ))) ≤ δ ∧
      ((2 * m : ℕ) : ℝ) ≤ (2 * (d : ℝ) + 4) * Real.log ((n : ℝ) / δ) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (d : ℝ) + 1 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by linarith
  have hDD : D ≤ D ^ 2 := by nlinarith
  have hnR : 1024 * D ^ 2 + 48 ≤ (n : ℝ) := by
    rw [hD]
    exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hδ0 : 0 < δ := (Real.exp_pos _).trans_le hδ
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log n := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = -Real.log δ := ⟨_, rfl⟩
  have hlog : Real.log ((n : ℝ) / δ) = x + y := by
    rw [Real.log_div hn0.ne' hδ0.ne', hx, hy, sub_eq_add_neg]
  have hx1 : 1 ≤ x := by
    rw [hx]
    exact (Real.le_log_iff_exp_le hn0).2 (Real.exp_one_lt_three.le.trans (by linarith))
  have hy0 : 0 ≤ y := by
    have h₁ := Real.log_nonpos hδ0.le hδ1
    linarith
  -- both logarithms are small against `n`
  have hyn : y * (16 * D) ≤ n := by
    have h₁ : -(1 / (16 * D) * (n : ℝ)) ≤ Real.log δ := by
      rw [hD]
      exact (Real.le_log_iff_exp_le hδ0).2 hδ
    rw [one_div_mul_eq_div] at h₁
    exact (le_div_iff₀ (by linarith)).1 (by linarith)
  have hxn : (x - 32 * D) * (32 * D) ≤ n := by
    have hK : 0 < 32 * D := by linarith
    have h₁ := Real.log_le_sub_one_of_pos (div_pos hn0 hK)
    rw [Real.log_div hn0.ne' hK.ne', ← hx] at h₁
    have h₂ := Real.log_le_sub_one_of_pos hK
    exact (le_div_iff₀ hK).1 (by linarith)
  have hDxy : 1 ≤ D * (x + y) := one_le_mul_of_one_le_of_one_le hD1 (by linarith)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈D * (x + y)⌉₊ := ⟨_, rfl⟩
  have hm₁ : D * (x + y) ≤ m := by
    rw [hm]
    exact Nat.le_ceil _
  have hm₂ : (m : ℝ) < D * (x + y) + 1 := by
    rw [hm]
    exact Nat.ceil_lt_add_one (by linarith)
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · have h₁ : (1 : ℝ) ≤ m := hDxy.trans hm₁
    exact_mod_cast h₁
  · have h₁ : 8 * (m : ℝ) + 4 ≤ n := by nlinarith
    exact_mod_cast h₁
  · rw [hD] at hm₁
    have h₁ : (n : ℝ) ^ d = Real.exp ((d : ℝ) * x) := by
      rw [Real.exp_natCast_mul, hx, Real.exp_log hn0]
    have h₂ : 2 * (d : ℝ) ≤ Real.exp x := by
      rw [hx, Real.exp_log hn0]
      linarith
    have h₃ : x + ((d : ℝ) * x + -(m : ℝ)) ≤ -y := by nlinarith [mul_nonneg hd0 hy0]
    calc 2 * ((d : ℝ) * (n : ℝ) ^ d * Real.exp (-(m : ℝ)))
        = 2 * (d : ℝ) * (Real.exp ((d : ℝ) * x) * Real.exp (-(m : ℝ))) := by
          rw [h₁]
          ring
      _ ≤ Real.exp x * (Real.exp ((d : ℝ) * x) * Real.exp (-(m : ℝ))) :=
          mul_le_mul_of_nonneg_right h₂ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
      _ = Real.exp (x + ((d : ℝ) * x + -(m : ℝ))) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-y) := Real.exp_le_exp.2 h₃
      _ = δ := by rw [hy, neg_neg, Real.exp_log hδ0]
  · rw [hD] at hm₂
    rw [hlog, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith

/-! ## 2. The chance of a plus -/

/-- **In the plus phase a plus is almost as likely as in a box with plus outside**, up to the
probability `δ` of the configurations that are not short. -/
theorem above_plusPhase {d n : ℕ} [NeZero n] (hd : 2 ≤ d) {m : ℕ} (hn : 8 * m + 4 ≤ n) {b δ : ℝ}
    (hb : 0 ≤ b) (hδ : ∀ L : Finset (Config d n), (∀ σ ∈ L, ¬ Short m σ) → chance b L ≤ δ)
    (v : Site d n) : plusInBox d (2 * m) b * chance b (plusPhase d n m) ≤
      ∑ σ ∈ plusPhase d n m, gibbs b σ * FiniteMarkov.spinAt v σ + δ := by
  have hfar : 2 * (2 * m + 1 + 2 * m) + 1 < n := by omega
  obtain ⟨L, hL⟩ : ∃ L : Finset (Config d n), ∀ σ, σ ∈ L ↔ ¬ Short m σ := by
    classical
    exact ⟨univ.filter fun σ ↦ ¬ Short m σ, fun σ ↦ by
      rw [mem_filter, and_iff_right (mem_univ σ)]⟩
  refine plusInBox_mul_chance_le (L := L) hb (by omega)
    (fun σ hσ ↦ exists_shield hd (by omega) (ground_eq_zero hd (by omega) hσ) v)
    (fun σ hσ τ h hs ↦ mem_of_agree hd hfar hσ ((mem_plusPhase.1 hσ).1.mono hs)
      fun y hy ↦ (h y hy).symm)
    (fun τ hτ σ h ↦ ?_) (hδ L fun σ hσ ↦ (hL σ).1 hσ)
  by_cases hs : Short m σ
  · exact Or.inl (mem_of_agree hd hfar hτ hs h)
  · exact Or.inr ((hL σ).2 hs)

/-! ## 3. The theorem -/

/-- **For each `d ≥ 2` the Ising model on the torus has a plus phase at low temperature.** -/
theorem hasPlusPhase {d : ℕ} (hd : 2 ≤ d) : HasPlusPhase d := by
  refine ⟨8 * (d : ℝ) + 1, 2 * (d : ℝ) + 4, fun b hb ↦ ⟨1 / (16 * ((d : ℝ) + 1)), by positivity,
    1024 * (d + 1) ^ 2 + 48, ?_⟩⟩
  intro n _ hn δ hδ hδ1
  obtain ⟨m, hm, hmn, hmδ, hmr⟩ := exists_size hn hδ hδ1
  have hb0 : 0 ≤ b := by
    have h₁ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hrare : ∀ L : Finset (Config d n), (∀ σ ∈ L, ¬ Short m σ) → chance b L ≤ δ :=
    fun L hL ↦ (chance_not_short_le hd hm (by omega) hb hL).trans hmδ
  exact ⟨2 * m, plusPhase d n m, hmr,
    plusPhase_of_above hd hm (by omega) hb hmδ (above_plusPhase hd hmn hb0 hrare)⟩

end

end ColdIsing.Torus
