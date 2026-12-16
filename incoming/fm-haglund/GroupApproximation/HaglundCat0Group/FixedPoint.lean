/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GroupApproximation.HaglundCat0Group.Comparison
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Isometries of finite order of a complete CAT(0) space have fixed points

[BH], II.2.8, for a cyclic group. The function `F(x) = ∑ d(x, gⁱ p)²` over one orbit is invariant
under `g` and strictly convex, so it has exactly one minimum, and `g` fixes it.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace HaglundCat0Group

variable {X : Type*} [MetricSpace X]

/-- The sum of the squared distances to the first `n` points of the orbit of `p`. -/
noncomputable def orbitSum (g : X ≃ᵢ X) (n : ℕ) (p x : X) : ℝ :=
  ∑ i ∈ Finset.range n, dist x ((g ^ i) p) ^ 2

theorem orbitSum_nonneg (g : X ≃ᵢ X) (n : ℕ) (p x : X) : 0 ≤ orbitSum g n p x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_orbitSum (g : X ≃ᵢ X) (n : ℕ) (p : X) : Continuous (orbitSum g n p) := by
  unfold orbitSum
  fun_prop

theorem orbitSum_apply (g : X ≃ᵢ X) (n : ℕ) (hg : g ^ n = 1) (p x : X) :
    orbitSum g n p (g x) = orbitSum g n p x := by
  have h1 := Finset.sum_range_succ (fun i => dist (g x) ((g ^ i) p) ^ 2) n
  have h2 := Finset.sum_range_succ' (fun i => dist (g x) ((g ^ i) p) ^ 2) n
  have h3 : ∀ i : ℕ, dist (g x) ((g ^ (i + 1)) p) ^ 2 = dist x ((g ^ i) p) ^ 2 := by
    intro i
    rw [pow_succ' g i, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
  have h4 : ∑ i ∈ Finset.range n, dist (g x) ((g ^ (i + 1)) p) ^ 2 =
      ∑ i ∈ Finset.range n, dist x ((g ^ i) p) ^ 2 := Finset.sum_congr rfl fun i _ => h3 i
  unfold orbitSum
  simp only [hg, pow_zero] at h1 h2
  rw [h4] at h2
  linarith

theorem IsCAT0.orbitSum_midpoint (h : IsCAT0 X) (g : X ≃ᵢ X) (n : ℕ) (p x y : X) :
    ∃ m : X, orbitSum g n p m ≤
      orbitSum g n p x / 2 + orbitSum g n p y / 2 - n * (dist x y ^ 2 / 4) := by
  obtain ⟨m, h1, h2⟩ := h.exists_midpoint x y
  refine ⟨m, ?_⟩
  have hs : ∀ i ∈ Finset.range n, dist m ((g ^ i) p) ^ 2 ≤
      dist x ((g ^ i) p) ^ 2 / 2 + dist y ((g ^ i) p) ^ 2 / 2 - dist x y ^ 2 / 4 := by
    intro i _
    have k := h.stewart ((g ^ i) p) x y m (1 / 2) (by norm_num) (by norm_num) h1 h2
    rw [dist_comm _ m, dist_comm _ x, dist_comm _ y] at k
    linarith
  refine (Finset.sum_le_sum hs).trans (le_of_eq ?_)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rfl

/-- An isometry of finite order of a nonempty complete CAT(0) space has a fixed point. -/
theorem IsCAT0.exists_fixed [CompleteSpace X] [Nonempty X] (h : IsCAT0 X) (g : X ≃ᵢ X) (n : ℕ)
    (hn : 0 < n) (hg : g ^ n = 1) : ∃ x : X, g x = x := by
  obtain ⟨p⟩ := ‹Nonempty X›
  have hbdd : BddBelow (Set.range (orbitSum g n p)) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact orbitSum_nonneg g n p x⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ⨅ x, orbitSum g n p x := ⟨_, rfl⟩
  have hlow : ∀ x, I ≤ orbitSum g n p x := fun x => hI ▸ ciInf_le hbdd x
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∀ x y : X, dist x y ^ 2 / 4 ≤ orbitSum g n p x / 2 + orbitSum g n p y / 2 - I := by
    intro x y
    obtain ⟨m, hm⟩ := h.orbitSum_midpoint g n p x y
    have h1 := hlow m
    have h2 : 1 * (dist x y ^ 2 / 4) ≤ n * (dist x y ^ 2 / 4) :=
      mul_le_mul_of_nonneg_right hn1 (by positivity)
    linarith
  have hex : ∀ k : ℕ, ∃ x : X, orbitSum g n p x < I + 1 / ((k : ℝ) + 1) := by
    intro k
    have hk : (⨅ x, orbitSum g n p x) < I + 1 / ((k : ℝ) + 1) := by
      rw [← hI]
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have : Nonempty X := ⟨p⟩
    exact exists_lt_of_ciInf_lt hk
  choose x hx using hex
  have hmono : ∀ N k : ℕ, N ≤ k → 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    intro N k hNk
    have : (N : ℝ) ≤ k := by exact_mod_cast hNk
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc : CauchySeq x := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => √(4 * (1 / ((N : ℝ) + 1)))) ?_ ?_
    · intro a b N ha hb
      apply Real.le_sqrt_of_sq_le
      have h1 := key (x a) (x b)
      have h2 := hx a
      have h3 := hx b
      have h4 := hmono N a ha
      have h5 := hmono N b hb
      linarith
    · have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4).sqrt
      rwa [mul_zero, Real.sqrt_zero] at h1
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  have hle : orbitSum g n p y ≤ I := by
    have h1 : Tendsto (fun k => orbitSum g n p (x k)) atTop (𝓝 (orbitSum g n p y)) :=
      ((continuous_orbitSum g n p).tendsto y).comp hy
    have h2 : Tendsto (fun k : ℕ => I + 1 / ((k : ℝ) + 1)) atTop (𝓝 (I + 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add I
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 fun k => (hx k).le
  refine ⟨y, ?_⟩
  have h1 := key (g y) y
  rw [orbitSum_apply g n hg] at h1
  have h2 : dist (g y) y ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)

end HaglundCat0Group
