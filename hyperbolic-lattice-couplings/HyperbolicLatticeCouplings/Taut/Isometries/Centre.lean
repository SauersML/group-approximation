/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Bounded orbits give fixed points

Let `E` be a complete normed space with

  `‖a + b‖ ^ r + ‖a - b‖ ^ r ≤ 2 ^ (r - 1) (‖a‖ ^ r + ‖b‖ ^ r)`

for one `r > 0`. By J. A. Clarkson's inequality `L ^ r` is such a space for `2 ≤ r`. If a group acts
on `E` by isometries and one orbit is bounded, there is a fixed point (`exists_fixed_of_bounded`):
the centre of the smallest ball that contains the orbit. That uniformly convex spaces have such
centres is well known.
-/

set_option autoImplicit false

@[expose] public section

open Filter Topology

namespace HyperbolicLatticeCouplings.Lib.Taut.Isometries

variable {E : Type*} [NormedAddCommGroup E]

/-- All points of the family `p` have a distance of at most `R` from `x`. -/
def Within {ι : Type*} (p : ι → E) (x : E) (R : ℝ) : Prop := ∀ i, ‖p i - x‖ ≤ R

variable [NormedSpace ℝ E] {ι : Type*} [Nonempty ι] {r : ℝ}

theorem midpoint_le (hr : 0 < r)
    (hE : ∀ a b : E, ‖a + b‖ ^ r + ‖a - b‖ ^ r ≤ 2 ^ (r - 1) * (‖a‖ ^ r + ‖b‖ ^ r))
    {u v : E} {R : ℝ} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖(1 / 2 : ℝ) • (u + v)‖ ^ r + (‖u - v‖ / 2) ^ r ≤ R ^ r := by
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hT : (0 : ℝ) < 2 ^ (r - 1) := Real.rpow_pos_of_pos two_pos _
  have e : (2 : ℝ) ^ r = 2 ^ (r - 1) * 2 := by
    rw [← Real.rpow_add_one two_ne_zero, sub_add_cancel]
  have k1 : ‖u + v‖ ^ r = 2 ^ r * ‖(1 / 2 : ℝ) • (u + v)‖ ^ r := by
    rw [← Real.mul_rpow two_pos.le (norm_nonneg _), norm_smul, Real.norm_of_nonneg h2,
      ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
  have k2 : ‖u - v‖ ^ r = 2 ^ r * (‖u - v‖ / 2) ^ r := by
    rw [← Real.mul_rpow two_pos.le (div_nonneg (norm_nonneg _) two_pos.le)]
    congr 1
    ring
  have h3 := hE u v
  have h4 : 2 ^ (r - 1) * (‖u‖ ^ r + ‖v‖ ^ r) ≤ 2 ^ (r - 1) * (R ^ r + R ^ r) :=
    mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hu hr.le)
      (Real.rpow_le_rpow (norm_nonneg _) hv hr.le)) hT.le
  rw [k1, k2, e] at h3
  have h5 : 2 ^ (r - 1) * 2 * (‖(1 / 2 : ℝ) • (u + v)‖ ^ r + (‖u - v‖ / 2) ^ r) ≤
      2 ^ (r - 1) * 2 * R ^ r := by linarith
  exact le_of_mul_le_mul_left h5 (mul_pos hT two_pos)

/-- Two points that are almost as good as the best one are close to each other. -/
theorem half_norm_sub_le (hr : 0 < r)
    (hE : ∀ a b : E, ‖a + b‖ ^ r + ‖a - b‖ ^ r ≤ 2 ^ (r - 1) * (‖a‖ ^ r + ‖b‖ ^ r))
    {p : ι → E} {x y : E} {R I : ℝ} (hI0 : 0 ≤ I)
    (hI : ∀ z S, 0 ≤ S → Within p z S → I ≤ S) (hx : Within p x R) (hy : Within p y R) :
    (‖x - y‖ / 2) ^ r ≤ R ^ r - I ^ r := by
  have h1 : ∀ i, ‖p i - (1 / 2 : ℝ) • (x + y)‖ ^ r ≤ R ^ r - (‖x - y‖ / 2) ^ r := fun i => by
    have h2 := midpoint_le hr hE (hx i) (hy i)
    have e1 : (1 / 2 : ℝ) • (p i - x + (p i - y)) = p i - (1 / 2 : ℝ) • (x + y) := by
      have e2 : p i - x + (p i - y) = (2 : ℝ) • p i - (x + y) := by
        rw [two_smul]
        abel
      rw [e2, smul_sub, smul_smul, one_div_mul_cancel two_ne_zero, one_smul]
    have e3 : ‖p i - x - (p i - y)‖ = ‖x - y‖ := by
      rw [sub_sub_sub_cancel_left, norm_sub_rev]
    rw [e1, e3] at h2
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = R ^ r - (‖x - y‖ / 2) ^ r := ⟨_, rfl⟩
  rw [← hQ] at h1
  have hQ0 : 0 ≤ Q := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (Real.rpow_nonneg (norm_nonneg _) r).trans (h1 i)
  have h3 : I ≤ Q ^ r⁻¹ := hI ((1 / 2 : ℝ) • (x + y)) _ (Real.rpow_nonneg hQ0 _) fun i => by
    rw [← Real.rpow_rpow_inv (norm_nonneg (p i - (1 / 2 : ℝ) • (x + y))) hr.ne']
    exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) r) (h1 i) (inv_nonneg.2 hr.le)
  have h4 := Real.rpow_le_rpow hI0 h3 hr.le
  rw [Real.rpow_inv_rpow hQ0 hr.ne', hQ] at h4
  linarith

/-- **A bounded family has a centre.** -/
theorem exists_centre [CompleteSpace E] (hr : 0 < r)
    (hE : ∀ a b : E, ‖a + b‖ ^ r + ‖a - b‖ ^ r ≤ 2 ^ (r - 1) * (‖a‖ ^ r + ‖b‖ ^ r))
    {p : ι → E} {M : ℝ} (hM : Within p 0 M) :
    ∃ (x : E) (I : ℝ), 0 ≤ I ∧ (∀ z S, 0 ≤ S → Within p z S → I ≤ S) ∧ Within p x I := by
  obtain ⟨A, hA⟩ : ∃ A : Set ℝ, A = {S | 0 ≤ S ∧ ∃ z, Within p z S} := ⟨_, rfl⟩
  have hne : A.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    rw [hA]
    exact ⟨M, (norm_nonneg _).trans (hM i), 0, hM⟩
  have hbd : BddBelow A := ⟨0, fun S hS => by
    rw [hA] at hS
    exact hS.1⟩
  obtain ⟨I, hI⟩ : ∃ I, I = sInf A := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by
    rw [hI]
    refine le_csInf hne fun S hS => ?_
    rw [hA] at hS
    exact hS.1
  have hmin : ∀ z S, 0 ≤ S → Within p z S → I ≤ S := fun z S h0 hS => by
    rw [hI]
    refine csInf_le hbd ?_
    rw [hA]
    exact ⟨h0, z, hS⟩
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => one_div_pos.2 (by positivity)
  have hex : ∀ n : ℕ, ∃ z, Within p z (I + 1 / ((n : ℝ) + 1)) := fun n => by
    have h1 : sInf A < I + 1 / ((n : ℝ) + 1) := by
      rw [← hI]
      exact lt_add_of_pos_right I (hpos n)
    obtain ⟨S, hS, hlt⟩ := exists_lt_of_csInf_lt hne h1
    rw [hA] at hS
    obtain ⟨-, z, hz⟩ := hS
    exact ⟨z, fun i => (hz i).trans hlt.le⟩
  choose x hx using hex
  have hmono : ∀ N n : ℕ, N ≤ n → Within p (x n) (I + 1 / ((N : ℝ) + 1)) := fun N n h i => by
    refine (hx n i).trans (add_le_add_right ?_ I)
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.2 h) 1)
  have hlim : Tendsto (fun n : ℕ => I + 1 / ((n : ℝ) + 1)) atTop (𝓝 I) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add I
    rwa [add_zero] at h
  have hlim2 : Tendsto (fun n : ℕ => 2 * ((I + 1 / ((n : ℝ) + 1)) ^ r - I ^ r) ^ r⁻¹) atTop
      (𝓝 0) := by
    have h := (((hlim.rpow_const (Or.inr hr.le)).sub_const (I ^ r)).rpow_const
      (Or.inr (inv_nonneg.2 hr.le))).const_mul 2
    rwa [sub_self, Real.zero_rpow (inv_ne_zero hr.ne'), mul_zero] at h
  have hc : CauchySeq x := by
    refine cauchySeq_of_le_tendsto_0 _ (fun n k N hn hk => ?_) hlim2
    have h1 := half_norm_sub_le hr hE hI0 hmin (hmono N n hn) (hmono N k hk)
    have h2 : 0 ≤ ‖x n - x k‖ / 2 := div_nonneg (norm_nonneg _) two_pos.le
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg h2 r) h1 (inv_nonneg.2 hr.le)
    rw [Real.rpow_rpow_inv h2 hr.ne'] at h3
    have h4 : ‖x n - x k‖ ≤ 2 * ((I + 1 / ((N : ℝ) + 1)) ^ r - I ^ r) ^ r⁻¹ := by linarith
    exact (dist_eq_norm (x n) (x k)).trans_le h4
  obtain ⟨c, hcl⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨c, I, hI0, hmin, fun i =>
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hcl).norm hlim fun n => hx n i⟩

/-- **An action by isometries with a bounded orbit has a fixed point.** -/
theorem exists_fixed_of_bounded [CompleteSpace E] (hr : 0 < r)
    (hE : ∀ a b : E, ‖a + b‖ ^ r + ‖a - b‖ ^ r ≤ 2 ^ (r - 1) * (‖a‖ ^ r + ‖b‖ ^ r))
    {G : Type*} [Group G] (ρ : G →* (E ≃ᵢ E)) {M : ℝ} (hM : ∀ g, ‖ρ g 0‖ ≤ M) :
    ∃ x, ∀ g, ρ g x = x := by
  have hM' : Within (fun g => ρ g 0) 0 M := fun g => by
    rw [sub_zero]
    exact hM g
  obtain ⟨x, I, hI0, hmin, hx⟩ := exists_centre hr hE hM'
  refine ⟨x, fun g => ?_⟩
  have h1 : Within (fun g => ρ g 0) (ρ g x) I := fun k => by
    have e : ρ k 0 = ρ g (ρ (g⁻¹ * k) 0) := by
      rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]
    change ‖ρ k 0 - ρ g x‖ ≤ I
    rw [e, ← dist_eq_norm, (ρ g).dist_eq, dist_eq_norm]
    exact hx (g⁻¹ * k)
  have h2 := half_norm_sub_le hr hE hI0 hmin h1 hx
  rw [sub_self] at h2
  by_contra hne
  have h3 : 0 < ‖ρ g x - x‖ / 2 := div_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) two_pos
  exact absurd h2 (not_le.2 (Real.rpow_pos_of_pos h3 r))

end HyperbolicLatticeCouplings.Lib.Taut.Isometries
