/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import RatioLimit.Defs
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is known, at least one
where it holds and one where it fails, so that a definition that is accidentally always true or
always false is caught. Nothing here is part of the compared statement.

* `stepProb`: one step has the law `μ`.
* The walk on the trivial group is a step law, aperiodic, and has the strong ratio limit property.
* The walk on the group `{1, -1}` that changes the sign in every step is a step law. It has period 2,
  so it is not aperiodic, and it does not have the strong ratio limit property.
* `IsStepLaw` fails for the zero function, whose sum is not 1, and for the walk on `{1, -1}` that
  never moves, whose support does not generate the group.
-/

set_option autoImplicit false

namespace RatioLimit.ModelTests

open Filter Topology

/-! ### Transition probabilities -/

/-- The transition probabilities of one step are the entries of the matrix `P`. -/
example {G : Type*} [Group G] (μ : G → ℝ) (x y : G) : stepProb μ 1 x y = μ (x⁻¹ * y) := by
  change stepProb μ (0 + 1) x y = _
  rw [stepProb, finsum_eq_single _ x]
  · rw [stepProb, ite_eq_left rfl, one_mul, transition]
  · intro z hz
    rw [stepProb, ite_eq_right (Ne.symm hz), zero_mul]

/-! ### The trivial group -/

/-- The only walk on the trivial group. -/
def rest : Unit → ℝ := fun _ => 1

theorem stepProb_rest (n : ℕ) (x y : Unit) : stepProb rest n x y = 1 := by
  induction n generalizing y with
  | zero => rw [stepProb, ite_eq_left (Subsingleton.elim x y)]
  | succ n ih => rw [stepProb, finsum_unique, ih, one_mul, transition, rest]

example : IsStepLaw rest where
  nonneg _ := zero_le_one
  finite_support := Set.toFinite _
  sum_eq_one := by rw [finsum_unique, rest]
  generates := by
    refine eq_top_iff.2 fun x _ => Subsemigroup.subset_closure (Function.mem_support.2 ?_)
    rw [rest]
    exact one_ne_zero

example : IsAperiodic rest := fun x d h =>
  Nat.dvd_one.1 (h 1 le_rfl (by rw [stepProb_rest]; exact one_pos))

example : StrongRatioLimitProperty rest := fun x y z =>
  ⟨1, (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr fun m => by
    simp only [stepProb_rest, div_one]⟩

/-! ### A walk of period 2 -/

/-- The walk on `{1, -1}` that changes the sign in every step. -/
def flip : ℤˣ → ℝ := fun g => if g = -1 then 1 else 0

theorem stepProb_flip (n : ℕ) (x y : ℤˣ) :
    stepProb flip n x y = if y = x * (-1) ^ n then 1 else 0 := by
  induction n generalizing y with
  | zero =>
    rw [stepProb, pow_zero, mul_one]
    by_cases h : x = y
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  | succ n ih =>
    rw [stepProb, finsum_eq_single _ (x * (-1) ^ n)]
    · rw [ih, ite_eq_left rfl, one_mul, transition, flip]
      refine if_congr ?_ rfl rfl
      rw [inv_mul_eq_iff_eq_mul, pow_succ, mul_assoc]
    · intro z hz
      rw [ih, ite_eq_right hz, zero_mul]

example : IsStepLaw flip where
  nonneg g := by
    rw [flip]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  finite_support := Set.toFinite _
  sum_eq_one := by
    rw [finsum_eq_single flip (-1) fun g hg => ite_eq_right hg]
    exact ite_eq_left rfl
  generates := by
    have h : (-1 : ℤˣ) ∈ Subsemigroup.closure (Function.support flip) := by
      refine Subsemigroup.subset_closure (Function.mem_support.2 ?_)
      rw [flip, ite_eq_left rfl]
      exact one_ne_zero
    refine eq_top_iff.2 fun g _ => ?_
    rcases Int.units_eq_one_or g with rfl | rfl
    · have h2 := Subsemigroup.mul_mem _ h h
      rwa [neg_mul_neg, one_mul] at h2
    · exact h

theorem stepProb_flip_even (k : ℕ) : stepProb flip (2 * k) 1 1 = 1 := by
  rw [stepProb_flip, (even_two_mul k).neg_one_pow, mul_one, ite_eq_left rfl]

theorem stepProb_flip_odd {n : ℕ} (hn : Odd n) : stepProb flip n 1 1 = 0 := by
  rw [stepProb_flip, hn.neg_one_pow, one_mul, ite_eq_right (by decide)]

/-- The walk is at home only at even times, so it is not aperiodic. -/
example : ¬ IsAperiodic flip := by
  intro h
  have h2 : 2 = 1 := h 1 2 fun n _ hn => by
    by_contra hodd
    have ho : Odd n := Nat.not_even_iff_odd.1 fun he => hodd (even_iff_two_dvd.1 he)
    rw [stepProb_flip_odd ho] at hn
    exact lt_irrefl _ hn
  exact absurd h2 (by decide)

/-- The quotients for `x = y = z = 1` are `1` at even times and `0 / 0 = 0` at odd times. -/
example : ¬ StrongRatioLimitProperty flip := by
  intro h
  obtain ⟨L, hL⟩ := h 1 1 1
  have e0 : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 2 * k; omega) tendsto_id
  have e1 : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 2 * k + 1; omega) tendsto_id
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 L) := (hL.comp e0).congr fun k => by
    change stepProb flip (2 * k) 1 1 / stepProb flip (2 * k) 1 1 = 1
    rw [stepProb_flip_even, div_one]
  have h0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 L) := (hL.comp e1).congr fun k => by
    change stepProb flip (2 * k + 1) 1 1 / stepProb flip (2 * k + 1) 1 1 = 0
    rw [stepProb_flip_odd ⟨k, rfl⟩, div_zero]
  exact one_ne_zero ((tendsto_nhds_unique h1 tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique h0 tendsto_const_nhds) : (1 : ℝ) = 0)

/-! ### Functions that are no step laws -/

/-- The zero function has sum 0. -/
example {G : Type*} [Group G] : ¬ IsStepLaw (fun _ : G => (0 : ℝ)) := by
  intro h
  exact zero_ne_one (finsum_zero.symm.trans h.sum_eq_one)

/-- The walk on `{1, -1}` that never moves. -/
def stay : ℤˣ → ℝ := fun g => if g = 1 then 1 else 0

/-- Its support `{1}` does not generate the group. -/
example : ¬ IsStepLaw stay := by
  intro h
  have hle : Subsemigroup.closure (Function.support stay) ≤
      (⊥ : Submonoid ℤˣ).toSubsemigroup := by
    refine Subsemigroup.closure_le.2 fun g hg => ?_
    refine SetLike.mem_coe.2 (Submonoid.mem_toSubsemigroup.2 (Submonoid.mem_bot.2 ?_))
    by_contra hne
    exact Function.mem_support.1 hg (ite_eq_right hne)
  have h1 : (-1 : ℤˣ) ∈ (⊥ : Submonoid ℤˣ).toSubsemigroup :=
    hle (by rw [h.generates]; exact Subsemigroup.mem_top _)
  exact absurd (Submonoid.mem_bot.1 (Submonoid.mem_toSubsemigroup.1 h1)) (by decide)

end RatioLimit.ModelTests
