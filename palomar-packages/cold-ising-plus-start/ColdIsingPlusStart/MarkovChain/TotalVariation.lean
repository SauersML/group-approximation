/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.MarkovChain.Semigroup

/-!
# Total variation distance and one step of a Markov chain

* `tv`: the total variation distance of two probabilities on a finite set.
* `IsKernel`, `push`: transition probabilities, and the law after one step.
* `IsKernel.tv_push_le`: a step with the same transition probabilities does not increase the distance.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteMarkov

variable {Ω : Type*} [Fintype Ω]

/-- The total variation distance of two probabilities. -/
noncomputable def tv (μ ν : Ω → ℝ) : ℝ :=
  (∑ x, |μ x - ν x|) / 2

theorem tv_self (μ : Ω → ℝ) : tv μ μ = 0 := by
  simp [tv]

theorem tv_nonneg (μ ν : Ω → ℝ) : 0 ≤ tv μ ν :=
  div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_two

theorem tv_triangle (μ ν ρ : Ω → ℝ) : tv μ ρ ≤ tv μ ν + tv ν ρ := by
  have h : ∑ x, |μ x - ρ x| ≤ ∑ x, |μ x - ν x| + ∑ x, |ν x - ρ x| := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun x _ ↦ abs_sub_le (μ x) (ν x) (ρ x)
  unfold tv
  linarith

/-! ## One step of a chain in discrete time -/

/-- A matrix of transition probabilities. -/
structure IsKernel (K : Matrix Ω Ω ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  sum_eq_one : ∀ x, ∑ y, K x y = 1

/-- The law after one step with the transition probabilities `K`, if the start has the law `ν`. -/
def push (ν : Ω → ℝ) (K : Matrix Ω Ω ℝ) (y : Ω) : ℝ :=
  ∑ x, ν x * K x y

theorem IsKernel.isProbability_push {K : Matrix Ω Ω ℝ} (hK : IsKernel K) {ν : Ω → ℝ}
    (hν : IsProbability ν) : IsProbability (push ν K) where
  nonneg y := sum_nonneg fun x _ ↦ mul_nonneg (hν.nonneg x) (hK.nonneg x y)
  sum_eq_one := by
    simp only [push]
    rw [sum_comm, ← hν.sum_eq_one]
    exact sum_congr rfl fun x _ ↦ by rw [← mul_sum, hK.sum_eq_one x, mul_one]

/-- A step with the same transition probabilities does not increase the distance. -/
theorem IsKernel.tv_push_le {K : Matrix Ω Ω ℝ} (hK : IsKernel K) (μ ν : Ω → ℝ) :
    tv (push μ K) (push ν K) ≤ tv μ ν := by
  have h : ∑ y, |push μ K y - push ν K y| ≤ ∑ x, |μ x - ν x| := by
    calc ∑ y, |push μ K y - push ν K y| ≤ ∑ y, ∑ x, |μ x - ν x| * K x y := by
          refine sum_le_sum fun y _ ↦ ?_
          have e : push μ K y - push ν K y = ∑ x, (μ x - ν x) * K x y := by
            simp only [push, sub_mul, sum_sub_distrib]
          rw [e]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (hK.nonneg x y)]
      _ = ∑ x, |μ x - ν x| := by
          rw [sum_comm]
          exact sum_congr rfl fun x _ ↦ by rw [← mul_sum, hK.sum_eq_one x, mul_one]
  unfold tv
  linarith

theorem push_le_of_le {K : Matrix Ω Ω ℝ} (hK : IsKernel K) {μ ν : Ω → ℝ} {B : ℝ}
    (h : ∀ x, ν x ≤ B * μ x) (y : Ω) : push ν K y ≤ B * push μ K y := by
  simp only [push, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  calc ν x * K x y ≤ B * μ x * K x y := mul_le_mul_of_nonneg_right (h x) (hK.nonneg x y)
    _ = B * (μ x * K x y) := mul_assoc _ _ _

variable [DecidableEq Ω]

theorem IsGenerator.isKernel_semigroup {Q : Matrix Ω Ω ℝ} (hQ : IsGenerator Q) {t : ℝ}
    (ht : 0 ≤ t) : IsKernel (semigroup Q t) :=
  ⟨hQ.semigroup_nonneg ht, hQ.sum_semigroup t⟩

end FiniteMarkov
