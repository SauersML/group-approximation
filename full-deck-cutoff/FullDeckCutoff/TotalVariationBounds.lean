/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FullDeckCutoff.TotalVariation

/-!
# Bounds for the total variation distance

* `tv_le_one`: the distance of two probabilities is at most `1`.
* `sum_sub_sum_le_tv`: every event gives a lower bound. This is how lower bounds for mixing times are proved: find an
  event that is likely under one law and unlikely under the other.
-/

@[expose] public section


set_option autoImplicit false

open Finset

namespace FiniteMarkov

variable {Ω : Type*} [Fintype Ω]

theorem tv_le_one {μ ν : Ω → ℝ} (hμ : IsProbability μ) (hν : IsProbability ν) : tv μ ν ≤ 1 := by
  have h : ∑ x, |μ x - ν x| ≤ ∑ x, (μ x + ν x) := by
    refine sum_le_sum fun x _ ↦ ?_
    have h1 := hμ.nonneg x
    have h2 := hν.nonneg x
    rw [abs_le]
    constructor <;> linarith
  rw [sum_add_distrib, hμ.sum_eq_one, hν.sum_eq_one] at h
  unfold tv
  linarith

/-- Every event gives a lower bound for the total variation distance. -/
theorem sum_sub_sum_le_tv {μ ν : Ω → ℝ} (h : ∑ x, μ x = ∑ x, ν x) (E : Finset Ω) :
    ∑ x ∈ E, μ x - ∑ x ∈ E, ν x ≤ tv μ ν := by
  classical
  have h0 : ∑ x ∈ E, (μ x - ν x) + ∑ x ∈ Eᶜ, (μ x - ν x) = 0 := by
    rw [sum_add_sum_compl, sum_sub_distrib, h, sub_self]
  have h1 : ∑ x ∈ E, (μ x - ν x) ≤ ∑ x ∈ E, |μ x - ν x| := sum_le_sum fun _ _ ↦ le_abs_self _
  have h2 : -∑ x ∈ Eᶜ, (μ x - ν x) ≤ ∑ x ∈ Eᶜ, |μ x - ν x| := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun _ _ ↦ neg_le_abs _
  have h3 : ∑ x ∈ E, |μ x - ν x| + ∑ x ∈ Eᶜ, |μ x - ν x| = ∑ x, |μ x - ν x| :=
    sum_add_sum_compl _ _
  rw [← sum_sub_distrib]
  unfold tv
  linarith

end FiniteMarkov
