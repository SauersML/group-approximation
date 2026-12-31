/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.MarkovChain.Semigroup

/-!
# Cutting a Poincare inequality down to a good set

Lemma 2 of the paper on surfaces, and the change to a law with a bounded density. Both are used to
pass from the free words to the true step (section 6 of that paper).
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov

namespace ColdIsing.Words

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- A law with density at most `B` has at most `B` times the variance. -/
theorem variance_le_of_density {μ ν : Ω → ℝ} (hμ : IsProbability μ) {B : ℝ}
    (h : ∀ x, μ x ≤ B * ν x) (g : Ω → ℝ) : variance μ g ≤ B * variance ν g := by
  refine (variance_le_sum hμ g (mean ν g)).trans ?_
  unfold variance
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)

/-- **Cutting.** If `P` satisfies a weak Poincare inequality for the kernel `R`, then it satisfies
one for the moves of `R` inside a set `G`, at the price of the mass of `R` that crosses the
boundary of `G` and of the probability of the complement. -/
theorem variance_le_of_cut {P : Ω → ℝ} (hP : IsProbability P) {R : Ω → Ω → ℝ}
    (hR : ∀ x y, 0 ≤ R x y) {C δ : ℝ} (hC : 0 ≤ C)
    (h : ∀ (f : Ω → ℝ) (lo hi : ℝ), (∀ x, lo ≤ f x ∧ f x ≤ hi) →
      variance P f ≤ C * (∑ x, ∑ y, P x * R x y * (f x - f y) ^ 2) + δ * (hi - lo) ^ 2)
    (G : Finset Ω) (g : Ω → ℝ) (lo hi : ℝ) (hg : ∀ x, lo ≤ g x ∧ g x ≤ hi) :
    variance P g ≤ 2 * C * (∑ x ∈ G, ∑ y ∈ G, P x * R x y * (g x - g y) ^ 2) +
      (2 * δ + 2 * C * ((∑ x ∈ G, ∑ y ∈ Gᶜ, P x * R x y) + ∑ x ∈ Gᶜ, ∑ y ∈ G, P x * R x y) +
        2 * ∑ x ∈ Gᶜ, P x) * (hi - lo) ^ 2 := by
  rcases isEmpty_or_nonempty Ω with e | ⟨⟨x₀⟩⟩
  · have := hP.sum_eq_one
    rw [Fintype.sum_empty] at this
    exact absurd this zero_ne_one
  obtain ⟨z, hz⟩ : ∃ z, ∀ x ∈ G, z ∈ G := by
    rcases G.eq_empty_or_nonempty with e | ⟨z, hz⟩
    · exact ⟨x₀, fun x hx ↦ by simp [e] at hx⟩
    · exact ⟨z, fun _ _ ↦ hz⟩
  set f : Ω → ℝ := fun x ↦ if x ∈ G then g x else g z with hf
  have fb : ∀ x, lo ≤ f x ∧ f x ≤ hi := by
    intro x
    rw [hf]
    dsimp only
    split_ifs
    · exact hg x
    · exact hg z
  set O := hi - lo with hO
  have sqO : ∀ a b : ℝ, lo ≤ a ∧ a ≤ hi → lo ≤ b ∧ b ≤ hi → (a - b) ^ 2 ≤ O ^ 2 := by
    intro a b ha hb
    refine sq_le_sq' ?_ ?_ <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have mb : lo ≤ mean P f ∧ mean P f ≤ hi := by
    have e : ∀ c : ℝ, ∑ x, P x * c = c := fun c ↦ by rw [← sum_mul, hP.sum_eq_one, one_mul]
    unfold mean
    exact ⟨(e lo).symm.le.trans (sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (fb x).1 (hP.nonneg x)),
      (sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (fb x).2 (hP.nonneg x)).trans (e hi).le⟩
  have step : variance P g ≤ 2 * variance P f + 2 * (∑ x ∈ Gᶜ, P x) * O ^ 2 := by
    refine (variance_le_sum hP g (mean P f)).trans ?_
    have pt : ∀ x, P x * (g x - mean P f) ^ 2 ≤
        2 * (P x * (f x - mean P f) ^ 2) + if x ∈ Gᶜ then 2 * P x * O ^ 2 else 0 := by
      intro x
      have p0 := hP.nonneg x
      split_ifs with c
      · have e : f x = g z := if_neg (mem_compl.1 c)
        have h1 : (g x - f x) ^ 2 ≤ O ^ 2 := sqO _ _ (hg x) (fb x)
        have h2 : (g x - mean P f) ^ 2 ≤ 2 * (f x - mean P f) ^ 2 + 2 * O ^ 2 := by
          nlinarith [sq_nonneg (g x - f x - (f x - mean P f))]
        have := mul_le_mul_of_nonneg_left h2 p0
        linarith
      · have e : f x = g x := if_pos (by simpa using c)
        rw [e, add_zero]
        nlinarith [mul_nonneg p0 (sq_nonneg (g x - mean P f))]
    refine (sum_le_sum fun x _ ↦ pt x).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_ite_mem, univ_inter, ← mul_sum, ← sum_mul, ← mul_sum]
    rfl
  have cut : ∑ x, ∑ y, P x * R x y * (f x - f y) ^ 2 ≤
      (∑ x ∈ G, ∑ y ∈ G, P x * R x y * (g x - g y) ^ 2) +
        ((∑ x ∈ G, ∑ y ∈ Gᶜ, P x * R x y) + ∑ x ∈ Gᶜ, ∑ y ∈ G, P x * R x y) * O ^ 2 := by
    have w0 : ∀ x y, 0 ≤ P x * R x y := fun x y ↦ mul_nonneg (hP.nonneg x) (hR x y)
    have le : ∀ x y, P x * R x y * (f x - f y) ^ 2 ≤ P x * R x y * O ^ 2 := fun x y ↦
      mul_le_mul_of_nonneg_left (sqO _ _ (fb x) (fb y)) (w0 x y)
    rw [← sum_add_sum_compl G, add_mul, sum_mul, sum_mul]
    have a1 : ∑ x ∈ G, ∑ y, P x * R x y * (f x - f y) ^ 2 ≤
        (∑ x ∈ G, ∑ y ∈ G, P x * R x y * (g x - g y) ^ 2) +
          ∑ x ∈ G, (∑ y ∈ Gᶜ, P x * R x y) * O ^ 2 := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun x hx ↦ ?_
      rw [← sum_add_sum_compl G, sum_mul]
      refine add_le_add (le_of_eq (sum_congr rfl fun y hy ↦ ?_)) (sum_le_sum fun y _ ↦ le x y)
      rw [show f x = g x from if_pos hx, show f y = g y from if_pos hy]
    have a2 : ∑ x ∈ Gᶜ, ∑ y, P x * R x y * (f x - f y) ^ 2 ≤
        ∑ x ∈ Gᶜ, (∑ y ∈ G, P x * R x y) * O ^ 2 := by
      refine sum_le_sum fun x hx ↦ ?_
      rw [← sum_add_sum_compl G, sum_mul]
      have z0 : ∑ y ∈ Gᶜ, P x * R x y * (f x - f y) ^ 2 = 0 :=
        sum_eq_zero fun y hy ↦ by
          rw [show f x = g z from if_neg (mem_compl.1 hx),
            show f y = g z from if_neg (mem_compl.1 hy), sub_self, zero_pow two_ne_zero, mul_zero]
      rw [z0, add_zero]
      exact sum_le_sum fun y _ ↦ le x y
    linarith
  have main := h f lo hi fb
  have := mul_le_mul_of_nonneg_left cut hC
  nlinarith

end ColdIsing.Words
