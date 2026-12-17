/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.MarkovChain.Monotone

/-!
# A set that is hard to leave

Let a chain with generator `Q` be reversible for the probability `μ`, and let `A` be a set of
states. The flux out of `A` is the rate at which the chain in equilibrium jumps from `A` to its
complement. If the start has the law `μ`, conditioned on `A`, then the law of the chain hardly
changes for a time that is short compared with `μ(A)` over the flux.

* `conditioned`: the law `μ`, conditioned on a finite set.
* `IsGenerator.sum_abs_push_sub_le`: the law moves at most at the speed that it has at the start.
* `tv_push_conditioned_le`: the distance from the conditioned law at time `t` is at most `t` times
  the flux, divided by `μ(A)`.
* `flux_le`: if all jumps out of `A` end in `B`, and no state is left at a rate above `r`, then the
  flux is at most `r * μ(B)`.
* `neg_heatBath_apply_self_le`: in the dynamics of spins, no state is left at a rate above the
  number of sites.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteMarkov

variable {Ω : Type*} [DecidableEq Ω]

/-- The law `μ`, conditioned on the set `A`. The total mass of `μ` plays no role, so `μ` may also be
a weight. -/
noncomputable def conditioned (μ : Ω → ℝ) (A : Finset Ω) (x : Ω) : ℝ :=
  if x ∈ A then μ x / ∑ z ∈ A, μ z else 0

variable [Fintype Ω]

/-- The flux out of `A`: the rate of the jumps from `A` to its complement, in equilibrium. -/
def flux (μ : Ω → ℝ) (Q : Matrix Ω Ω ℝ) (A : Finset Ω) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ Aᶜ, μ x * Q x y

theorem isProbability_conditioned {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) {A : Finset Ω}
    (hA : 0 < ∑ z ∈ A, μ z) : IsProbability (conditioned μ A) where
  nonneg x := by
    unfold conditioned
    split_ifs
    · exact div_nonneg (hμ x) hA.le
    · exact le_rfl
  sum_eq_one := by
    simp only [conditioned]
    rw [sum_ite_mem, univ_inter, ← sum_div, div_self hA.ne']

theorem mean_conditioned (μ : Ω → ℝ) (A : Finset Ω) (f : Ω → ℝ) :
    mean (conditioned μ A) f = (∑ x ∈ A, μ x * f x) / ∑ z ∈ A, μ z := by
  have e : ∀ x, conditioned μ A x * f x = if x ∈ A then μ x * f x / ∑ z ∈ A, μ z else 0 := by
    intro x
    unfold conditioned
    split_ifs
    · ring
    · exact zero_mul _
  unfold mean
  rw [sum_congr rfl fun x _ ↦ e x, sum_ite_mem, univ_inter, sum_div]

/-! ## The speed of a law -/

/-- The law of a chain moves at most at the speed that it has at the start. -/
theorem IsGenerator.sum_abs_push_sub_le {Q : Matrix Ω Ω ℝ} (hQ : IsGenerator Q) (ν : Ω → ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    ∑ y, |push ν (semigroup Q t) y - ν y| ≤ t * ∑ y, |push ν Q y| := by
  -- the signs of the differences, as a function of the state
  obtain ⟨s, hs⟩ : ∃ s : Ω → ℝ, ∀ y,
      s y = if 0 ≤ push ν (semigroup Q t) y - ν y then 1 else -1 := ⟨_, fun _ ↦ rfl⟩
  have hs1 : ∀ y, -1 ≤ s y ∧ s y ≤ 1 := by
    intro y
    rw [hs]
    split_ifs <;> norm_num
  have habs : ∀ y, (push ν (semigroup Q t) y - ν y) * s y =
      |push ν (semigroup Q t) y - ν y| := by
    intro y
    rw [hs]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (not_le.1 h)]
  have hd : ∀ u, HasDerivAt (fun u ↦ ∑ x, ν x * evolve Q u s x)
      (∑ y, push ν Q y * evolve Q u s y) u := by
    intro u
    have h1 : ∑ y, push ν Q y * evolve Q u s y = ∑ x, ν x * ∑ y, Q x y * evolve Q u s y :=
      mean_push ν Q (evolve Q u s)
    rw [h1]
    exact HasDerivAt.fun_sum fun x _ ↦ (hasDerivAt_evolve Q s u x).const_mul (ν x)
  have hb : ∀ u, 0 ≤ u → ∑ y, push ν Q y * evolve Q u s y ≤ ∑ y, |push ν Q y| := by
    intro u hu
    refine sum_le_sum fun y _ ↦ ?_
    calc push ν Q y * evolve Q u s y ≤ |push ν Q y * evolve Q u s y| := le_abs_self _
      _ = |push ν Q y| * |evolve Q u s y| := abs_mul _ _
      _ ≤ |push ν Q y| * 1 :=
          mul_le_mul_of_nonneg_left (abs_le.2 (hQ.evolve_mem hu hs1 y)) (abs_nonneg _)
      _ = |push ν Q y| := mul_one _
  have hm : ∑ x, ν x * evolve Q t s x - ∑ x, ν x * evolve Q 0 s x ≤
      (∑ y, |push ν Q y|) * (t - 0) :=
    Convex.image_sub_le_mul_sub_of_deriv_le (convex_Ici (0 : ℝ))
      (f := fun u ↦ ∑ x, ν x * evolve Q u s x)
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hd u).deriv]
        exact hb u (Set.mem_Ici.1 (interior_subset hu)))
      0 (Set.mem_Ici.2 le_rfl) t (Set.mem_Ici.2 ht) ht
  have h1 : ∑ y, push ν (semigroup Q t) y * s y = ∑ x, ν x * evolve Q t s x :=
    mean_push ν (semigroup Q t) s
  calc ∑ y, |push ν (semigroup Q t) y - ν y|
      = ∑ y, push ν (semigroup Q t) y * s y - ∑ y, ν y * s y := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun y _ ↦ by rw [← habs y, sub_mul]
    _ = ∑ x, ν x * evolve Q t s x - ∑ x, ν x * evolve Q 0 s x := by rw [h1, evolve_zero]
    _ ≤ (∑ y, |push ν Q y|) * (t - 0) := hm
    _ = t * ∑ y, |push ν Q y| := by rw [sub_zero, mul_comm]

/-! ## The flux -/

/-- The speed of the conditioned law at the start is twice the flux, divided by the probability of
the set. -/
theorem sum_abs_push_conditioned {μ : Ω → ℝ} (hμ : IsProbability μ) {Q : Matrix Ω Ω ℝ}
    (hQ : IsGenerator Q) (h : Reversible μ Q) {A : Finset Ω} (hA : 0 < ∑ z ∈ A, μ z) :
    ∑ y, |push (conditioned μ A) Q y| = 2 * flux μ Q A / ∑ z ∈ A, μ z := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ z ∈ A, μ z := ⟨_, rfl⟩
  have hp : ∀ y, push (conditioned μ A) Q y = (∑ x ∈ A, μ x * Q x y) / m := by
    intro y
    have e : ∀ x, conditioned μ A x * Q x y = if x ∈ A then μ x * Q x y / m else 0 := by
      intro x
      rw [hm]
      unfold conditioned
      split_ifs
      · ring
      · exact zero_mul _
    unfold push
    rw [sum_congr rfl fun x _ ↦ e x, sum_ite_mem, univ_inter, sum_div]
  rw [← hm] at hA ⊢
  -- outside `A` the law grows, by the jumps out of `A`
  have hout : ∀ y ∈ Aᶜ, |push (conditioned μ A) Q y| = (∑ x ∈ A, μ x * Q x y) / m := by
    intro y hy
    have h1 : 0 ≤ (∑ x ∈ A, μ x * Q x y) / m := by
      refine div_nonneg (sum_nonneg fun x hx ↦ ?_) hA.le
      have hxy : x ≠ y := fun e ↦ mem_compl.1 hy (e ▸ hx)
      exact mul_nonneg (hμ.nonneg x) (hQ.nonneg x y hxy)
    rw [hp y, abs_of_nonneg h1]
  -- inside `A` it falls, by the jumps that would come back
  have hin : ∀ y ∈ A, |push (conditioned μ A) Q y| = (∑ x ∈ Aᶜ, μ y * Q y x) / m := by
    intro y hy
    have h1 : 0 ≤ (∑ x ∈ Aᶜ, μ y * Q y x) / m := by
      refine div_nonneg (sum_nonneg fun x hx ↦ ?_) hA.le
      have hyx : y ≠ x := fun e ↦ mem_compl.1 hx (e ▸ hy)
      exact mul_nonneg (hμ.nonneg y) (hQ.nonneg y x hyx)
    have h2 : ∑ x ∈ A, μ x * Q x y = ∑ x ∈ A, μ y * Q y x := sum_congr rfl fun x _ ↦ h x y
    have h3 : ∑ x ∈ A, μ y * Q y x + ∑ x ∈ Aᶜ, μ y * Q y x = 0 := by
      rw [sum_add_sum_compl, ← mul_sum, hQ.sum_eq_zero y, mul_zero]
    rw [hp y, h2, eq_neg_of_add_eq_zero_left h3, neg_div, abs_neg, abs_of_nonneg h1]
  have h1 : ∑ y ∈ A, ∑ x ∈ Aᶜ, μ y * Q y x = flux μ Q A := rfl
  have h2 : ∑ y ∈ Aᶜ, ∑ x ∈ A, μ x * Q x y = flux μ Q A := by
    unfold flux
    exact sum_comm
  rw [← sum_add_sum_compl A, sum_congr rfl hin, sum_congr rfl hout, ← sum_div, ← sum_div, h1, h2]
  ring

/-- **A set that is hard to leave.**  If the start has the law `μ`, conditioned on `A`, then at time
`t` the law is still within `t` times the flux out of `A`, divided by the probability of `A`. -/
theorem tv_push_conditioned_le {μ : Ω → ℝ} (hμ : IsProbability μ) {Q : Matrix Ω Ω ℝ}
    (hQ : IsGenerator Q) (h : Reversible μ Q) {A : Finset Ω} (hA : 0 < ∑ z ∈ A, μ z) {t : ℝ}
    (ht : 0 ≤ t) :
    tv (push (conditioned μ A) (semigroup Q t)) (conditioned μ A) ≤
      t * flux μ Q A / ∑ z ∈ A, μ z := by
  have h1 := hQ.sum_abs_push_sub_le (conditioned μ A) ht
  have h2 : t * (2 * flux μ Q A / ∑ z ∈ A, μ z) = 2 * (t * flux μ Q A / ∑ z ∈ A, μ z) := by ring
  rw [sum_abs_push_conditioned hμ hQ h hA, h2] at h1
  unfold tv
  linarith

/-- If all jumps out of `A` end in `B`, and no state is left at a rate above `r`, then the flux out
of `A` is at most `r` times the probability of `B`. -/
theorem flux_le {μ : Ω → ℝ} (hμ : IsProbability μ) {Q : Matrix Ω Ω ℝ} (hQ : IsGenerator Q)
    (h : Reversible μ Q) {A B : Finset Ω} {r : ℝ} (hr : ∀ y, -Q y y ≤ r)
    (hB : ∀ x ∈ A, ∀ y ∉ A, Q x y ≠ 0 → y ∈ B) : flux μ Q A ≤ r * ∑ y ∈ B, μ y := by
  have hleave : ∀ y, ∑ x ∈ univ.erase y, Q y x ≤ r := by
    intro y
    have h1 : Q y y + ∑ x ∈ univ.erase y, Q y x = ∑ x, Q y x :=
      add_sum_erase univ (Q y) (mem_univ y)
    have h2 := hQ.sum_eq_zero y
    have h3 := hr y
    linarith
  have hleave0 : ∀ y, 0 ≤ ∑ x ∈ univ.erase y, Q y x := fun y ↦
    sum_nonneg fun x hx ↦ hQ.nonneg y x (ne_of_mem_erase hx).symm
  have hr0 : ∀ y, 0 ≤ r * μ y := fun y ↦
    mul_nonneg ((hleave0 y).trans (hleave y)) (hμ.nonneg y)
  have h1 : ∀ y ∈ Aᶜ, ∑ x ∈ A, μ x * Q x y ≤ if y ∈ B then r * μ y else 0 := by
    intro y hy
    have hyA : y ∉ A := mem_compl.1 hy
    split_ifs with hyB
    · have hsub : A ⊆ univ.erase y := fun x hx ↦
        mem_erase.2 ⟨fun e ↦ hyA (e ▸ hx), mem_univ x⟩
      have h2 : ∑ x ∈ A, Q y x ≤ ∑ x ∈ univ.erase y, Q y x :=
        sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦
          hQ.nonneg y x (ne_of_mem_erase hx).symm
      calc ∑ x ∈ A, μ x * Q x y = μ y * ∑ x ∈ A, Q y x := by
            rw [mul_sum]
            exact sum_congr rfl fun x _ ↦ h x y
        _ ≤ μ y * r := mul_le_mul_of_nonneg_left (h2.trans (hleave y)) (hμ.nonneg y)
        _ = r * μ y := mul_comm _ _
    · refine le_of_eq (sum_eq_zero fun x hx ↦ ?_)
      have h2 : Q x y = 0 := by
        by_contra h3
        exact hyB (hB x hx y hyA h3)
      rw [h2, mul_zero]
  calc flux μ Q A = ∑ y ∈ Aᶜ, ∑ x ∈ A, μ x * Q x y := by
        unfold flux
        exact sum_comm
    _ ≤ ∑ y ∈ Aᶜ, (if y ∈ B then r * μ y else 0) := sum_le_sum h1
    _ ≤ ∑ y, (if y ∈ B then r * μ y else 0) := by
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ ↦ ?_
        split_ifs
        · exact hr0 y
        · exact le_rfl
    _ = r * ∑ y ∈ B, μ y := by rw [sum_ite_mem, univ_inter, mul_sum]

/-! ## Spins -/

/-- In the dynamics of spins, no state is left at a rate above the number of sites. -/
theorem neg_heatBath_apply_self_le {V : Type*} [Fintype V] [DecidableEq V]
    {p : (V → Bool) → V → ℝ} (hp : ∀ σ v, 0 ≤ p σ v ∧ p σ v ≤ 1) (σ : V → Bool) :
    -heatBath p σ σ ≤ Fintype.card V := by
  have hc : ∀ v, 0 ≤ (if σ v then 1 - p σ v else p σ v) ∧
      (if σ v then 1 - p σ v else p σ v) ≤ 1 := by
    intro v
    have h1 := hp σ v
    split_ifs
    · exact ⟨sub_nonneg.2 h1.2, sub_le_self 1 h1.1⟩
    · exact h1
  have e : (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [heatBath, ofMoves_apply, ← sum_neg_distrib, e]
  refine sum_le_sum fun v _ ↦ ?_
  obtain ⟨h1, h2⟩ := hc v
  rw [ite_eq_left (rfl : σ = σ)]
  by_cases h3 : Function.update σ v (!σ v) = σ
  · rw [ite_eq_left h3, sub_self, mul_zero, neg_zero]
    exact zero_le_one
  · rw [ite_eq_right h3, zero_sub, mul_neg_one, neg_neg]
    exact h2

end FiniteMarkov
