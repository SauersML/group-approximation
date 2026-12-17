/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.MarkovChain.Semigroup

/-!
# Markov chains given by moves

Many chains are described by a finite set of *moves*: from `x` the move `i` leads to `T x i`, and it
happens at rate `c x i`.  Examples are the flips of single spins, or the births and deaths of
objects.  `ofMoves c T` is the generator of this chain.

* `sum_ofMoves_mul`: how the generator acts on functions.
* `energy_ofMoves`: the energy is a sum over the moves.
* `reversible_ofMoves`: detailed balance, if each move `i` is undone by a move `σ i`.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteMarkov

variable {Ω I : Type*} [DecidableEq Ω] [Fintype I]

/-- The generator of the chain that goes from `x` to `T x i` at rate `c x i`, for each move `i`. -/
def ofMoves (c : Ω → I → ℝ) (T : Ω → I → Ω) : Matrix Ω Ω ℝ :=
  Matrix.of fun x y ↦ ∑ i, c x i * ((if T x i = y then (1 : ℝ) else 0) - if x = y then 1 else 0)

theorem ofMoves_apply (c : Ω → I → ℝ) (T : Ω → I → Ω) (x y : Ω) : ofMoves c T x y =
    ∑ i, c x i * ((if T x i = y then (1 : ℝ) else 0) - if x = y then 1 else 0) :=
  rfl

/-- Detailed balance for a chain given by moves.  The move `i` is undone by the move `σ i`. -/
theorem reversible_ofMoves {μ : Ω → ℝ} {c : Ω → I → ℝ} {T : Ω → I → Ω} {σ : I → I}
    (hσ : Function.Involutive σ)
    (h : ∀ x i, c x i ≠ 0 → T (T x i) (σ i) = x ∧ μ x * c x i = μ (T x i) * c (T x i) (σ i)) :
    Reversible μ (ofMoves c T) := by
  intro x y
  by_cases hxy : x = y
  · rw [hxy]
  · have e : ∀ u v, u ≠ v → μ u * ofMoves c T u v = ∑ i, if T u i = v then μ u * c u i else 0 := by
      intro u v huv
      rw [ofMoves_apply, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [ite_eq_right huv, sub_zero]
      split_ifs
      · rw [mul_one]
      · rw [mul_zero, mul_zero]
    have hzero : ∀ u v j, ¬(T u j = v ∧ c u j ≠ 0) →
        (if T u j = v then μ u * c u j else 0) = 0 := by
      intro u v j hn
      by_cases h1 : T u j = v
      · have h2 : c u j = 0 := by
          by_contra h3
          exact hn ⟨h1, h3⟩
        rw [ite_eq_left h1, h2, mul_zero]
      · rw [ite_eq_right h1]
    have key : ∀ u v j, T u j = v → c u j ≠ 0 →
        T v (σ j) = u ∧ μ u * c u j = μ v * c v (σ j) := by
      intro u v j huv hc
      have h1 := h u j hc
      rwa [huv] at h1
    rw [e x y hxy, e y x (Ne.symm hxy),
      ← Equiv.sum_comp hσ.toPerm fun i ↦ if T y i = x then μ y * c y i else 0]
    refine sum_congr rfl fun i _ ↦ ?_
    change (if T x i = y then μ x * c x i else 0) = if T y (σ i) = x then μ y * c y (σ i) else 0
    by_cases h1 : T x i = y ∧ c x i ≠ 0
    · obtain ⟨h2, h3⟩ := key x y i h1.1 h1.2
      rw [ite_eq_left h1.1, ite_eq_left h2, h3]
    · by_cases h2 : T y (σ i) = x ∧ c y (σ i) ≠ 0
      · obtain ⟨h3, h4⟩ := key y x (σ i) h2.1 h2.2
        rw [hσ i] at h3 h4
        rw [ite_eq_left h3, ite_eq_left h2.1, h4]
      · rw [hzero x y i h1, hzero y x (σ i) h2]

variable [Fintype Ω]

/-- The generator of a chain given by moves, applied to a function. -/
theorem sum_ofMoves_mul (c : Ω → I → ℝ) (T : Ω → I → Ω) (x : Ω) (g : Ω → ℝ) :
    ∑ y, ofMoves c T x y * g y = ∑ i, c x i * (g (T x i) - g x) := by
  simp only [ofMoves_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  have h : ∀ y, c x i * ((if T x i = y then (1 : ℝ) else 0) - if x = y then 1 else 0) * g y =
      c x i * ((if T x i = y then g y else 0) - if x = y then g y else 0) := by
    intro y
    split_ifs <;> ring
  simp only [h]
  rw [← mul_sum, sum_sub_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]

theorem isGenerator_ofMoves {c : Ω → I → ℝ} (hc : ∀ x i, 0 ≤ c x i) (T : Ω → I → Ω) :
    IsGenerator (ofMoves c T) where
  nonneg x y hxy := by
    rw [ofMoves_apply]
    refine sum_nonneg fun i _ ↦ mul_nonneg (hc x i) ?_
    rw [ite_eq_right hxy, sub_zero]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  sum_eq_zero x := by
    simpa using sum_ofMoves_mul c T x fun _ ↦ 1

/-- The energy of a function for a chain given by moves. -/
theorem energy_ofMoves (μ : Ω → ℝ) (c : Ω → I → ℝ) (T : Ω → I → Ω) (f : Ω → ℝ) :
    energy μ (ofMoves c T) f = (∑ x, ∑ i, μ x * c x i * (f x - f (T x i)) ^ 2) / 2 := by
  rw [energy]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  calc ∑ y, μ x * ofMoves c T x y * (f x - f y) ^ 2
      = μ x * ∑ y, ofMoves c T x y * (f x - f y) ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ ↦ mul_assoc _ _ _
    _ = μ x * ∑ i, c x i * ((f x - f (T x i)) ^ 2 - (f x - f x) ^ 2) := by
        rw [sum_ofMoves_mul c T x fun y ↦ (f x - f y) ^ 2]
    _ = ∑ i, μ x * c x i * (f x - f (T x i)) ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ ↦ by ring

end FiniteMarkov
