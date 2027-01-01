/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Loops.Statement
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Ring

/-!
# Jumps round a loop balance

A configuration `s : σ → Bool` tells which steps go up (`true`) and which carry a particle (`false`).
The matrix `jumpMatrix a b` is the generator of the single jump from step `a` to step `b`.  Its rows
sum to zero.  The column of `s` sums to `1` if `s` is up at `a`, minus `1` if `s` is up at `b`.  So
round a closed loop the columns of the sum of the jumps cancel: rates in and rates out agree.

The matrices that connect only configurations with the same number of steps up, and whose rows and
columns sum to zero, form a linear space, `balanced n`.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Loops

/-- One round of a loop, counted in both directions. -/
theorem loopBalance : Statement.LoopBalance := by
  intro σ η x n hx
  have key : ∀ k, (if η (x k) = true ∧ η (x (k + 1)) = false then (1 : ℤ) else 0) -
      (if η (x k) = false ∧ η (x (k + 1)) = true then (1 : ℤ) else 0) =
      (if η (x k) = true then 1 else 0) - (if η (x (k + 1)) = true then 1 else 0) := by
    intro k
    cases η (x k) <;> cases η (x (k + 1)) <;> simp
  have h : ((#{k ∈ range n | η (x k) = true ∧ η (x (k + 1)) = false} : ℕ) : ℤ) -
      ((#{k ∈ range n | η (x k) = false ∧ η (x (k + 1)) = true} : ℕ) : ℤ) = 0 := by
    rw [natCast_card_filter, natCast_card_filter, ← sum_sub_distrib,
      sum_congr rfl fun k _ ↦ key k,
      sum_range_sub' (fun k ↦ if η (x k) = true then (1 : ℤ) else 0) n, hx, sub_self]
  omega

/-! ### The matrix of one jump -/

section Jump

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The generator of the jump of a particle from step `a` to step `b`, at rate one. -/
noncomputable def jumpMatrix (a b : σ) : Matrix (σ → Bool) (σ → Bool) ℝ :=
  Matrix.of fun s s' ↦ if s a = false ∧ s b = true then
    (if s' = s ∘ Equiv.swap a b then 1 else 0) - (if s' = s then 1 else 0) else 0

theorem jumpMatrix_apply (a b : σ) (s s' : σ → Bool) :
    jumpMatrix a b s s' = if s a = false ∧ s b = true then
      (if s' = s ∘ Equiv.swap a b then 1 else 0) - (if s' = s then 1 else 0) else 0 :=
  rfl

omit [Fintype σ] in
theorem comp_swap_comp_swap (a b : σ) (s : σ → Bool) :
    (s ∘ Equiv.swap a b) ∘ Equiv.swap a b = s := by
  funext k
  exact congrArg s (Equiv.swap_apply_self a b k)

theorem jumpMatrix_row (a b : σ) (s : σ → Bool) : ∑ s', jumpMatrix a b s s' = 0 := by
  by_cases h : s a = false ∧ s b = true
  · have e : ∀ s', jumpMatrix a b s s' =
        (if s' = s ∘ Equiv.swap a b then (1 : ℝ) else 0) - (if s' = s then (1 : ℝ) else 0) :=
      fun s' ↦ (jumpMatrix_apply a b s s').trans (if_pos h)
    rw [sum_congr rfl fun s' _ ↦ e s', sum_sub_distrib, sum_ite_eq', sum_ite_eq',
      if_pos (mem_univ _), if_pos (mem_univ _), sub_self]
  · exact sum_eq_zero fun s' _ ↦ (jumpMatrix_apply a b s s').trans (if_neg h)

theorem jumpMatrix_col (a b : σ) (s' : σ → Bool) :
    ∑ s, jumpMatrix a b s s' = (if s' a = true then 1 else 0) - (if s' b = true then 1 else 0) := by
  have e : ∀ s, jumpMatrix a b s s' =
      (if s = s' ∘ Equiv.swap a b then (if s a = false ∧ s b = true then (1 : ℝ) else 0) else 0) -
      (if s = s' then (if s a = false ∧ s b = true then (1 : ℝ) else 0) else 0) := by
    intro s
    have e1 : s' = s ∘ Equiv.swap a b ↔ s = s' ∘ Equiv.swap a b := by
      constructor
      · intro h
        rw [h, comp_swap_comp_swap]
      · intro h
        rw [h, comp_swap_comp_swap]
    have e2 : s' = s ↔ s = s' := eq_comm
    rw [jumpMatrix_apply, if_congr e1 rfl rfl, if_congr e2 rfl rfl]
    by_cases h : s a = false ∧ s b = true
    · simp only [if_pos h]
    · simp only [if_neg h, ite_self, sub_self]
  rw [sum_congr rfl fun s _ ↦ e s, sum_sub_distrib, sum_ite_eq', sum_ite_eq',
    if_pos (mem_univ _), if_pos (mem_univ _)]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  cases s' a <;> cases s' b <;> simp

end Jump

/-! ### Balanced matrices on the paths in a window -/

variable {n : ℕ}

/-- The sum of the steps does not change if the steps are permuted. -/
theorem rise_comp (s : Fin n → Bool) (τ : Equiv.Perm (Fin n)) : rise (s ∘ τ) = rise s :=
  Equiv.sum_comp τ fun l ↦ if s l then (1 : ℤ) else -1

/-- The matrices that connect only paths with the same ends and whose rows and columns sum to
zero. -/
def balanced (n : ℕ) : Submodule ℝ (Matrix (Fin n → Bool) (Fin n → Bool) ℝ) where
  carrier := {W | (∀ s s', rise s ≠ rise s' → W s s' = 0) ∧ (∀ s, ∑ s', W s s' = 0) ∧
    ∀ s', ∑ s, W s s' = 0}
  add_mem' := by
    rintro A B ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨fun s s' h ↦ ?_, fun s ↦ ?_, fun s' ↦ ?_⟩
    · rw [Matrix.add_apply, a1 s s' h, b1 s s' h, add_zero]
    · simp only [Matrix.add_apply, sum_add_distrib, a2, b2, add_zero]
    · simp only [Matrix.add_apply, sum_add_distrib, a3, b3, add_zero]
  zero_mem' :=
    ⟨fun _ _ _ ↦ rfl, fun _ ↦ sum_eq_zero fun _ _ ↦ rfl, fun _ ↦ sum_eq_zero fun _ _ ↦ rfl⟩
  smul_mem' := by
    rintro c A ⟨a1, a2, a3⟩
    refine ⟨fun s s' h ↦ ?_, fun s ↦ ?_, fun s' ↦ ?_⟩
    · rw [Matrix.smul_apply, a1 s s' h, smul_zero]
    · simp only [Matrix.smul_apply, ← smul_sum, a2, smul_zero]
    · simp only [Matrix.smul_apply, ← smul_sum, a3, smul_zero]

/-- A jump keeps the ends of the path. -/
theorem jumpMatrix_eq_zero (a b : Fin n) (s s' : Fin n → Bool) (h : rise s ≠ rise s') :
    jumpMatrix a b s s' = 0 := by
  rw [jumpMatrix_apply]
  by_cases hs : s a = false ∧ s b = true
  · have h1 : ¬ s' = s ∘ Equiv.swap a b := by
      intro e
      exact h (by rw [e, rise_comp])
    have h2 : ¬ s' = s := by
      intro e
      exact h (by rw [e])
    rw [if_pos hs, if_neg h1, if_neg h2, sub_self]
  · exact if_neg hs

/-- **The jumps round a closed loop are balanced.** -/
theorem loop_mem_balanced (x : ℕ → Fin n) (L : ℕ) (hx : x L = x 0) :
    ∑ k ∈ range L, jumpMatrix (x k) (x (k + 1)) ∈ balanced n := by
  refine ⟨fun s s' h ↦ ?_, fun s ↦ ?_, fun s' ↦ ?_⟩
  · rw [Matrix.sum_apply]
    exact sum_eq_zero fun k _ ↦ jumpMatrix_eq_zero _ _ s s' h
  · simp only [Matrix.sum_apply]
    rw [sum_comm]
    exact sum_eq_zero fun k _ ↦ jumpMatrix_row _ _ s
  · simp only [Matrix.sum_apply]
    rw [sum_comm, sum_congr rfl fun k _ ↦ jumpMatrix_col (x k) (x (k + 1)) s',
      sum_range_sub' (fun k ↦ if s' (x k) = true then (1 : ℝ) else 0) L, hx, sub_self]

end FiniteRangeExclusion.Growth.Loops
