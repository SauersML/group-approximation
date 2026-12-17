/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Logic.Relation

/-!
# Multiplying by a fraction that depends on the residue

Let `P` be a positive number and let `u` give a number `u r` for every residue `r` modulo `P`. The function `next u` sends
`n` to `u r * n / P`, where `r` is the residue of `n`. It halts at `n` if some iterate of `n` has a residue with `u r = 0`.
J. H. Conway showed that such functions can do every computation (*Unpredictable iterations*, 1972). This file has the
definitions and three rules for showing that `next u` halts or does not halt.
-/

@[expose] public section

set_option autoImplicit false

namespace ContractingConjugacyProblem

variable {P : ℕ}

/-- The function `n ↦ u (n mod P) * n / P`. -/
def next (u : ZMod P → ℕ) (n : ℕ) : ℕ := u (n : ZMod P) * n / P

/-- Some iterate of `n` under `next u` has a residue `r` with `u r = 0`. -/
def HaltsAt (u : ZMod P → ℕ) (n : ℕ) : Prop := ∃ k : ℕ, u (((next u)^[k] n : ℕ) : ZMod P) = 0

/-- The function does not halt at `n` itself, and it sends `n` to `m`. -/
def Goes (u : ZMod P → ℕ) (n m : ℕ) : Prop := u (n : ZMod P) ≠ 0 ∧ next u n = m

variable {u : ZMod P → ℕ}

theorem haltsAt_next (n : ℕ) (h : HaltsAt u (next u n)) : HaltsAt u n := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

/-- If `n` comes to `m` after some steps and `next u` halts at `m`, it halts at `n`. -/
theorem haltsAt_of_goes {n m : ℕ} (h : Relation.TransGen (Goes u) n m) : HaltsAt u m → HaltsAt u n := by
  induction h with
  | single h =>
    intro hm
    exact haltsAt_next n (by rwa [h.2])
  | tail _ h ih =>
    intro hm
    exact ih (haltsAt_next _ (by rwa [h.2]))

/-- If `n` comes to `m` after at least one step, then `m` is nearer to the end than `n`. -/
theorem exists_earlier {n m : ℕ} (h : Relation.TransGen (Goes u) n m) :
    ∀ k : ℕ, u (((next u)^[k] n : ℕ) : ZMod P) = 0 → ∃ l < k, u (((next u)^[l] m : ℕ) : ZMod P) = 0 := by
  have one : ∀ a b : ℕ, Goes u a b → ∀ k : ℕ, u (((next u)^[k] a : ℕ) : ZMod P) = 0 →
      ∃ l < k, u (((next u)^[l] b : ℕ) : ZMod P) = 0 := by
    rintro a _ ⟨h0, rfl⟩ k hk
    cases k with
    | zero => exact absurd hk h0
    | succ k => exact ⟨k, Nat.lt_succ_self k, by rwa [Function.iterate_succ_apply] at hk⟩
  induction h with
  | single h => exact one _ _ h
  | tail _ h ih =>
    intro k hk
    obtain ⟨l, hl, h1⟩ := ih k hk
    obtain ⟨i, hi, h2⟩ := one _ _ h l h1
    exact ⟨i, hi.trans hl, h2⟩

/-- If every number in the set `A` comes to a number in `A` after at least one step, then `next u` halts nowhere in `A`. -/
theorem not_haltsAt (A : Set ℕ) (hA : ∀ n ∈ A, ∃ m ∈ A, Relation.TransGen (Goes u) n m) {n : ℕ} (hn : n ∈ A) :
    ¬HaltsAt u n := by
  rintro ⟨k, hk⟩
  induction k using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    obtain ⟨m, hm, h⟩ := hA n hn
    obtain ⟨l, hl, h1⟩ := exists_earlier h k hk
    exact ih l hl hm h1

end ContractingConjugacyProblem
