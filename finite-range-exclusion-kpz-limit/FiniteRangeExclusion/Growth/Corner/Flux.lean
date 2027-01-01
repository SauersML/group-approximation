/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Corner.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith

/-!
# Growth from a corner: rises and falls

Inside, maxima and minima alternate, so their numbers differ only through the first and the last step.
The rates at the two ends are chosen such that these two steps cancel, and falls minus rises are the
same number in every height function (`balance`).  A rise and the fall that undoes it are equally
frequent under `ν` (`flow`).
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Corner

variable {n : ℕ} {p : ℤ}

theorem stepProb_nonneg (a : ℝ) (s : ℤ) : 0 ≤ stepProb a s :=
  div_nonneg (Real.exp_pos _).le (mul_pos two_pos (Real.cosh_pos a)).le

theorem rate_nonneg (a b : ℝ) (d : ℤ) (i : Fin (n + 2)) : 0 ≤ rate a b d i := by
  rw [rate]
  split_ifs
  · exact stepProb_nonneg _ _
  · exact stepProb_nonneg _ _
  · exact zero_le_one

theorem stepProb_add (a : ℝ) : stepProb a 1 + stepProb a (-1) = 1 := by
  have h : Real.cosh a ≠ 0 := (Real.cosh_pos a).ne'
  rw [stepProb, stepProb, ← add_div, div_eq_one_iff_eq (mul_ne_zero two_ne_zero h), Real.cosh_eq]
  push_cast
  ring_nf

theorem stepProb_sub (a : ℝ) : stepProb a 1 - stepProb a (-1) = Real.tanh a := by
  have h : Real.cosh a ≠ 0 := (Real.cosh_pos a).ne'
  rw [stepProb, stepProb, ← sub_div, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq,
    div_eq_div_iff (mul_ne_zero two_ne_zero h) h]
  push_cast
  ring_nf

theorem rate_zero (a b : ℝ) (d : ℤ) : rate a b d (0 : Fin (n + 2)) = stepProb a (-d) := by
  rw [rate, if_pos rfl]

theorem last_ne_zero : (Fin.last (n + 1) : Fin (n + 2)) ≠ 0 := by
  intro e
  have e' : n + 1 = 0 := congrArg Fin.val e
  omega

theorem rate_last (a b : ℝ) (d : ℤ) :
    rate a b d (Fin.last (n + 1) : Fin (n + 2)) = stepProb b d := by
  rw [rate, if_neg last_ne_zero, if_pos rfl]

theorem inner_ne_zero (k : Fin n) : (Fin.castSucc (Fin.succ k) : Fin (n + 2)) ≠ 0 := by
  intro e
  have e' : (k : ℕ) + 1 = 0 := congrArg Fin.val e
  omega

theorem inner_ne_last (k : Fin n) :
    (Fin.castSucc (Fin.succ k) : Fin (n + 2)) ≠ Fin.last (n + 1) := by
  intro e
  have e' : (k : ℕ) + 1 = n + 1 := congrArg Fin.val e
  have := k.isLt
  omega

theorem rate_inner (a b : ℝ) (d : ℤ) (k : Fin n) :
    rate a b d (Fin.castSucc (Fin.succ k) : Fin (n + 2)) = 1 := by
  rw [rate, if_neg (inner_ne_zero k), if_neg (inner_ne_last k)]

/-- A sum over all sites: the first one, the inner ones, the last one. -/
theorem sum_sites {M : Type*} [AddCommMonoid M] (f : Fin (n + 2) → M) :
    ∑ i, f i = f 0 + ∑ k : Fin n, f (Fin.castSucc (Fin.succ k)) + f (Fin.last (n + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  rfl

theorem balance : BalanceStatement := by
  classical
  intro n p a b h
  have h1 : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have h2 : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1 := Or.inr rfl
  rw [sum_sites, sum_sites]
  simp only [h.fits_zero h1, h.fits_zero h2, h.fits_last h1, h.fits_last h2, h.fits_inner _ h1,
    h.fits_inner _ h2, rate_zero, rate_last, rate_inner, neg_neg]
  have inner : ∀ k : Fin n,
      (if h.inc (Fin.castSucc k) = 1 ∧ h.inc (Fin.succ k) = -1 then (1 : ℝ) else 0) -
        (if h.inc (Fin.castSucc k) = -1 ∧ h.inc (Fin.succ k) = 1 then (1 : ℝ) else 0) =
      ((h.inc (Fin.castSucc k) : ℝ) - (h.inc (Fin.succ k) : ℝ)) / 2 := by
    intro k
    rcases h.inc_eq (Fin.castSucc k) with e | e <;> rcases h.inc_eq (Fin.succ k) with e' | e' <;>
      rw [e, e'] <;> norm_num
  have tele : ∑ k : Fin n, ((h.inc (Fin.castSucc k) : ℝ) - (h.inc (Fin.succ k) : ℝ)) =
      h.inc 0 - h.inc (Fin.last n) := by
    have e1 : ∑ k : Fin (n + 1), (h.inc k : ℝ) =
        ∑ k : Fin n, (h.inc (Fin.castSucc k) : ℝ) + h.inc (Fin.last n) := Fin.sum_univ_castSucc _
    have e2 : ∑ k : Fin (n + 1), (h.inc k : ℝ) =
        h.inc 0 + ∑ k : Fin n, (h.inc (Fin.succ k) : ℝ) := Fin.sum_univ_succ _
    rw [Finset.sum_sub_distrib]
    linarith
  have first : (if h.inc 0 = -1 then stepProb a 1 else 0) -
      (if h.inc 0 = 1 then stepProb a (-1) else 0) = (Real.tanh a - h.inc 0) / 2 := by
    have s1 := stepProb_add a
    have s2 := stepProb_sub a
    rcases h.inc_eq 0 with e | e <;> rw [e]
    · rw [if_neg (by decide), if_pos rfl]
      push_cast
      linarith
    · rw [if_pos rfl, if_neg (by decide)]
      push_cast
      linarith
  have last : (if h.inc (Fin.last n) = 1 then stepProb b (-1) else 0) -
      (if h.inc (Fin.last n) = -1 then stepProb b 1 else 0) =
        (h.inc (Fin.last n) - Real.tanh b) / 2 := by
    have s1 := stepProb_add b
    have s2 := stepProb_sub b
    rcases h.inc_eq (Fin.last n) with e | e <;> rw [e]
    · rw [if_pos rfl, if_neg (by decide)]
      push_cast
      linarith
    · rw [if_neg (by decide), if_pos rfl]
      push_cast
      linarith
  have middle : ∑ k : Fin n,
        (if h.inc (Fin.castSucc k) = 1 ∧ h.inc (Fin.succ k) = -1 then (1 : ℝ) else 0) -
      ∑ k : Fin n, (if h.inc (Fin.castSucc k) = -1 ∧ h.inc (Fin.succ k) = 1 then (1 : ℝ) else 0) =
      (h.inc 0 - h.inc (Fin.last n)) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ ↦ inner k, ← Finset.sum_div, tele]
  linarith

theorem flow : FlowStatement := by
  intro n p a b h g i d hg
  have hg' : g.val = Function.update h.val i (h.val i + 2 * d) := hg
  by_cases h0 : i = 0
  · subst h0
    have e1 : g.val 0 = h.val 0 + 2 * d := by rw [hg', Function.update_self]
    have e2 : g.val (Fin.last (n + 1)) = h.val (Fin.last (n + 1)) := by
      rw [hg', Function.update_of_ne last_ne_zero]
    rw [rate_zero, rate_zero, weight, weight, e1, e2, stepProb, stepProb, mul_div_assoc',
      mul_div_assoc', ← Real.exp_add, ← Real.exp_add]
    push_cast
    ring_nf
  · by_cases h1 : i = Fin.last (n + 1)
    · subst h1
      have e1 : g.val 0 = h.val 0 := by
        rw [hg', Function.update_of_ne last_ne_zero.symm]
      have e2 : g.val (Fin.last (n + 1)) = h.val (Fin.last (n + 1)) + 2 * d := by
        rw [hg', Function.update_self]
      rw [rate_last, rate_last, weight, weight, e1, e2, stepProb, stepProb, mul_div_assoc',
        mul_div_assoc', ← Real.exp_add, ← Real.exp_add]
      push_cast
      ring_nf
    · have e1 : g.val 0 = h.val 0 := by rw [hg', Function.update_of_ne (Ne.symm h0)]
      have e2 : g.val (Fin.last (n + 1)) = h.val (Fin.last (n + 1)) := by
        rw [hg', Function.update_of_ne (Ne.symm h1)]
      rw [weight, weight, e1, e2, rate, rate, if_neg h0, if_neg h1, if_neg h0, if_neg h1]

end FiniteRangeExclusion.Growth.Corner
