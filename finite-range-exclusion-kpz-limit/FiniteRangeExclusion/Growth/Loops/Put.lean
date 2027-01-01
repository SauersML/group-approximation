/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Loops.Balance
public import Mathlib.Tactic.Ring

/-!
# A jump inside a window is an exchange of two steps

Heights on the ring `ZMod N` and their steps in a window that begins at the site `x`.  A path is
determined by its first height and its steps (`height_eq_sum`); replacing the steps in the window by
others with the same sum gives a height function again (`isHeight_put`).  If a particle jumps inside
the window from step `a` to step `b`, then the heights in between change by two and the two steps are
exchanged (`put_swap`).  So `jumpMatrix a b` in the window is this jump (`window_jumpMatrix`).
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Loops

variable {N : ℕ}

/-! ### Places on the ring -/

theorem add_val_sub [NeZero N] (x j : ZMod N) : x + (((j - x).val : ℕ) : ZMod N) = j := by
  rw [ZMod.natCast_zmod_val]
  ring

theorem eq_add_iff [NeZero N] (x j : ZMod N) {m : ℕ} (hm : m < N) :
    j = x + (m : ZMod N) ↔ (j - x).val = m := by
  constructor
  · intro h
    rw [h, add_sub_cancel_left, ZMod.val_cast_of_lt hm]
  · intro h
    rw [← h, add_val_sub]

/-- The sites whose height rises in a jump to the right. -/
theorem exists_up_iff [NeZero N] (x j : ZMod N) {a b : ℕ} (hb : b < N) :
    (∃ k ∈ range ((b : ℤ) - (a : ℤ)).toNat, j = x + (a : ZMod N) + 1 + (k : ZMod N)) ↔
      a < (j - x).val ∧ (j - x).val ≤ b := by
  constructor
  · rintro ⟨k, hk, hj⟩
    have hk' := mem_range.1 hk
    have h1 : (j - x).val = a + 1 + k := by
      refine (eq_add_iff x j (by omega)).1 ?_
      rw [hj]
      push_cast
      ring
    omega
  · rintro ⟨h1, h2⟩
    obtain ⟨k, hk⟩ : ∃ k, (j - x).val = a + 1 + k := ⟨(j - x).val - (a + 1), by omega⟩
    refine ⟨k, mem_range.2 (by omega), ?_⟩
    have h3 := (eq_add_iff x j (m := a + 1 + k) (by omega)).2 hk
    refine h3.trans ?_
    push_cast
    ring

/-- The sites whose height falls in a jump to the left. -/
theorem exists_down_iff [NeZero N] (x j : ZMod N) {a b : ℕ} (ha : a < N) :
    (∃ k ∈ range (-((b : ℤ) - (a : ℤ))).toNat, j = x + (a : ZMod N) - (k : ZMod N)) ↔
      b < (j - x).val ∧ (j - x).val ≤ a := by
  constructor
  · rintro ⟨k, hk, hj⟩
    have hk' := mem_range.1 hk
    obtain ⟨m, hm⟩ : ∃ m, a = m + k := ⟨a - k, by omega⟩
    have hc : (a : ZMod N) = (m : ZMod N) + (k : ZMod N) := by
      rw [hm, Nat.cast_add]
    have h1 : (j - x).val = m := by
      refine (eq_add_iff x j (by omega)).1 ?_
      rw [hj, hc]
      ring
    omega
  · rintro ⟨h1, h2⟩
    obtain ⟨k, hk⟩ : ∃ k, a = (j - x).val + k := ⟨a - (j - x).val, by omega⟩
    have hc : (a : ZMod N) = (((j - x).val : ℕ) : ZMod N) + (k : ZMod N) := by
      rw [← Nat.cast_add, ← hk]
    refine ⟨k, mem_range.2 (by omega), ?_⟩
    calc j = x + (((j - x).val : ℕ) : ZMod N) := (add_val_sub x j).symm
      _ = x + (a : ZMod N) - (k : ZMod N) := by
          rw [hc]
          ring

/-! ### Steps and heights -/

section Steps

variable {h : ZMod N → ℤ} {n : ℕ}

theorem IsHeight.not_up (hh : IsHeight h) (i : ZMod N) : ¬ Up h i ↔ Down h i := by
  have e := hh.2 i
  constructor
  · intro a
    exact e.resolve_left a
  · intro a b
    have a' : h (i + 1) = h i - 1 := a
    have b' : h (i + 1) = h i + 1 := b
    omega

theorem steps_eq_true (x : ZMod N) (k : Fin n) :
    steps n x h k = true ↔ Up h (x + ((k : ℕ) : ZMod N)) :=
  decide_eq_true_iff

theorem steps_eq_false (hh : IsHeight h) (x : ZMod N) (k : Fin n) :
    steps n x h k = false ↔ Down h (x + ((k : ℕ) : ZMod N)) :=
  decide_eq_false_iff_not.trans (hh.not_up _)

theorem IsHeight.step_eq (hh : IsHeight h) (i : ZMod N) :
    h (i + 1) = h i + (if decide (Up h i) = true then 1 else -1) := by
  by_cases hu : Up h i
  · rw [if_pos (decide_eq_true hu)]
    exact hu
  · rw [if_neg fun e ↦ hu (of_decide_eq_true e)]
    have hd : h (i + 1) = h i - 1 := (hh.not_up i).1 hu
    omega

/-- The sum of the first `t + 1` terms. -/
theorem sum_lt_succ (f : Fin n → ℤ) (t : Fin n) :
    (∑ l : Fin n, if (l : ℕ) < (t : ℕ) + 1 then f l else 0) =
      (∑ l : Fin n, if (l : ℕ) < (t : ℕ) then f l else 0) + f t := by
  have key : ∀ l : Fin n, (if (l : ℕ) < (t : ℕ) + 1 then f l else 0) =
      (if (l : ℕ) < (t : ℕ) then f l else 0) + (if l = t then f l else 0) := by
    intro l
    by_cases h1 : l = t
    · rw [h1, if_pos (Nat.lt_add_one _), if_neg (Nat.lt_irrefl _), if_pos rfl, zero_add]
    · have h2 : (l : ℕ) ≠ (t : ℕ) := fun e ↦ h1 (Fin.ext e)
      rw [if_neg h1, add_zero]
      exact if_congr (by omega) rfl rfl
  rw [sum_congr rfl fun l _ ↦ key l, sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)]

/-- All `n` steps together. -/
theorem sum_lt_all (s : Fin n → Bool) :
    (∑ l : Fin n, if (l : ℕ) < n then (if s l then (1 : ℤ) else -1) else 0) = rise s :=
  sum_congr rfl fun l _ ↦ if_pos l.isLt

/-- A height is the first height of the window plus the steps in between. -/
theorem height_eq_sum (hh : IsHeight h) (x : ZMod N) (t : ℕ) (ht : t ≤ n) :
    h (x + (t : ZMod N)) =
      h x + ∑ l : Fin n, if (l : ℕ) < t then (if steps n x h l then 1 else -1) else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : t < n := ht
    calc h (x + ((t + 1 : ℕ) : ZMod N))
        = h (x + (t : ZMod N)) + (if steps n x h ⟨t, ht'⟩ then 1 else -1) := by
          rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
          exact hh.step_eq _
      _ = h x + ((∑ l : Fin n, if (l : ℕ) < t then (if steps n x h l then 1 else -1) else 0) +
            (if steps n x h ⟨t, ht'⟩ then 1 else -1)) := by
          rw [ih ht'.le, add_assoc]
      _ = _ := congrArg (fun z ↦ h x + z)
          (sum_lt_succ (fun l ↦ if steps n x h l then (1 : ℤ) else -1) ⟨t, ht'⟩).symm

/-! ### New steps in a window -/

theorem put_of_lt {x j : ZMod N} (s : Fin n → Bool) (h : ZMod N → ℤ) (hj : (j - x).val < n) :
    put x s h j =
      h x + ∑ l : Fin n, if (l : ℕ) < (j - x).val then (if s l then 1 else -1) else 0 :=
  if_pos hj

theorem put_of_ge {x j : ZMod N} (s : Fin n → Bool) (h : ZMod N → ℤ) (hj : n ≤ (j - x).val) :
    put x s h j = h j :=
  if_neg (not_lt.2 hj)

theorem put_base (x : ZMod N) (s : Fin n → Bool) (h : ZMod N → ℤ) : put x s h x = h x := by
  by_cases h0 : (x - x).val < n
  · rw [put_of_lt s h h0, sub_self, ZMod.val_zero]
    simp
  · exact put_of_ge s h (not_lt.1 h0)

theorem put_put (x : ZMod N) (s s' : Fin n → Bool) (h : ZMod N → ℤ) :
    put x s' (put x s h) = put x s' h := by
  funext j
  by_cases hj : (j - x).val < n
  · rw [put_of_lt s' (put x s h) hj, put_of_lt s' h hj, put_base]
  · have hj' := not_lt.1 hj
    rw [put_of_ge s' (put x s h) hj', put_of_ge s h hj', put_of_ge s' h hj']

theorem put_steps [NeZero N] (hh : IsHeight h) (x : ZMod N) : put x (steps n x h) h = h := by
  funext j
  by_cases hj : (j - x).val < n
  · rw [put_of_lt _ h hj, ← height_eq_sum hh x _ hj.le, add_val_sub]
  · exact put_of_ge _ h (not_lt.1 hj)

/-- The new heights in the window, its last site included. -/
theorem put_add (hh : IsHeight h) (hn : n < N) {x : ZMod N} {s : Fin n → Bool}
    (hs : rise s = rise (steps n x h)) {t : ℕ} (ht : t ≤ n) :
    put x s h (x + (t : ZMod N)) =
      h x + ∑ l : Fin n, if (l : ℕ) < t then (if s l then 1 else -1) else 0 := by
  have hv : (x + (t : ZMod N) - x).val = t := by
    rw [add_sub_cancel_left, ZMod.val_cast_of_lt (by omega)]
  rcases ht.lt_or_eq with h1 | h1
  · rw [put_of_lt s h (hv.trans_lt h1), hv]
  · rw [put_of_ge s h (h1.symm.trans hv.symm).le, h1, height_eq_sum hh x n le_rfl, sum_lt_all,
      sum_lt_all, hs]

/-- One step in the window. -/
theorem put_step (hh : IsHeight h) (hn : n < N) {x : ZMod N} {s : Fin n → Bool}
    (hs : rise s = rise (steps n x h)) (k : Fin n) :
    put x s h (x + ((k : ℕ) : ZMod N) + 1) =
      put x s h (x + ((k : ℕ) : ZMod N)) + (if s k then 1 else -1) := by
  have h1 := put_add hh hn hs (t := (k : ℕ)) k.isLt.le
  have h2 := put_add hh hn hs (t := (k : ℕ) + 1) k.isLt
  have e : x + ((k : ℕ) : ZMod N) + 1 = x + (((k : ℕ) + 1 : ℕ) : ZMod N) := by
    push_cast
    ring
  rw [e, h2, h1, sum_lt_succ (fun l ↦ if s l then (1 : ℤ) else -1) k, add_assoc]

/-- Outside the window nothing changes. -/
theorem put_outside [NeZero N] {x i : ZMod N} (s : Fin n → Bool) (h : ZMod N → ℤ)
    (hi : n ≤ (i - x).val) : put x s h (i + 1) = h (i + 1) := by
  have ht : (i - x).val < N := ZMod.val_lt _
  have e : i + 1 = x + (((i - x).val + 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_val_sub]
  rcases Nat.lt_or_ge ((i - x).val + 1) N with h1 | h1
  · have h2 : (i + 1 - x).val = (i - x).val + 1 := (eq_add_iff x (i + 1) h1).1 e
    exact put_of_ge s h (by omega)
  · have h2 : (i - x).val + 1 = N := by omega
    have h3 : i + 1 = x := by
      rw [e, h2, ZMod.natCast_self, add_zero]
    rw [h3, put_base]

/-- The new steps of the window are the given ones. -/
theorem steps_put (hh : IsHeight h) (hn : n < N) {x : ZMod N} {s : Fin n → Bool}
    (hs : rise s = rise (steps n x h)) : steps n x (put x s h) = s := by
  funext k
  have h3 := put_step hh hn hs k
  cases hk : s k
  · rw [hk, if_neg Bool.false_ne_true] at h3
    refine decide_eq_false fun hu ↦ ?_
    have hu' : put x s h (x + ((k : ℕ) : ZMod N) + 1) =
      put x s h (x + ((k : ℕ) : ZMod N)) + 1 := hu
    omega
  · rw [hk, if_pos rfl] at h3
    exact decide_eq_true h3

theorem two_dvd_sum_sub (s s' : Fin n → Bool) (t : ℕ) :
    (2 : ℤ) ∣ (∑ l : Fin n, if (l : ℕ) < t then (if s l then (1 : ℤ) else -1) else 0) -
      ∑ l : Fin n, if (l : ℕ) < t then (if s' l then (1 : ℤ) else -1) else 0 := by
  rw [← sum_sub_distrib]
  refine dvd_sum fun l _ ↦ ?_
  by_cases h1 : (l : ℕ) < t
  · rw [if_pos h1, if_pos h1]
    cases s l <;> cases s' l <;> decide
  · rw [if_neg h1, if_neg h1, sub_self]
    exact dvd_zero 2

/-- New steps with the same sum give a height function. -/
theorem isHeight_put [NeZero N] (hh : IsHeight h) (hn : n < N) {x : ZMod N} {s : Fin n → Bool}
    (hs : rise s = rise (steps n x h)) : IsHeight (put x s h) := by
  constructor
  · have h0 := Int.even_iff.1 hh.1
    refine Int.even_iff.2 ?_
    by_cases hj : (0 - x).val < n
    · have h1 := two_dvd_sum_sub s (steps n x h) (0 - x).val
      have h2 := height_eq_sum hh x (0 - x).val hj.le
      rw [add_val_sub] at h2
      rw [put_of_lt s h hj]
      omega
    · rw [put_of_ge s h (not_lt.1 hj)]
      exact h0
  · intro i
    by_cases hi : (i - x).val < n
    · have h1 := put_step hh hn hs ⟨(i - x).val, hi⟩
      have h2 : x + (((⟨(i - x).val, hi⟩ : Fin n) : ℕ) : ZMod N) = i := add_val_sub x i
      rw [h2] at h1
      cases hk : s ⟨(i - x).val, hi⟩
      · rw [hk, if_neg Bool.false_ne_true] at h1
        exact Or.inr (by omega)
      · rw [hk, if_pos rfl] at h1
        exact Or.inl h1
    · have hi' := not_lt.1 hi
      rw [put_outside s h hi', put_of_ge s h hi']
      exact hh.2 i

/-! ### An exchange of two steps is a jump -/

theorem sum_swap (s : Fin n → Bool) (a b : Fin n) (ha : s a = false) (hb : s b = true) (t : ℕ) :
    (∑ l : Fin n, if (l : ℕ) < t then (if (s ∘ Equiv.swap a b) l then (1 : ℤ) else -1) else 0) =
      (∑ l : Fin n, if (l : ℕ) < t then (if s l then (1 : ℤ) else -1) else 0) +
        (if (a : ℕ) < t then 2 else 0) - (if (b : ℕ) < t then 2 else 0) := by
  have hab : a ≠ b := by
    intro e
    rw [e, hb] at ha
    exact Bool.noConfusion ha
  have key : ∀ l : Fin n,
      (if (l : ℕ) < t then (if (s ∘ Equiv.swap a b) l then (1 : ℤ) else -1) else 0) =
      (if (l : ℕ) < t then (if s l then (1 : ℤ) else -1) else 0) +
        (if l = a then (if (a : ℕ) < t then 2 else 0) else 0) -
        (if l = b then (if (b : ℕ) < t then 2 else 0) else 0) := by
    intro l
    rw [Function.comp_apply]
    by_cases h1 : l = a
    · rw [h1, Equiv.swap_apply_left, ha, hb, if_neg hab]
      by_cases h3 : (a : ℕ) < t <;> simp [h3]
    · by_cases h2 : l = b
      · rw [h2, Equiv.swap_apply_right, ha, hb, if_neg hab.symm]
        by_cases h3 : (b : ℕ) < t <;> simp [h3]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, if_neg h1, if_neg h2, add_zero, sub_zero]
  rw [sum_congr rfl fun l _ ↦ key l, sum_sub_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    if_pos (mem_univ _), if_pos (mem_univ _)]

theorem hop_apply (i : ZMod N) (v : ℤ) (h : ZMod N → ℤ) (j : ZMod N) :
    hop i v h j = h j + (if ∃ k ∈ range v.toNat, j = i + 1 + (k : ZMod N) then 2 else 0)
      - (if ∃ k ∈ range (-v).toNat, j = i - (k : ZMod N) then 2 else 0) :=
  rfl

/-- **A jump from step `a` to step `b` of the window exchanges these two steps.** -/
theorem put_swap [NeZero N] (hh : IsHeight h) (hn : n < N) (x : ZMod N) (a b : Fin n)
    (ha : steps n x h a = false) (hb : steps n x h b = true) :
    put x (steps n x h ∘ Equiv.swap a b) h =
      hop (x + ((a : ℕ) : ZMod N)) (((b : ℕ) : ℤ) - ((a : ℕ) : ℤ)) h := by
  funext j
  have ha' := a.isLt
  have hb' := b.isLt
  rw [hop_apply, if_congr (exists_up_iff x j (a := (a : ℕ)) (hb'.trans hn)) rfl rfl,
    if_congr (exists_down_iff x j (b := (b : ℕ)) (ha'.trans hn)) rfl rfl]
  by_cases hj : (j - x).val < n
  · have e := height_eq_sum hh x (j - x).val hj.le
    rw [add_val_sub] at e
    rw [put_of_lt _ h hj, sum_swap _ a b ha hb, e]
    split_ifs <;> omega
  · rw [put_of_ge _ h (not_lt.1 hj),
      if_neg (show ¬ ((a : ℕ) < (j - x).val ∧ (j - x).val ≤ (b : ℕ)) by omega),
      if_neg (show ¬ ((b : ℕ) < (j - x).val ∧ (j - x).val ≤ (a : ℕ)) by omega), add_zero, sub_zero]

/-- **The matrix of a jump, in a window, is this jump.** -/
theorem window_jumpMatrix [NeZero N] {E : Type*} [AddCommGroup E] [Module ℝ E] (hh : IsHeight h) (hn : n < N)
    (x : ZMod N) (a b : Fin n) (F : (ZMod N → ℤ) → E) :
    window (jumpMatrix a b) x F h =
      jump (x + ((a : ℕ) : ZMod N)) (((b : ℕ) : ℤ) - ((a : ℕ) : ℤ)) F h := by
  have hc : x + ((a : ℕ) : ZMod N) + ((((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) : ℤ) : ZMod N) =
      x + ((b : ℕ) : ZMod N) := by
    push_cast
    ring
  unfold window jump
  rw [hc]
  by_cases hP : steps n x h a = false ∧ steps n x h b = true
  · have e : ∀ s, jumpMatrix a b (steps n x h) s • F (put x s h) =
        (if s = steps n x h ∘ Equiv.swap a b then F (put x s h) else 0) -
          (if s = steps n x h then F (put x s h) else 0) := by
      intro s
      rw [jumpMatrix_apply, if_pos hP, sub_smul, ite_smul, ite_smul, one_smul, zero_smul]
    have hQ : Down h (x + ((a : ℕ) : ZMod N)) ∧ Up h (x + ((b : ℕ) : ZMod N)) :=
      ⟨(steps_eq_false hh x a).1 hP.1, (steps_eq_true x b).1 hP.2⟩
    rw [if_pos hQ, sum_congr rfl fun s _ ↦ e s, sum_sub_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ _),
      if_pos (mem_univ _), put_swap hh hn x a b hP.1 hP.2, put_steps hh]
  · have hQ : ¬ (Down h (x + ((a : ℕ) : ZMod N)) ∧ Up h (x + ((b : ℕ) : ZMod N))) :=
      fun hQ ↦ hP ⟨(steps_eq_false hh x a).2 hQ.1, (steps_eq_true x b).2 hQ.2⟩
    rw [if_neg hQ]
    refine sum_eq_zero fun s _ ↦ ?_
    rw [jumpMatrix_apply, if_neg hP, zero_smul]

end Steps

end FiniteRangeExclusion.Growth.Loops
