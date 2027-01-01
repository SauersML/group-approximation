/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Loops.Put
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-!
# An exchange of two places is a chain of exchanges along a path

Let `y 0, y 1, ..., y l` be places.  The exchange of `y 0` and `y l` is a product of at most `2 l`
exchanges of neighbours `y j`, `y (j + 1)` (`exists_swaps`): go along the path and back.  The path may
visit places several times.

If two different steps `a`, `b` in a window of a height function are exchanged, then the exclusion
process with law `q` makes this move and its reverse with rates that add up to at least
`q (b - a) + q (a - b)` (`chain_step`).
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Loops

/-! ### Paths, products and lower bounds -/

theorem exists_path {α : Type*} {r : α → α → Prop} {a b : α} (h : Relation.ReflTransGen r a b) :
    ∃ (l : ℕ) (y : ℕ → α), y 0 = a ∧ y l = b ∧ ∀ j < l, r (y j) (y (j + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ ↦ a, rfl, rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  | @tail b c _hab hbc ih =>
    obtain ⟨l, y, h0, hl, hy⟩ := ih
    refine ⟨l + 1, fun j ↦ if j ≤ l then y j else c, ?_, ?_, fun j hj ↦ ?_⟩
    · exact (if_pos (Nat.zero_le l)).trans h0
    · exact if_neg (Nat.not_succ_le_self l)
    · change r (if j ≤ l then y j else c) (if j + 1 ≤ l then y (j + 1) else c)
      rcases Nat.lt_or_ge j l with h1 | h1
      · rw [if_pos h1.le, if_pos (show j + 1 ≤ l from h1)]
        exact hy j h1
      · have e : j = l := by omega
        rw [e, if_pos (Nat.le_refl l), if_neg (Nat.not_succ_le_self l), hl]
        exact hbc

theorem exists_lower_bound (f : ℕ → ℝ) (l : ℕ) (hf : ∀ j < l, 0 < f j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j < l, ε ≤ f j := by
  induction l with
  | zero => exact ⟨1, one_pos, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  | succ l ih =>
    obtain ⟨ε, h1, h2⟩ := ih fun j hj ↦ hf j (by omega)
    refine ⟨min ε (f l), lt_min h1 (hf l (by omega)), fun j hj ↦ ?_⟩
    rcases Nat.lt_or_ge j l with h | h
    · exact (min_le_left _ _).trans (h2 j h)
    · have e : j = l := by omega
      rw [e]
      exact min_le_right _ _

/-- The partial products of a list. -/
theorem exists_prefixes {G : Type*} [Monoid G] (L : List G) :
    ∃ τ : ℕ → G, τ 0 = 1 ∧ (∀ k, L.length ≤ k → τ k = L.prod) ∧
      ∀ k, τ (k + 1) = τ k ∨ ∃ s ∈ L, τ (k + 1) = τ k * s := by
  refine ⟨fun k ↦ (L.take k).prod, by simp, fun k hk ↦ ?_, fun k ↦ ?_⟩
  · exact congrArg List.prod (List.take_of_length_le hk)
  · rcases Nat.lt_or_ge k L.length with h | h
    · exact Or.inr ⟨L[k], List.getElem_mem h, List.prod_take_succ L k h⟩
    · refine Or.inl ?_
      change (L.take (k + 1)).prod = (L.take k).prod
      rw [List.take_of_length_le h, List.take_of_length_le (h.trans (Nat.le_succ k))]

/-- **The exchange of the ends of a path is a product of exchanges of neighbours.** -/
theorem exists_swaps {σ : Type*} [DecidableEq σ] (y : ℕ → σ) (l : ℕ) :
    ∃ L : List (Equiv.Perm σ), L.length ≤ 2 * l ∧
      (∀ s ∈ L, ∃ j < l, s = Equiv.swap (y j) (y (j + 1))) ∧ L.prod = Equiv.swap (y 0) (y l) := by
  induction l with
  | zero =>
    exact ⟨[], Nat.zero_le _, fun s hs ↦ absurd hs List.not_mem_nil, (Equiv.swap_self (y 0)).symm⟩
  | succ l ih =>
    obtain ⟨L, h1, h2, h3⟩ := ih
    have h2' : ∀ s ∈ L, ∃ j < l + 1, s = Equiv.swap (y j) (y (j + 1)) := by
      intro s hs
      obtain ⟨j, hj, e⟩ := h2 s hs
      exact ⟨j, by omega, e⟩
    by_cases e1 : y (l + 1) = y l
    · exact ⟨L, by omega, h2', by rw [h3, e1]⟩
    by_cases e2 : y (l + 1) = y 0
    · refine ⟨[], Nat.zero_le _, fun s hs ↦ absurd hs List.not_mem_nil, ?_⟩
      rw [e2]
      exact (Equiv.swap_self (y 0)).symm
    by_cases e3 : y l = y 0
    · refine ⟨[Equiv.swap (y l) (y (l + 1))], ?_, fun s hs ↦ ?_, ?_⟩
      · rw [List.length_singleton]
        omega
      · exact ⟨l, Nat.lt_succ_self l, List.mem_singleton.1 hs⟩
      · rw [List.prod_singleton, e3]
    · refine ⟨Equiv.swap (y l) (y (l + 1)) :: (L ++ [Equiv.swap (y l) (y (l + 1))]), ?_,
        fun s hs ↦ ?_, ?_⟩
      · rw [List.length_cons, List.length_append, List.length_singleton]
        omega
      · rcases List.mem_cons.1 hs with e | hs
        · exact ⟨l, Nat.lt_succ_self l, e⟩
        · rcases List.mem_append.1 hs with hs | hs
          · exact h2' s hs
          · exact ⟨l, Nat.lt_succ_self l, List.mem_singleton.1 hs⟩
      · rw [List.prod_cons, List.prod_append, List.prod_singleton, h3]
        ext z
        simp only [Equiv.Perm.mul_apply]
        have a1 : y 0 ≠ y l := fun e ↦ e3 e.symm
        have a2 : y 0 ≠ y (l + 1) := fun e ↦ e2 e.symm
        have a3 : y l ≠ y (l + 1) := fun e ↦ e1 e.symm
        by_cases z1 : z = y 0
        · rw [z1, Equiv.swap_apply_of_ne_of_ne a1 a2, Equiv.swap_apply_left, Equiv.swap_apply_left,
            Equiv.swap_apply_left]
        by_cases z2 : z = y (l + 1)
        · rw [z2, Equiv.swap_apply_right, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne a1 a2, Equiv.swap_apply_right]
        by_cases z3 : z = y l
        · rw [z3, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne a2.symm a3.symm,
            Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne a1.symm a3]
        · rw [Equiv.swap_apply_of_ne_of_ne z3 z2, Equiv.swap_apply_of_ne_of_ne z1 z3,
            Equiv.swap_apply_of_ne_of_ne z3 z2, Equiv.swap_apply_of_ne_of_ne z1 z2]

/-! ### Rates of exchanges -/

variable {N : ℕ} [NeZero N]

/-- The rate of the move `h → hop i v h` is at least `q v`, if this jump is possible. -/
theorem le_rate {q : ℤ →₀ ℝ} (hq : ∀ v, 0 ≤ q v) {h : ZMod N → ℤ} {i : ZMod N} {v : ℤ}
    (hD : Down h i) (hU : Up h (i + (v : ZMod N))) : q v ≤ rate q h (hop i v h) := by
  have h0 : ∀ (i' : ZMod N) (v' : ℤ), 0 ≤ (if Down h i' ∧ Up h (i' + (v' : ZMod N)) ∧
      hop i' v' h = hop i v h then q v' else 0) := by
    intro i' v'
    split_ifs
    · exact hq v'
    · exact le_rfl
  have h1 : ∀ i' : ZMod N, 0 ≤ ∑ v' ∈ q.support, (if Down h i' ∧ Up h (i' + (v' : ZMod N)) ∧
      hop i' v' h = hop i v h then q v' else 0) :=
    fun i' ↦ sum_nonneg fun v' _ ↦ h0 i' v'
  have h2 : q v ≤ ∑ v' ∈ q.support, (if Down h i ∧ Up h (i + (v' : ZMod N)) ∧
      hop i v' h = hop i v h then q v' else 0) := by
    by_cases hv : v ∈ q.support
    · have hc : Down h i ∧ Up h (i + (v : ZMod N)) ∧ hop i v h = hop i v h := ⟨hD, hU, rfl⟩
      calc q v = (if Down h i ∧ Up h (i + (v : ZMod N)) ∧ hop i v h = hop i v h then q v else 0) :=
            (if_pos hc).symm
        _ ≤ _ := single_le_sum (f := fun v' : ℤ ↦ if Down h i ∧ Up h (i + (v' : ZMod N)) ∧
            hop i v' h = hop i v h then q v' else 0) (fun v' _ ↦ h0 i v') hv
    · rw [Finsupp.notMem_support_iff.1 hv]
      exact h1 i
  exact h2.trans (single_le_sum (f := fun i' : ZMod N ↦ ∑ v' ∈ q.support,
    if Down h i' ∧ Up h (i' + (v' : ZMod N)) ∧ hop i' v' h = hop i v h then q v' else 0)
    (fun i' _ ↦ h1 i') (mem_univ i))

variable {n : ℕ}

omit [NeZero N] in
theorem add_sub_window (x : ZMod N) (a b : Fin n) :
    x + ((a : ℕ) : ZMod N) + ((((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) : ℤ) : ZMod N) =
      x + ((b : ℕ) : ZMod N) := by
  push_cast
  ring

/-- The exchange of a particle on step `a` with an empty step `b`, and back. -/
theorem rate_swap (hn : n < N) {q : ℤ →₀ ℝ} (hq : ∀ v, 0 ≤ q v) {h : ZMod N → ℤ}
    (hh : IsHeight h) (x : ZMod N) (a b : Fin n) (ha : steps n x h a = false)
    (hb : steps n x h b = true) :
    q (((b : ℕ) : ℤ) - ((a : ℕ) : ℤ)) + q (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) ≤
      rate q h (put x (steps n x h ∘ Equiv.swap a b) h) +
        rate q (put x (steps n x h ∘ Equiv.swap a b) h) h := by
  have hr := rise_comp (steps n x h) (Equiv.swap a b)
  obtain ⟨h', hh'⟩ : ∃ h', h' = put x (steps n x h ∘ Equiv.swap a b) h := ⟨_, rfl⟩
  rw [← hh']
  have s' : steps n x h' = steps n x h ∘ Equiv.swap a b := by
    rw [hh', steps_put hh hn hr]
  have i' : IsHeight h' := by
    rw [hh']
    exact isHeight_put hh hn hr
  have ha' : steps n x h' a = true := by
    rw [s', Function.comp_apply, Equiv.swap_apply_left, hb]
  have hb' : steps n x h' b = false := by
    rw [s', Function.comp_apply, Equiv.swap_apply_right, ha]
  have e1 : h' = hop (x + ((a : ℕ) : ZMod N)) (((b : ℕ) : ℤ) - ((a : ℕ) : ℤ)) h :=
    hh'.trans (put_swap hh hn x a b ha hb)
  have e2 : h = hop (x + ((b : ℕ) : ZMod N)) (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) h' := by
    rw [← put_swap i' hn x b a hb' ha', s', Equiv.swap_comm b a, comp_swap_comp_swap, hh', put_put,
      put_steps hh]
  have r1 : q (((b : ℕ) : ℤ) - ((a : ℕ) : ℤ)) ≤ rate q h h' := by
    have hU : Up h (x + ((a : ℕ) : ZMod N) + ((((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) : ℤ) : ZMod N)) := by
      rw [add_sub_window]
      exact (steps_eq_true x b).1 hb
    have r := le_rate hq ((steps_eq_false hh x a).1 ha) hU
    rwa [← e1] at r
  have r2 : q (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) ≤ rate q h' h := by
    have hU : Up h' (x + ((b : ℕ) : ZMod N) + ((((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) : ℤ) : ZMod N)) := by
      rw [add_sub_window]
      exact (steps_eq_true x a).1 ha'
    have r := le_rate hq ((steps_eq_false i' x b).1 hb') hU
    rwa [← e2] at r
  exact add_le_add r1 r2

omit [NeZero N] in
theorem comp_swap_of_eq (s : Fin n → Bool) {a b : Fin n} (h : s a = s b) :
    s ∘ Equiv.swap a b = s := by
  funext k
  rw [Function.comp_apply]
  by_cases h1 : k = a
  · rw [h1, Equiv.swap_apply_left, h]
  · by_cases h2 : k = b
    · rw [h2, Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- **An exchange of two steps in a window** changes nothing, or it is a move of the process whose
rates forth and back add up to at least `q (b - a) + q (a - b)`. -/
theorem chain_step (hn : n < N) {q : ℤ →₀ ℝ} (hq : ∀ v, 0 ≤ q v) {h : ZMod N → ℤ}
    (hh : IsHeight h) (x : ZMod N) (a b : Fin n) :
    put x (steps n x h ∘ Equiv.swap a b) h = h ∨
      q (((b : ℕ) : ℤ) - ((a : ℕ) : ℤ)) + q (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) ≤
        rate q h (put x (steps n x h ∘ Equiv.swap a b) h) +
          rate q (put x (steps n x h ∘ Equiv.swap a b) h) h := by
  cases ha : steps n x h a <;> cases hb : steps n x h b
  · refine Or.inl ?_
    rw [comp_swap_of_eq _ (ha.trans hb.symm), put_steps hh]
  · exact Or.inr (rate_swap hn hq hh x a b ha hb)
  · refine Or.inr ?_
    have r := rate_swap hn hq hh x b a hb ha
    rw [Equiv.swap_comm b a] at r
    linarith
  · refine Or.inl ?_
    rw [comp_swap_of_eq _ (ha.trans hb.symm), put_steps hh]

end FiniteRangeExclusion.Growth.Loops
