/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.Statement
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Tactic.Ring

/-!
# Heights of paths in a window, and single rings

`rise j` lets the inner site `j` rise if it is a local minimum, `fall j` lets it fall if it is a local
maximum.  After such a ring the height of the site is one more than the lower of its neighbours, or
one less than the higher of its neighbours (`height_rise_self`, `height_fall_self`).  So rings keep
the order of two paths, whatever their starts are (`below_hit`).
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Window

variable {m : ℕ}

/-- The change of the height by one step. -/
def inc (b : Bool) : ℤ := if b then 1 else -1

theorem inc_cases (b : Bool) : (b = true ∧ inc b = 1) ∨ (b = false ∧ inc b = -1) := by
  cases b
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

theorem height_eq (s : Steps m) (k : ℕ) :
    height s k = ∑ i : Fin (m + 1), if (i : ℕ) < k then inc (s i) else 0 :=
  rfl

theorem height_zero (s : Steps m) : height s 0 = 0 := by
  rw [height_eq]
  exact Finset.sum_eq_zero fun i _ ↦ if_neg (Nat.not_lt_zero _)

/-- One step of a path. -/
theorem height_succ (s : Steps m) (i : Fin (m + 1)) :
    height s ((i : ℕ) + 1) = height s (i : ℕ) + inc (s i) := by
  have h : ∀ x : Fin (m + 1), (if (x : ℕ) < (i : ℕ) + 1 then inc (s x) else 0) =
      (if (x : ℕ) < (i : ℕ) then inc (s x) else 0) + if x = i then inc (s x) else 0 := by
    intro x
    by_cases h1 : (x : ℕ) < (i : ℕ)
    · have h2 : (x : ℕ) < (i : ℕ) + 1 := by omega
      have h3 : ¬ x = i := fun e ↦ by
        rw [e] at h1
        exact lt_irrefl _ h1
      rw [if_pos h2, if_pos h1, if_neg h3, add_zero]
    · by_cases h3 : x = i
      · have h2 : (x : ℕ) < (i : ℕ) + 1 := by
          rw [h3]
          exact Nat.lt_add_one _
        rw [if_pos h2, if_neg h1, if_pos h3, zero_add]
      · have h4 : (x : ℕ) ≠ (i : ℕ) := fun e ↦ h3 (Fin.ext e)
        have h2 : ¬ (x : ℕ) < (i : ℕ) + 1 := by omega
        rw [if_neg h2, if_neg h1, if_neg h3, add_zero]
  rw [height_eq, height_eq, Finset.sum_congr rfl fun x _ ↦ h x, Finset.sum_add_distrib,
    Finset.sum_ite_eq' univ i fun x ↦ inc (s x), if_pos (mem_univ i)]

/-- The step below an inner site. -/
theorem height_left (s : Steps m) (j : Fin m) :
    height s ((j : ℕ) + 1) = height s (j : ℕ) + inc (s j.castSucc) :=
  height_succ s j.castSucc

/-- The step above an inner site. -/
theorem height_right (s : Steps m) (j : Fin m) :
    height s ((j : ℕ) + 1 + 1) = height s ((j : ℕ) + 1) + inc (s j.succ) :=
  height_succ s j.succ

/-- After its last step a path stays where it is. -/
theorem height_of_ge (s : Steps m) {k : ℕ} (hk : m + 1 ≤ k) : height s k = height s (m + 1) := by
  rw [height_eq, height_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [if_pos (lt_of_lt_of_le i.isLt hk), if_pos i.isLt]

/-- What happens to the heights if one step is changed. -/
theorem height_update (s : Steps m) (p : Fin (m + 1)) (v : Bool) (k : ℕ) :
    height (Function.update s p v) k =
      height s k + if (p : ℕ) < k then inc v - inc (s p) else 0 := by
  have h : ∀ x : Fin (m + 1), (if (x : ℕ) < k then inc (Function.update s p v x) else 0) =
      (if (x : ℕ) < k then inc (s x) else 0) +
        if x = p then (if (p : ℕ) < k then inc v - inc (s p) else 0) else 0 := by
    intro x
    by_cases h1 : x = p
    · subst h1
      rw [Function.update_self, if_pos (rfl : x = x)]
      by_cases h2 : (x : ℕ) < k
      · rw [if_pos h2, if_pos h2, if_pos h2]
        ring
      · rw [if_neg h2, if_neg h2, if_neg h2, add_zero]
    · rw [Function.update_of_ne h1, if_neg h1, add_zero]
  rw [height_eq, height_eq, Finset.sum_congr rfl fun x _ ↦ h x, Finset.sum_add_distrib,
    Finset.sum_ite_eq' univ p fun _ ↦ if (p : ℕ) < k then inc v - inc (s p) else 0,
    if_pos (mem_univ p)]

/-- Two paths differ by an even number at every place, if they start at the same height. -/
theorem even_height_sub (s t : Steps m) (k : ℕ) : Even (height t k - height s k) := by
  rw [height_eq, height_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_induction _ Even (fun _ _ h h' ↦ h.add h') ⟨0, rfl⟩ fun i _ ↦ ?_
  by_cases h : (i : ℕ) < k
  · rw [if_pos h, if_pos h]
    rcases inc_cases (s i) with ⟨_, a⟩ | ⟨_, a⟩ <;> rcases inc_cases (t i) with ⟨_, b⟩ | ⟨_, b⟩ <;>
      rw [a, b] <;> decide
  · rw [if_neg h, if_neg h]
    decide

/-- Two paths with the same heights have the same steps. -/
theorem eq_of_height {s t : Steps m} (h : ∀ k, k ≤ m + 1 → height s k = height t k) : s = t := by
  funext i
  have h1 := height_succ s i
  have h2 := height_succ t i
  have h3 := h (i : ℕ) (by omega)
  have h4 := h ((i : ℕ) + 1) (by omega)
  rcases inc_cases (s i) with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases inc_cases (t i) with ⟨b, b'⟩ | ⟨b, b'⟩
  · rw [a, b]
  · omega
  · omega
  · rw [a, b]

/-! ### Classes and order -/

theorem SameEnds.refl (s : Steps m) : SameEnds s s :=
  rfl

theorem SameEnds.symm {s t : Steps m} (h : SameEnds s t) : SameEnds t s :=
  Eq.symm h

theorem SameEnds.trans {s t u : Steps m} (h : SameEnds s t) (h' : SameEnds t u) : SameEnds s u :=
  Eq.trans h h'

theorem Below.refl (a : ℤ) (s : Steps m) : Below a s a s :=
  fun _ ↦ le_rfl

theorem Below.trans {a b c : ℤ} {s t u : Steps m} (h : Below a s b t) (h' : Below b t c u) :
    Below a s c u :=
  fun k ↦ (h k).trans (h' k)

/-- More steps up make a higher path. -/
theorem below_of_le (a : ℤ) {s t : Steps m} (h : ∀ i, s i = true → t i = true) :
    Below a s a t := by
  intro k
  have h1 : height s k ≤ height t k := by
    rw [height_eq, height_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hk : (i : ℕ) < k
    · rw [if_pos hk, if_pos hk]
      rcases inc_cases (s i) with ⟨x, x'⟩ | ⟨x, x'⟩ <;> rcases inc_cases (t i) with ⟨y, y'⟩ | ⟨y, y'⟩
      · omega
      · rw [h i x] at y
        exact absurd y (by decide)
      · omega
      · omega
    · rw [if_neg hk, if_neg hk]
  omega

/-! ### Flips -/

theorem flip_left (j : Fin m) (s : Steps m) : flip j s j.castSucc = s j.succ := by
  rw [flip, Function.comp_apply, Equiv.swap_apply_left]

theorem flip_right (j : Fin m) (s : Steps m) : flip j s j.succ = s j.castSucc := by
  rw [flip, Function.comp_apply, Equiv.swap_apply_right]

theorem flip_of_ne (j : Fin m) (s : Steps m) {i : Fin (m + 1)} (h : i ≠ j.castSucc)
    (h' : i ≠ j.succ) : flip j s i = s i := by
  rw [flip, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h h']

theorem flip_flip (j : Fin m) (s : Steps m) : flip j (flip j s) = s := by
  funext i
  change s (Equiv.swap j.castSucc j.succ (Equiv.swap j.castSucc j.succ i)) = s i
  rw [Equiv.swap_apply_self]

/-- A flip changes only the height of its own site. -/
theorem height_flip_of_ne (j : Fin m) (s : Steps m) {k : ℕ} (hk : k ≠ (j : ℕ) + 1) :
    height (flip j s) k = height s k := by
  rw [height_eq, height_eq]
  refine Fintype.sum_equiv (Equiv.swap j.castSucc j.succ) _ _ fun i ↦ ?_
  have h : (i : ℕ) < k ↔ ((Equiv.swap j.castSucc j.succ i : Fin (m + 1)) : ℕ) < k := by
    rcases eq_or_ne i j.castSucc with h1 | h1
    · rw [h1, Equiv.swap_apply_left]
      change (j : ℕ) < k ↔ (j : ℕ) + 1 < k
      omega
    · rcases eq_or_ne i j.succ with h2 | h2
      · rw [h2, Equiv.swap_apply_right]
        change (j : ℕ) + 1 < k ↔ (j : ℕ) < k
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  change (if (i : ℕ) < k then inc (s (Equiv.swap j.castSucc j.succ i)) else 0) =
    if ((Equiv.swap j.castSucc j.succ i : Fin (m + 1)) : ℕ) < k then
      inc (s (Equiv.swap j.castSucc j.succ i)) else 0
  exact if_congr h rfl rfl

theorem height_flip_self (j : Fin m) (s : Steps m) :
    height (flip j s) ((j : ℕ) + 1) = height s (j : ℕ) + inc (s j.succ) := by
  have h : (j : ℕ) ≠ (j : ℕ) + 1 := by omega
  rw [height_left, flip_left, height_flip_of_ne j s h]

theorem sameEnds_flip (j : Fin m) (s : Steps m) : SameEnds s (flip j s) := by
  have h : m + 1 ≠ (j : ℕ) + 1 := by
    have := j.isLt
    omega
  exact (height_flip_of_ne j s h).symm

/-! ### Rings -/

/-- An up-ring: the site `j` rises if it is a local minimum. -/
def rise (j : Fin m) (s : Steps m) : Steps m :=
  if s j.castSucc = false ∧ s j.succ = true then flip j s else s

/-- A down-ring: the site `j` falls if it is a local maximum. -/
def fall (j : Fin m) (s : Steps m) : Steps m :=
  if s j.castSucc = true ∧ s j.succ = false then flip j s else s

/-- A single ring: `(j, true)` is an up-ring at `j`, `(j, false)` is a down-ring at `j`. -/
def hit (r : Fin m × Bool) (s : Steps m) : Steps m :=
  if r.2 = true then rise r.1 s else fall r.1 s

/-- The path after a word of rings; the first letter rings first. -/
def run (w : List (Fin m × Bool)) (s : Steps m) : Steps m :=
  w.foldl (fun t r ↦ hit r t) s

theorem hit_true (j : Fin m) (s : Steps m) : hit (j, true) s = rise j s :=
  if_pos rfl

theorem not_false_eq_true : ¬ false = true := by
  decide

theorem hit_false (j : Fin m) (s : Steps m) : hit (j, false) s = fall j s :=
  if_neg fun h ↦ not_false_eq_true h

theorem run_nil (s : Steps m) : run [] s = s :=
  rfl

theorem run_cons (r : Fin m × Bool) (w : List (Fin m × Bool)) (s : Steps m) :
    run (r :: w) s = run w (hit r s) :=
  rfl

theorem run_append (w w' : List (Fin m × Bool)) (s : Steps m) :
    run (w ++ w') s = run w' (run w s) := by
  rw [run, List.foldl_append]
  rfl

theorem rise_eq_or (j : Fin m) (s : Steps m) : rise j s = s ∨ rise j s = flip j s := by
  by_cases h : s j.castSucc = false ∧ s j.succ = true
  · exact Or.inr (if_pos h)
  · exact Or.inl (if_neg h)

theorem fall_eq_or (j : Fin m) (s : Steps m) : fall j s = s ∨ fall j s = flip j s := by
  by_cases h : s j.castSucc = true ∧ s j.succ = false
  · exact Or.inr (if_pos h)
  · exact Or.inl (if_neg h)

theorem hit_eq_or (r : Fin m × Bool) (s : Steps m) : hit r s = s ∨ hit r s = flip r.1 s := by
  obtain ⟨j, b⟩ := r
  cases b
  · rw [hit_false]
    exact fall_eq_or j s
  · rw [hit_true]
    exact rise_eq_or j s

theorem sameEnds_hit (r : Fin m × Bool) (s : Steps m) : SameEnds s (hit r s) := by
  rcases hit_eq_or r s with h | h
  · rw [h]
    exact SameEnds.refl s
  · rw [h]
    exact sameEnds_flip r.1 s

theorem sameEnds_run (w : List (Fin m × Bool)) (s : Steps m) : SameEnds s (run w s) := by
  induction w generalizing s with
  | nil => exact SameEnds.refl s
  | cons r w ih => exact (sameEnds_hit r s).trans (ih (hit r s))

theorem height_hit_of_ne (r : Fin m × Bool) (s : Steps m) {k : ℕ} (hk : k ≠ (r.1 : ℕ) + 1) :
    height (hit r s) k = height s k := by
  rcases hit_eq_or r s with h | h
  · rw [h]
  · rw [h, height_flip_of_ne r.1 s hk]

/-- After an up-ring the site is one higher than the lower one of its neighbours. -/
theorem height_rise_self (j : Fin m) (s : Steps m) : height (rise j s) ((j : ℕ) + 1) =
    min (height s (j : ℕ)) (height s ((j : ℕ) + 1 + 1)) + 1 := by
  have h1 := height_left s j
  have h2 := height_right s j
  have h3 := height_flip_self j s
  by_cases h : s j.castSucc = false ∧ s j.succ = true
  · have e : rise j s = flip j s := if_pos h
    have i1 : inc (s j.castSucc) = -1 := congrArg inc h.1
    have i2 : inc (s j.succ) = 1 := congrArg inc h.2
    rw [e]
    omega
  · have e : rise j s = s := if_neg h
    rw [e]
    rcases inc_cases (s j.castSucc) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
      rcases inc_cases (s j.succ) with ⟨b, b'⟩ | ⟨b, b'⟩
    · omega
    · omega
    · exact absurd ⟨a, b⟩ h
    · omega

/-- After a down-ring the site is one lower than the higher one of its neighbours. -/
theorem height_fall_self (j : Fin m) (s : Steps m) : height (fall j s) ((j : ℕ) + 1) =
    max (height s (j : ℕ)) (height s ((j : ℕ) + 1 + 1)) - 1 := by
  have h1 := height_left s j
  have h2 := height_right s j
  have h3 := height_flip_self j s
  by_cases h : s j.castSucc = true ∧ s j.succ = false
  · have e : fall j s = flip j s := if_pos h
    have i1 : inc (s j.castSucc) = 1 := congrArg inc h.1
    have i2 : inc (s j.succ) = -1 := congrArg inc h.2
    rw [e]
    omega
  · have e : fall j s = s := if_neg h
    rw [e]
    rcases inc_cases (s j.castSucc) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
      rcases inc_cases (s j.succ) with ⟨b, b'⟩ | ⟨b, b'⟩
    · omega
    · exact absurd ⟨a, b⟩ h
    · omega
    · omega

/-- **Rings keep order**, also for paths with different starts. -/
theorem below_hit {a b : ℤ} {s t : Steps m} (h : Below a s b t) (r : Fin m × Bool) :
    Below a (hit r s) b (hit r t) := by
  intro k
  by_cases hk : k = (r.1 : ℕ) + 1
  · obtain ⟨j, v⟩ := r
    have h1 := h (j : ℕ)
    have h2 := h ((j : ℕ) + 1 + 1)
    have hk' : k = (j : ℕ) + 1 := hk
    rw [hk']
    cases v
    · rw [hit_false, hit_false, height_fall_self, height_fall_self]
      omega
    · rw [hit_true, hit_true, height_rise_self, height_rise_self]
      omega
  · rw [height_hit_of_ne r s hk, height_hit_of_ne r t hk]
    exact h k

theorem below_run {a b : ℤ} {s t : Steps m} (h : Below a s b t) (w : List (Fin m × Bool)) :
    Below a (run w s) b (run w t) := by
  induction w generalizing s t with
  | nil => exact h
  | cons r w ih => exact ih (below_hit h r)

/-- A local minimum that rises: the new path is higher. -/
theorem below_flip (a : ℤ) {j : Fin m} {s : Steps m} (h1 : s j.castSucc = false) :
    Below a s a (flip j s) := by
  intro k
  by_cases hk : k = (j : ℕ) + 1
  · have h2 := height_left s j
    have h3 := height_flip_self j s
    have i1 : inc (s j.castSucc) = -1 := congrArg inc h1
    rw [hk]
    rcases inc_cases (s j.succ) with ⟨_, b'⟩ | ⟨_, b'⟩ <;> omega
  · rw [height_flip_of_ne j s hk]

/-! ### Reflection -/

/-- The path turned upside down. -/
def turn (s : Steps m) : Steps m := fun i ↦ !(s i)

theorem of_not_eq_true : ∀ b : Bool, (!b) = true → b = false := by
  decide

theorem of_not_eq_false : ∀ b : Bool, (!b) = false → b = true := by
  decide

theorem turn_turn (s : Steps m) : turn (turn s) = s := by
  funext i
  exact Bool.not_not (s i)

theorem inc_not (b : Bool) : inc (!b) = -inc b := by
  cases b <;> rfl

theorem height_turn (s : Steps m) (k : ℕ) : height (turn s) k = -height s k := by
  rw [height_eq, height_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : (i : ℕ) < k
  · rw [if_pos h, if_pos h]
    exact inc_not (s i)
  · rw [if_neg h, if_neg h, neg_zero]

theorem below_turn {a b : ℤ} {s t : Steps m} (h : Below a s b t) :
    Below (-b) (turn t) (-a) (turn s) := by
  intro k
  have := h k
  rw [height_turn, height_turn]
  omega

theorem sameEnds_turn {s t : Steps m} (h : SameEnds s t) : SameEnds (turn s) (turn t) := by
  have h' : height s (m + 1) = height t (m + 1) := h
  change height (turn s) (m + 1) = height (turn t) (m + 1)
  rw [height_turn, height_turn, h']

theorem flip_turn (j : Fin m) (s : Steps m) : flip j (turn s) = turn (flip j s) :=
  rfl

theorem fall_turn (j : Fin m) (s : Steps m) : fall j (turn s) = turn (rise j s) := by
  have e1 : turn s j.castSucc = !(s j.castSucc) := rfl
  have e2 : turn s j.succ = !(s j.succ) := rfl
  by_cases h : s j.castSucc = false ∧ s j.succ = true
  · have h' : turn s j.castSucc = true ∧ turn s j.succ = false := by
      rw [e1, e2, h.1, h.2]
      exact ⟨rfl, rfl⟩
    have a1 : fall j (turn s) = flip j (turn s) := if_pos h'
    have a2 : rise j s = flip j s := if_pos h
    rw [a1, a2, flip_turn]
  · have h' : ¬ (turn s j.castSucc = true ∧ turn s j.succ = false) := by
      rw [e1, e2]
      intro h1
      exact h ⟨of_not_eq_true _ h1.1, of_not_eq_false _ h1.2⟩
    have a1 : fall j (turn s) = turn s := if_neg h'
    have a2 : rise j s = s := if_neg h
    rw [a1, a2]

theorem rise_turn (j : Fin m) (s : Steps m) : rise j (turn s) = turn (fall j s) := by
  have h := fall_turn j (turn s)
  rw [turn_turn] at h
  rw [h, turn_turn]

/-- The word with up and down exchanged. -/
def turnWord (w : List (Fin m × Bool)) : List (Fin m × Bool) :=
  w.map fun r ↦ (r.1, !r.2)

theorem length_turnWord (w : List (Fin m × Bool)) : (turnWord w).length = w.length :=
  List.length_map _

theorem run_turnWord (w : List (Fin m × Bool)) (s : Steps m) :
    run (turnWord w) (turn s) = turn (run w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons r w ih =>
    obtain ⟨j, b⟩ := r
    have e : turnWord ((j, b) :: w) = (j, !b) :: turnWord w := rfl
    rw [e, run_cons, run_cons]
    have e2 : hit (j, !b) (turn s) = turn (hit (j, b) s) := by
      cases b
      · exact (hit_true j (turn s)).trans ((rise_turn j s).trans (congrArg turn (hit_false j s).symm))
      · exact (hit_false j (turn s)).trans ((fall_turn j s).trans (congrArg turn (hit_true j s).symm))
    rw [e2, ih]

end FiniteRangeExclusion.Growth.Window
