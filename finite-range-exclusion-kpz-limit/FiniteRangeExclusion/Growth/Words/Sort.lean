/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Words.Steps
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Sorting a pair of paths by single rings

A pair of paths, a lower and an upper one, is a list of pairs of steps. One ring exchanges two
neighbouring pairs of steps in both paths at once, if in one of the two places the paths have the same
step (`go_swap`).

Now write such a pair of paths as a word in letters, where each letter stands for a short list of pairs
of steps. If any two neighbouring letters can be exchanged by at most `c` rings, then a word of `n`
letters can be brought into any other order by at most `c * (n choose 2)` rings (`go_perm`). This is
sorting by exchanges of neighbours. It is used with three letters: the common step `+1`, the common
step `-1`, and one special letter, which is either the two steps at a flip (`decFlip`) or a single step
in which the paths differ (`decShift`).
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Words

/-- The lower sequence `s` and the upper sequence `t` have the steps `P`. -/
def HasPairs (P : List (Bool × Bool)) (s t : ℕ → ℤ) : Prop :=
  HasSteps s 0 (P.map Prod.fst) ∧ HasSteps t 0 (P.map Prod.snd)

/-- At most `n` rings at the places `1, ..., m` lead from any two sequences with the steps `P` to
sequences with the steps `P'`. The rings are the same for both, and depend on both only through their
steps. -/
def Go (m : ℕ) (P : List (Bool × Bool)) (n : ℕ) (P' : List (Bool × Bool)) : Prop :=
  ∀ s t : ℕ → ℤ, HasPairs P s t → ∃ w : List (ℕ × Bool), w.length ≤ n ∧ (∀ r ∈ w, r.1 < m) ∧
    HasPairs P' (runSeq w s) (runSeq w t)

theorem Go.refl (m : ℕ) (P : List (Bool × Bool)) (n : ℕ) : Go m P n P :=
  fun _ _ h => ⟨[], Nat.zero_le n, fun _ hr => absurd hr List.not_mem_nil, h⟩

theorem Go.trans {m n n' : ℕ} {P P' P'' : List (Bool × Bool)} (h : Go m P n P')
    (h' : Go m P' n' P'') : Go m P (n + n') P'' := by
  intro s t hst
  obtain ⟨w, hw, hwm, hP⟩ := h s t hst
  obtain ⟨w', hw', hwm', hP'⟩ := h' _ _ hP
  refine ⟨w ++ w', ?_, fun r hr => ?_, ?_⟩
  · rw [List.length_append]
    omega
  · rcases List.mem_append.1 hr with h1 | h1
    · exact hwm r h1
    · exact hwm' r h1
  · rw [runSeq_append, runSeq_append]
    exact hP'

theorem Go.mono {m n n' : ℕ} {P P' : List (Bool × Bool)} (h : Go m P n P') (hn : n ≤ n') :
    Go m P n' P' := by
  intro s t hst
  obtain ⟨w, hw, hwm, hP⟩ := h s t hst
  exact ⟨w, hw.trans hn, hwm, hP⟩

theorem up_or_down : ∀ p1 p2 q1 q2 : Bool, (p1 = p2 ∨ q1 = q2) →
    (¬(p1 = true ∧ q1 = false) ∧ ¬(p2 = true ∧ q2 = false)) ∨
      (¬(p1 = false ∧ q1 = true) ∧ ¬(p2 = false ∧ q2 = true)) := by
  decide

/-- One ring exchanges two neighbouring pairs of steps, if one of them is a common step. -/
theorem go_swap {m : ℕ} (u v : List (Bool × Bool)) (p q : Bool × Bool)
    (hpq : p.1 = p.2 ∨ q.1 = q.2) (hu : u.length < m) :
    Go m (u ++ p :: q :: v) 1 (u ++ q :: p :: v) := by
  intro s t hst
  obtain ⟨hs, ht⟩ := hst
  rw [List.map_append, List.map_cons, List.map_cons] at hs ht
  rcases up_or_down p.1 p.2 q.1 q.2 hpq with h | h
  · have h1 := hasSteps_act_true hs h.1
    have h2 := hasSteps_act_true ht h.2
    rw [List.length_map] at h1 h2
    refine ⟨[(u.length, true)], le_rfl, fun r hr => ?_, ?_, ?_⟩
    · rw [List.mem_singleton.1 hr]
      exact hu
    · rw [List.map_append, List.map_cons, List.map_cons]
      exact h1
    · rw [List.map_append, List.map_cons, List.map_cons]
      exact h2
  · have h1 := hasSteps_act_false hs h.1
    have h2 := hasSteps_act_false ht h.2
    rw [List.length_map] at h1 h2
    refine ⟨[(u.length, false)], le_rfl, fun r hr => ?_, ?_, ?_⟩
    · rw [List.mem_singleton.1 hr]
      exact hu
    · rw [List.map_append, List.map_cons, List.map_cons]
      exact h1
    · rw [List.map_append, List.map_cons, List.map_cons]
      exact h2

section Letters

variable {β : Type*} {dec : β → List (Bool × Bool)} {c m : ℕ}

/-- Any two neighbouring letters can be exchanged by at most `c` rings. -/
def Swaps (dec : β → List (Bool × Bool)) (c m : ℕ) : Prop :=
  ∀ (u v : List (Bool × Bool)) (p q : β),
    u.length + (dec p).length + (dec q).length + v.length = m + 1 →
    Go m (u ++ (dec p ++ (dec q ++ v))) c (u ++ (dec q ++ (dec p ++ v)))

theorem go_front (hsw : Swaps dec c m) (p : β) (R : List (Bool × Bool)) (l : List β) :
    ∀ U : List (Bool × Bool),
      U.length + (l.flatMap dec).length + (dec p).length + R.length = m + 1 →
      Go m (U ++ (l.flatMap dec ++ (dec p ++ R))) (c * l.length)
        (U ++ (dec p ++ (l.flatMap dec ++ R))) := by
  induction l with
  | nil => exact fun U _ => Go.refl m _ _
  | cons q l ih =>
    intro U hU
    rw [List.flatMap_cons, List.length_append] at hU
    have h1 := ih (U ++ dec q) (by rw [List.length_append]; omega)
    have h2 := hsw U (l.flatMap dec ++ R) q p (by rw [List.length_append]; omega)
    rw [List.append_assoc, List.append_assoc] at h1
    rw [List.flatMap_cons, List.length_cons, Nat.mul_add, Nat.mul_one, List.append_assoc, List.append_assoc]
    exact h1.trans h2

theorem choose_two_succ (n : ℕ) : (n + 1).choose 2 = n + n.choose 2 :=
  (Nat.choose_succ_succ' n 1).trans (by rw [Nat.choose_one_right])

/-- **Sorting.** If any two neighbouring letters can be exchanged by at most `c` rings, then a word can
be brought into any other order by at most `c * (n choose 2)` rings, where `n` is its length. -/
theorem go_perm (hsw : Swaps dec c m) (L' : List β) : ∀ (L : List β) (U : List (Bool × Bool)),
    L.Perm L' → U.length + (L.flatMap dec).length = m + 1 →
    Go m (U ++ L.flatMap dec) (c * L.length.choose 2) (U ++ L'.flatMap dec) := by
  induction L' with
  | nil =>
    intro L U hL _
    rw [hL.eq_nil]
    exact Go.refl m _ _
  | cons p t ih =>
    intro L U hL hlen
    have hp : p ∈ L := hL.mem_iff.2 (by simp)
    obtain ⟨l, r, rfl⟩ := List.append_of_mem hp
    have hrest : (l ++ r).Perm t := (List.perm_middle.symm.trans hL).cons_inv
    rw [List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append] at hlen
    have h1 := go_front hsw p (r.flatMap dec) l U (by omega)
    have h2 := ih (l ++ r) (U ++ dec p) hrest (by
      rw [List.flatMap_append, List.length_append, List.length_append]
      omega)
    rw [List.flatMap_append, List.append_assoc, List.append_assoc] at h2
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons]
    refine (h1.trans h2).mono ?_
    have e : (l ++ p :: r).length = (l ++ r).length + 1 := by
      rw [List.length_append, List.length_append, List.length_cons]
      omega
    have hl : l.length ≤ (l ++ r).length := by
      rw [List.length_append]
      omega
    rw [e, choose_two_succ, Nat.mul_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left c hl) _

end Letters

/-- The same step in both paths. -/
def dup (b : Bool) : Bool × Bool :=
  (b, b)

/-- Letters for a flip: `some b` is the common step `b`, and `none` stands for the two steps at the
flip, `-1, +1` in the lower path and `+1, -1` in the upper one. -/
def decFlip : Option Bool → List (Bool × Bool)
  | some b => [(b, b)]
  | none => [(false, true), (true, false)]

/-- Letters for a shifted end: `some b` is the common step `b`, and `none` is the one step in which the
paths differ, `c` in the lower path and the opposite in the upper one. -/
def decShift (c : Bool) : Option Bool → List (Bool × Bool)
  | some b => [(b, b)]
  | none => [(c, !c)]

theorem swaps_decFlip (m : ℕ) : Swaps decFlip 2 m := by
  intro u v p q h
  rcases p with _ | c <;> rcases q with _ | d
  · exact Go.refl m _ _
  · have hu : u.length + 2 + 1 + v.length = m + 1 := h
    have h1 := go_swap (m := m) (u ++ [(false, true)]) v (true, false) (d, d) (Or.inr rfl)
      (by rw [List.length_append, List.length_singleton]; omega)
    have h2 := go_swap (m := m) u ((true, false) :: v) (false, true) (d, d) (Or.inr rfl)
      (by omega)
    rw [List.append_assoc, List.append_assoc] at h1
    exact h1.trans h2
  · have hu : u.length + 1 + 2 + v.length = m + 1 := h
    have h1 := go_swap (m := m) u ((true, false) :: v) (c, c) (false, true) (Or.inl rfl)
      (by omega)
    have h2 := go_swap (m := m) (u ++ [(false, true)]) v (c, c) (true, false) (Or.inl rfl)
      (by rw [List.length_append, List.length_singleton]; omega)
    rw [List.append_assoc, List.append_assoc] at h2
    exact h1.trans h2
  · have hu : u.length + 1 + 1 + v.length = m + 1 := h
    exact (go_swap (m := m) u v (c, c) (d, d) (Or.inl rfl) (by omega)).mono one_le_two

theorem swaps_decShift (b : Bool) (m : ℕ) : Swaps (decShift b) 1 m := by
  intro u v p q h
  rcases p with _ | c <;> rcases q with _ | d
  · exact Go.refl m _ _
  · have hu : u.length + 1 + 1 + v.length = m + 1 := h
    exact go_swap (m := m) u v (b, !b) (d, d) (Or.inr rfl) (by omega)
  · have hu : u.length + 1 + 1 + v.length = m + 1 := h
    exact go_swap (m := m) u v (c, c) (b, !b) (Or.inl rfl) (by omega)
  · have hu : u.length + 1 + 1 + v.length = m + 1 := h
    exact go_swap (m := m) u v (c, c) (d, d) (Or.inl rfl) (by omega)

theorem flatMap_decFlip (l : List Bool) : (l.map some).flatMap decFlip = l.map dup := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.flatMap_cons, ih]
    rfl

theorem flatMap_decShift (c : Bool) (l : List Bool) :
    (l.map some).flatMap (decShift c) = l.map dup := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.flatMap_cons, ih]
    rfl

theorem perm_of_perm_middle {α : Type*} {x : α} {l₁ l₂ l₁' l₂' : List α}
    (h : (l₁ ++ x :: l₂).Perm (l₁' ++ x :: l₂')) : (l₁ ++ l₂).Perm (l₁' ++ l₂') :=
  (List.perm_middle.symm.trans (h.trans List.perm_middle)).cons_inv

theorem perm_letters {l₁ l₂ l₁' l₂' : List Bool} (h : (l₁ ++ l₂).Perm (l₁' ++ l₂')) :
    (l₁.map some ++ none :: l₂.map some).Perm (l₁'.map some ++ none :: l₂'.map some) := by
  have h1 := h.map (some : Bool → Option Bool)
  rw [List.map_append, List.map_append] at h1
  exact List.perm_middle.trans ((h1.cons none).trans List.perm_middle.symm)

/-- The word that takes one flip to another one, for sequences. -/
theorem go_flip {m : ℕ} {u v u' v' : List Bool} (hlen : u.length + v.length + 1 = m)
    (h : (u ++ false :: true :: v).Perm (u' ++ false :: true :: v')) :
    Go m (u.map dup ++ (false, true) :: (true, false) :: v.map dup) (2 * m.choose 2)
      (u'.map dup ++ (false, true) :: (true, false) :: v'.map dup) := by
  have h1 := perm_letters (perm_of_perm_middle (perm_of_perm_middle h))
  have e : (u.map some ++ none :: v.map some).length = m := by
    rw [List.length_append, List.length_cons, List.length_map, List.length_map]
    omega
  have h2 := go_perm (swaps_decFlip m) _ _ [] h1 (by
    rw [List.flatMap_append, List.flatMap_cons, flatMap_decFlip, flatMap_decFlip,
      List.length_append, List.length_append, List.length_map, List.length_map]
    simp only [decFlip, List.length_cons, List.length_nil]
    omega)
  rw [e, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_cons,
    flatMap_decFlip, flatMap_decFlip, flatMap_decFlip, flatMap_decFlip] at h2
  exact h2

/-- The word that moves the special step, for sequences. -/
theorem go_shift {m : ℕ} (c : Bool) {u v u' v' : List Bool} (hlen : u.length + v.length = m)
    (h : (u ++ c :: v).Perm (u' ++ c :: v')) :
    Go m (u.map dup ++ (c, !c) :: v.map dup) ((m + 1).choose 2)
      (u'.map dup ++ (c, !c) :: v'.map dup) := by
  have h1 := perm_letters (perm_of_perm_middle h)
  have e : (u.map some ++ none :: v.map some).length = m + 1 := by
    rw [List.length_append, List.length_cons, List.length_map, List.length_map]
    omega
  have h2 := go_perm (swaps_decShift c m) _ _ [] h1 (by
    rw [List.flatMap_append, List.flatMap_cons, flatMap_decShift, flatMap_decShift,
      List.length_append, List.length_append, List.length_map, List.length_map]
    simp only [decShift, List.length_cons, List.length_nil]
    omega)
  rw [e, Nat.one_mul, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
    List.flatMap_cons, flatMap_decShift, flatMap_decShift, flatMap_decShift,
    flatMap_decShift] at h2
  exact h2

/-- The word that brings the steps of two parallel paths into another order, for sequences. -/
theorem go_common {m : ℕ} {l l' : List Bool} (hlen : l.length = m + 1) (h : l.Perm l') :
    Go m (l.map dup) ((m + 1).choose 2) (l'.map dup) := by
  have h2 := go_perm (swaps_decShift true m) _ _ [] (h.map (some : Bool → Option Bool)) (by
    rw [flatMap_decShift, List.length_map, List.length_nil]
    omega)
  rw [List.length_map, hlen, Nat.one_mul, flatMap_decShift, flatMap_decShift] at h2
  exact h2

end FiniteRangeExclusion.Growth.Words
