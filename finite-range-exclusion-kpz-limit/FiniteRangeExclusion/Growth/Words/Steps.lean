/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Bool.Count
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Step lists and single rings on sequences

Inside a window a path is a sequence `s : ℕ → ℤ` of heights, and its steps are a list of truth values,
`true` for `+1` and `false` for `-1`. The ring `(k, true)` acts at the place `k + 1`, between the steps
number `k` and `k + 1`: it exchanges `-1, +1` to `+1, -1` and does nothing otherwise. The ring
`(k, false)` does the opposite.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Words

/-- The step that belongs to a truth value. -/
def step : Bool → ℤ
  | true => 1
  | false => -1

/-- `(k, true)`: if the place `k + 1` is a minimum it rises by two. `(k, false)`: if it is a maximum it
falls by two. -/
def act : ℕ × Bool → (ℕ → ℤ) → ℕ → ℤ
  | (k, true), s => fun i =>
    if i = k + 1 ∧ s k = s (k + 1) + 1 ∧ s (k + 1 + 1) = s (k + 1) + 1 then s i + 2 else s i
  | (k, false), s => fun i =>
    if i = k + 1 ∧ s k = s (k + 1) - 1 ∧ s (k + 1 + 1) = s (k + 1) - 1 then s i - 2 else s i

theorem act_true (k : ℕ) (s : ℕ → ℤ) (i : ℕ) : act (k, true) s i =
    if i = k + 1 ∧ s k = s (k + 1) + 1 ∧ s (k + 1 + 1) = s (k + 1) + 1 then s i + 2 else s i :=
  rfl

theorem act_false (k : ℕ) (s : ℕ → ℤ) (i : ℕ) : act (k, false) s i =
    if i = k + 1 ∧ s k = s (k + 1) - 1 ∧ s (k + 1 + 1) = s (k + 1) - 1 then s i - 2 else s i :=
  rfl

/-- A ring at the place `k + 1` changes nothing elsewhere. -/
theorem act_of_ne (r : ℕ × Bool) (s : ℕ → ℤ) {i : ℕ} (hi : i ≠ r.1 + 1) : act r s i = s i := by
  obtain ⟨k, b⟩ := r
  cases b
  · rw [act_false]
    exact if_neg fun h => hi h.1
  · rw [act_true]
    exact if_neg fun h => hi h.1

/-- Run a word; the first letter rings first. -/
def runSeq (w : List (ℕ × Bool)) (s : ℕ → ℤ) : ℕ → ℤ :=
  w.foldl (fun t r => act r t) s

theorem runSeq_nil (s : ℕ → ℤ) : runSeq [] s = s :=
  rfl

theorem runSeq_cons (r : ℕ × Bool) (w : List (ℕ × Bool)) (s : ℕ → ℤ) :
    runSeq (r :: w) s = runSeq w (act r s) :=
  rfl

theorem runSeq_append (w w' : List (ℕ × Bool)) (s : ℕ → ℤ) :
    runSeq (w ++ w') s = runSeq w' (runSeq w s) := by
  simp only [runSeq, List.foldl_append]

/-- The left end never changes. -/
theorem runSeq_zero (w : List (ℕ × Bool)) : ∀ s : ℕ → ℤ, runSeq w s 0 = s 0 := by
  induction w with
  | nil => exact fun s => rfl
  | cons r w ih =>
    intro s
    rw [runSeq_cons, ih]
    exact act_of_ne r s (Nat.succ_ne_zero r.1).symm

/-- From the place `k` on, the sequence `s` has the steps `l`. -/
def HasSteps (s : ℕ → ℤ) : ℕ → List Bool → Prop
  | _, [] => True
  | k, b :: l => s (k + 1) = s k + step b ∧ HasSteps s (k + 1) l

theorem hasSteps_nil (s : ℕ → ℤ) (k : ℕ) : HasSteps s k [] :=
  trivial

theorem hasSteps_cons (s : ℕ → ℤ) (k : ℕ) (b : Bool) (l : List Bool) :
    HasSteps s k (b :: l) ↔ s (k + 1) = s k + step b ∧ HasSteps s (k + 1) l :=
  Iff.rfl

theorem hasSteps_append (s : ℕ → ℤ) (l l' : List Bool) : ∀ k : ℕ,
    HasSteps s k (l ++ l') ↔ HasSteps s k l ∧ HasSteps s (k + l.length) l' := by
  induction l with
  | nil =>
    intro k
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons b l ih =>
    intro k
    have e : k + (b :: l).length = k + 1 + l.length := by
      rw [List.length_cons]
      omega
    rw [e, List.cons_append, hasSteps_cons, hasSteps_cons, ih (k + 1), and_assoc]

theorem hasSteps_congr {s t : ℕ → ℤ} {l : List Bool} : ∀ {k : ℕ}, HasSteps s k l →
    (∀ i, k ≤ i → i ≤ k + l.length → t i = s i) → HasSteps t k l := by
  induction l with
  | nil => exact fun _ _ => trivial
  | cons b l ih =>
    intro k h e
    rw [List.length_cons] at e
    refine ⟨?_, ih h.2 fun i h1 h2 => e i (by omega) (by omega)⟩
    rw [e k (by omega) (by omega), e (k + 1) (by omega) (by omega)]
    exact h.1

/-- Two sequences with the same steps differ by a constant. -/
theorem hasSteps_sub {s t : ℕ → ℤ} {l : List Bool} : ∀ {k : ℕ}, HasSteps s k l → HasSteps t k l →
    ∀ i, k ≤ i → i ≤ k + l.length → t i - s i = t k - s k := by
  induction l with
  | nil =>
    intro k _ _ i h1 h2
    rw [List.length_nil] at h2
    have e : i = k := by omega
    rw [e]
  | cons b l ih =>
    intro k hs ht i h1 h2
    rw [List.length_cons] at h2
    by_cases e : i = k
    · rw [e]
    · have h3 := ih hs.2 ht.2 i (by omega) (by omega)
      have h4 := hs.1
      have h5 := ht.1
      omega

theorem hasSteps_end {s : ℕ → ℤ} {l : List Bool} : ∀ {k : ℕ}, HasSteps s k l →
    s (k + l.length) = s k + 2 * (l.count true : ℤ) - (l.length : ℤ) := by
  induction l with
  | nil =>
    intro k _
    simp
  | cons b l ih =>
    intro k h
    have h1 := ih h.2
    have h2 := h.1
    have e : k + (b :: l).length = k + 1 + l.length := by
      rw [List.length_cons]
      omega
    rw [e, h1, h2]
    cases b
    · have h3 : (false :: l).count true = l.count true := by simp
      rw [h3, List.length_cons, Nat.cast_add, Nat.cast_one]
      simp only [step]
      ring
    · rw [List.count_cons_self, List.length_cons, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      simp only [step]
      ring

/-- A sequence whose neighbouring values differ by one has a list of steps. -/
theorem exists_hasSteps {s : ℕ → ℤ} (n : ℕ) : ∀ k : ℕ,
    (∀ i, k ≤ i → i < k + n → s (i + 1) = s i + 1 ∨ s (i + 1) = s i - 1) →
    ∃ l : List Bool, l.length = n ∧ HasSteps s k l := by
  induction n with
  | zero => exact fun k _ => ⟨[], rfl, trivial⟩
  | succ n ih =>
    intro k h
    obtain ⟨l, hl, hs⟩ := ih (k + 1) fun i h1 h2 => h i (by omega) (by omega)
    rcases h k le_rfl (by omega) with h1 | h1
    · have e : step true = 1 := rfl
      exact ⟨true :: l, by rw [List.length_cons, hl], by omega, hs⟩
    · have e : step false = -1 := rfl
      exact ⟨false :: l, by rw [List.length_cons, hl], by omega, hs⟩

/-- Two lists of steps of the same length between the same heights are permutations of each other. -/
theorem perm_of_ends {s t : ℕ → ℤ} {l l' : List Bool} {n : ℕ} (hs : HasSteps s 0 l)
    (ht : HasSteps t 0 l') (hl : l.length = n) (hl' : l'.length = n) (h0 : s 0 = t 0)
    (hn : s n = t n) : l.Perm l' := by
  have h1 := hasSteps_end hs
  have h2 := hasSteps_end ht
  rw [Nat.zero_add, hl] at h1
  rw [Nat.zero_add, hl'] at h2
  have h3 : l.count true = l'.count true := by omega
  have h4 := List.count_true_add_count_false l
  have h5 := List.count_true_add_count_false l'
  refine List.perm_iff_count.2 fun b => ?_
  cases b
  · omega
  · exact h3

/-- An up-ring exchanges two neighbouring steps, unless they are `+1, -1`. -/
theorem hasSteps_act_true {s : ℕ → ℤ} {u v : List Bool} {p q : Bool}
    (h : HasSteps s 0 (u ++ p :: q :: v)) (hpq : ¬(p = true ∧ q = false)) :
    HasSteps (act (u.length, true) s) 0 (u ++ q :: p :: v) := by
  rw [hasSteps_append, Nat.zero_add, hasSteps_cons, hasSteps_cons] at h ⊢
  obtain ⟨hu, h1, h2, hv⟩ := h
  have hne : ∀ i, i ≠ u.length + 1 → act (u.length, true) s i = s i := fun i hi =>
    act_of_ne (u.length, true) s hi
  have hval : act (u.length, true) s (u.length + 1) = s u.length + step q := by
    have et : step true = 1 := rfl
    have ef : step false = -1 := rfl
    rw [act_true]
    cases p <;> cases q
    · split_ifs <;> omega
    · split_ifs <;> omega
    · exact absurd ⟨rfl, rfl⟩ hpq
    · split_ifs <;> omega
  refine ⟨hasSteps_congr hu fun i _ hi => hne i (by omega), ?_, ?_,
    hasSteps_congr hv fun i hi _ => hne i (by omega)⟩
  · rw [hval, hne u.length (by omega)]
  · rw [hval, hne (u.length + 1 + 1) (by omega), h2, h1]
    ring

/-- A down-ring exchanges two neighbouring steps, unless they are `-1, +1`. -/
theorem hasSteps_act_false {s : ℕ → ℤ} {u v : List Bool} {p q : Bool}
    (h : HasSteps s 0 (u ++ p :: q :: v)) (hpq : ¬(p = false ∧ q = true)) :
    HasSteps (act (u.length, false) s) 0 (u ++ q :: p :: v) := by
  rw [hasSteps_append, Nat.zero_add, hasSteps_cons, hasSteps_cons] at h ⊢
  obtain ⟨hu, h1, h2, hv⟩ := h
  have hne : ∀ i, i ≠ u.length + 1 → act (u.length, false) s i = s i := fun i hi =>
    act_of_ne (u.length, false) s hi
  have hval : act (u.length, false) s (u.length + 1) = s u.length + step q := by
    have et : step true = 1 := rfl
    have ef : step false = -1 := rfl
    rw [act_false]
    cases p <;> cases q
    · split_ifs <;> omega
    · exact absurd ⟨rfl, rfl⟩ hpq
    · split_ifs <;> omega
    · split_ifs <;> omega
  refine ⟨hasSteps_congr hu fun i _ hi => hne i (by omega), ?_, ?_,
    hasSteps_congr hv fun i hi _ => hne i (by omega)⟩
  · rw [hval, hne u.length (by omega)]
  · rw [hval, hne (u.length + 1 + 1) (by omega), h2, h1]
    ring

end FiniteRangeExclusion.Growth.Words
