/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Renewals: a strip sequence is a word

The special group is read strip by strip.  A strip is **simple** if it is one unit square, and a
time `j` is a **renewal** if the strips within distance `r` of `j` are simple (times outside the
sequence count as simple: outside the box the step is straight).  A sequence with renewals at both
ends is, in exactly one way, a concatenation of **irreducible** blocks, and any concatenation of
irreducible blocks is such a sequence (`exists_parse`, `flatten_inj`, `renewal_flatten`).  So the
irreducible blocks are the letters of a word.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Words

variable {σ : Type*} {simple : σ → Prop} {r : ℕ}

/-- The strips of `x` within distance `r` of the time `j` are simple. -/
def Renewal (simple : σ → Prop) (r : ℕ) (x : List σ) (j : ℕ) : Prop :=
  ∀ i y, x[i]? = some y → j ≤ i + r → i < j + r → simple y

/-- A block with renewals at its ends and nowhere inside. -/
structure Irreducible (simple : σ → Prop) (r : ℕ) (b : List σ) : Prop where
  ne : b ≠ []
  left : Renewal simple r b 0
  right : Renewal simple r b b.length
  inside : ∀ j, 0 < j → j < b.length → ¬ Renewal simple r b j

theorem renewal_append_left {a b : List σ} (hb : Renewal simple r b 0) {j : ℕ}
    (hj : j ≤ a.length) : Renewal simple r (a ++ b) j ↔ Renewal simple r a j := by
  constructor
  · intro h i y hi h₁ h₂
    have hl : i < a.length := (List.getElem?_eq_some_iff.1 hi).1
    exact h i y (by rw [List.getElem?_append_left hl]; exact hi) h₁ h₂
  · intro h i y hi h₁ h₂
    by_cases hl : i < a.length
    · rw [List.getElem?_append_left hl] at hi
      exact h i y hi h₁ h₂
    · rw [List.getElem?_append_right (by omega)] at hi
      exact hb (i - a.length) y hi (by omega) (by omega)

theorem renewal_append_right {a b : List σ} (ha : Renewal simple r a a.length) (j : ℕ) :
    Renewal simple r (a ++ b) (a.length + j) ↔ Renewal simple r b j := by
  constructor
  · intro h i y hi h₁ h₂
    refine h (a.length + i) y ?_ (by omega) (by omega)
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact hi
  · intro h i y hi h₁ h₂
    by_cases hl : i < a.length
    · rw [List.getElem?_append_left hl] at hi
      exact ha i y hi (by omega) (by omega)
    · rw [List.getElem?_append_right (by omega)] at hi
      exact h (i - a.length) y hi (by omega) (by omega)

/-- **Concatenations of irreducible blocks** have renewals at both ends. -/
theorem renewal_flatten {w : List (List σ)} (hw : ∀ b ∈ w, Irreducible simple r b) :
    Renewal simple r w.flatten 0 ∧ Renewal simple r w.flatten w.flatten.length := by
  induction w with
  | nil => constructor <;> intro i y hi <;> simp at hi
  | cons b w ih =>
    have hb := hw b List.mem_cons_self
    obtain ⟨h₀, h₁⟩ := ih fun c hc ↦ hw c (List.mem_cons_of_mem _ hc)
    rw [List.flatten_cons]
    constructor
    · exact (renewal_append_left h₀ (Nat.zero_le _)).2 hb.left
    · rw [List.length_append]
      exact (renewal_append_right hb.right _).2 h₁

/-- **Every sequence with renewals at its ends is a concatenation of irreducible blocks.** -/
theorem exists_parse (x : List σ) (h₀ : Renewal simple r x 0)
    (h₁ : Renewal simple r x x.length) :
    ∃ w : List (List σ), (∀ b ∈ w, Irreducible simple r b) ∧ w.flatten = x := by
  classical
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rcases eq_or_ne x [] with e | e
    · exact ⟨[], by simp, by simp [e]⟩
    have pos : 0 < x.length := List.length_pos_of_ne_nil e
    have ex : ∃ j, 0 < j ∧ Renewal simple r x j := ⟨x.length, pos, h₁⟩
    obtain ⟨j, hj⟩ : ∃ j, j = Nat.find ex := ⟨_, rfl⟩
    have j0 : 0 < j := hj ▸ (Nat.find_spec ex).1
    have jR : Renewal simple r x j := hj ▸ (Nat.find_spec ex).2
    have jle : j ≤ x.length := hj ▸ Nat.find_min' ex ⟨pos, h₁⟩
    have lt : (x.take j).length = j := by rw [List.length_take]; omega
    have split : x.take j ++ x.drop j = x := List.take_append_drop j x
    have right : Renewal simple r (x.take j) (x.take j).length := by
      rw [lt]
      intro i y hi a b
      have hl := (List.getElem?_eq_some_iff.1 hi).1
      rw [lt] at hl
      rw [List.getElem?_take_of_lt hl] at hi
      exact jR i y hi a b
    have rest : Renewal simple r (x.drop j) 0 := by
      intro i y hi a b
      rw [List.getElem?_drop] at hi
      exact jR (j + i) y hi (by omega) (by omega)
    have rest' : Renewal simple r (x.drop j) (x.drop j).length := by
      have e₁ : x.length = (x.take j).length + (x.drop j).length := by
        conv_lhs => rw [← split, List.length_append]
      have h := h₁
      rw [e₁] at h
      conv at h => arg 3; rw [← split]
      exact (renewal_append_right right _).1 h
    have irr : Irreducible simple r (x.take j) := by
      refine ⟨List.ne_nil_of_length_pos (by omega), ?_, right, fun k k0 kj h ↦ ?_⟩
      · have h := h₀
        rw [← split] at h
        exact (renewal_append_left rest (Nat.zero_le _)).1 h
      · rw [lt] at kj
        have h' : Renewal simple r x k := by
          have := (renewal_append_left (a := x.take j) rest (j := k) (by omega)).2 h
          rwa [split] at this
        exact Nat.find_min ex (hj ▸ kj) ⟨k0, h'⟩
    obtain ⟨w, hw, ew⟩ := ih (x.drop j).length (by rw [List.length_drop]; omega) (x.drop j)
      rest rest' rfl
    refine ⟨x.take j :: w, fun b hb ↦ ?_, by rw [List.flatten_cons, ew, split]⟩
    rcases List.mem_cons.1 hb with h | h
    · exact h ▸ irr
    · exact hw b h

/-- **The parsing is unique.** -/
theorem flatten_inj : ∀ {v w : List (List σ)}, (∀ b ∈ v, Irreducible simple r b) →
    (∀ b ∈ w, Irreducible simple r b) → v.flatten = w.flatten → v = w
  | [], [], _, _, _ => rfl
  | [], c :: w, _, hw, e => by
    rw [List.flatten_nil, List.flatten_cons] at e
    exact absurd (List.append_eq_nil_iff.1 e.symm).1 (hw c List.mem_cons_self).ne
  | b :: v, [], hv, _, e => by
    rw [List.flatten_nil, List.flatten_cons] at e
    exact absurd (List.append_eq_nil_iff.1 e).1 (hv b List.mem_cons_self).ne
  | b :: v, c :: w, hv, hw, e => by
    have hb := hv b List.mem_cons_self
    have hc := hw c List.mem_cons_self
    have hv' : ∀ a ∈ v, Irreducible simple r a := fun a ha ↦ hv a (List.mem_cons_of_mem _ ha)
    have hw' : ∀ a ∈ w, Irreducible simple r a := fun a ha ↦ hw a (List.mem_cons_of_mem _ ha)
    rw [List.flatten_cons, List.flatten_cons] at e
    have key : ∀ (b c : List σ) (v w : List (List σ)), Irreducible simple r b →
        Irreducible simple r c → (∀ a ∈ v, Irreducible simple r a) →
        (∀ a ∈ w, Irreducible simple r a) → b ++ v.flatten = c ++ w.flatten →
        ¬ b.length < c.length := by
      intro b c v w hb hc hv hw e lt
      have h : Renewal simple r (b ++ v.flatten) b.length :=
        (renewal_append_left (renewal_flatten hv).1 le_rfl).2 hb.right
      rw [e] at h
      exact hc.inside _ (List.length_pos_of_ne_nil hb.ne) lt
        ((renewal_append_left (renewal_flatten hw).1 lt.le).1 h)
    have l : b.length = c.length := by
      have h₁ := key b c v w hb hc hv' hw' e
      have h₂ := key c b w v hc hb hw' hv' e.symm
      omega
    obtain ⟨e₁, e₂⟩ := List.append_inj e l
    rw [e₁, flatten_inj hv' hw' e₂]

end ColdIsing.Words
