/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Words with given numbers of letters

`lists c` is the set of words with `c x` letters `x`; there are `(∑ c)! / ∏ (c x)!` of them.
`fill m σ` writes the signs `σ` into the empty places of the word `m` of defects.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace ColdIsing.Words

/-- Letters are compared by the decidable equality. -/
@[reducible] def sumBEq (α β : Type*) [DecidableEq α] [DecidableEq β] : BEq (α ⊕ β) :=
  instBEqOfDecidableEq

/-- Letters are compared by the decidable equality. -/
@[reducible] def optionBEq (α : Type*) [DecidableEq α] : BEq (Option α) :=
  instBEqOfDecidableEq

attribute [local instance 2000] sumBEq optionBEq

section count

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem sum_count_eq (w : List α) : ∑ x, w.count x = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.count_cons, sum_add_distrib, ih, List.length_cons, beq_iff_eq, sum_ite_eq,
      mem_univ, if_true]

/-- The words with `c x` letters `x`. -/
def lists (c : α → ℕ) : Finset (List α) :=
  ((univ : Finset (Fin (∑ x, c x) → α)).image List.ofFn).filter fun w ↦ ∀ x, w.count x = c x

theorem mem_lists {c : α → ℕ} {w : List α} : w ∈ lists c ↔ ∀ x, w.count x = c x := by
  unfold lists
  rw [mem_filter, mem_image]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hl : w.length = ∑ x, c x := by
    rw [← sum_count_eq w]
    exact sum_congr rfl fun x _ ↦ h x
  refine ⟨fun i ↦ w[(i : ℕ)]'(by omega), mem_univ _, ?_⟩
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 ↦ ?_
  simp

theorem length_of_mem_lists {c : α → ℕ} {w : List α} (h : w ∈ lists c) :
    w.length = ∑ x, c x := by
  rw [← sum_count_eq w]
  exact sum_congr rfl fun x _ ↦ mem_lists.1 h x

theorem card_lists_mul (c : α → ℕ) :
    (lists c).card * ∏ x, (c x).factorial = (∑ x, c x).factorial := by
  obtain ⟨n, hn⟩ : ∃ n, ∑ x, c x = n := ⟨_, rfl⟩
  induction n generalizing c with
  | zero =>
    have h0 : ∀ x, c x = 0 := fun x ↦ (sum_eq_zero_iff.1 hn) x (mem_univ _)
    have e : lists c = {[]} := by
      ext w
      rw [mem_lists, mem_singleton]
      constructor
      · intro h
        refine List.eq_nil_iff_forall_not_mem.2 fun x hx ↦ ?_
        have := List.count_pos_iff.2 hx
        rw [h x, h0 x] at this
        omega
      · rintro rfl x
        rw [List.count_nil, h0 x]
    rw [e, hn, card_singleton, prod_eq_one fun x _ ↦ by rw [h0 x, Nat.factorial_zero]]
    rfl
  | succ n ih =>
    set S := univ.filter fun x ↦ 0 < c x with hS
    set d : α → α → ℕ := fun x ↦ Function.update c x (c x - 1) with hd
    have dsum : ∀ x, 0 < c x → ∑ y, d x y = n := by
      intro x hx
      have h1 : ∑ y, d x y + 1 = ∑ y, c y := by
        rw [← sum_erase_add univ _ (mem_univ x), ← sum_erase_add univ c (mem_univ x)]
        have e : ∑ y ∈ univ.erase x, d x y = ∑ y ∈ univ.erase x, c y :=
          sum_congr rfl fun y hy ↦ Function.update_of_ne (mem_erase.1 hy).1 _ _
        have e' : d x x = c x - 1 := Function.update_self _ _ _
        rw [e, e']
        omega
      omega
    have cnt : ∀ x, 0 < c x → ∀ w : List α,
        (∀ y, (x :: w).count y = c y) ↔ ∀ y, w.count y = d x y := by
      intro x hx w
      refine forall_congr' fun y ↦ ?_
      rw [List.count_cons]
      by_cases hy : y = x
      · subst hy
        rw [show d y y = c y - 1 from Function.update_self _ _ _]
        simp only [beq_self_eq_true, if_true]
        omega
      · rw [show d x y = c y from Function.update_of_ne hy _ _]
        have : ¬x = y := fun h ↦ hy h.symm
        simp [this]
    have split : lists c = S.biUnion fun x ↦ (lists (d x)).image (List.cons x) := by
      ext w
      rw [mem_biUnion]
      constructor
      · intro h
        cases w with
        | nil =>
          have h0 : ∀ x, c x = 0 := fun x ↦ by rw [← mem_lists.1 h x, List.count_nil]
          rw [sum_eq_zero fun x _ ↦ h0 x] at hn
          omega
        | cons x w =>
          have hx : 0 < c x := by
            rw [← mem_lists.1 h x]
            exact List.count_pos_iff.2 List.mem_cons_self
          refine ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, mem_image.2 ⟨w, ?_, rfl⟩⟩
          exact mem_lists.2 ((cnt x hx w).1 (mem_lists.1 h))
      · rintro ⟨x, hx, h⟩
        obtain ⟨v, hv, rfl⟩ := mem_image.1 h
        exact mem_lists.2 ((cnt x (mem_filter.1 hx).2 v).2 (mem_lists.1 hv))
    have disj : (S : Set α).PairwiseDisjoint fun x ↦ (lists (d x)).image (List.cons x) := by
      intro x _ y _ hxy
      rw [Function.onFun, disjoint_left]
      intro w hx hy
      obtain ⟨u, -, rfl⟩ := mem_image.1 hx
      obtain ⟨v, -, e⟩ := mem_image.1 hy
      exact hxy (List.cons.inj e).1.symm
    have each : ∀ x ∈ S, ((lists (d x)).image (List.cons x)).card * ∏ y, (c y).factorial =
        n.factorial * c x := by
      intro x hx
      have hx' := (mem_filter.1 hx).2
      rw [card_image_of_injective _ List.cons_injective]
      have h1 := ih (d x) (dsum x hx')
      rw [dsum x hx'] at h1
      have h2 : ∏ y, (c y).factorial = (∏ y, (d x y).factorial) * c x := by
        rw [← prod_erase_mul univ _ (mem_univ x),
          ← prod_erase_mul univ (fun y ↦ (d x y).factorial) (mem_univ x)]
        have e : ∏ y ∈ univ.erase x, (d x y).factorial = ∏ y ∈ univ.erase x, (c y).factorial :=
          prod_congr rfl fun y hy ↦ by
            rw [show d x y = c y from Function.update_of_ne (mem_erase.1 hy).1 _ _]
        have e' : d x x = c x - 1 := Function.update_self _ _ _
        rw [e, e', mul_assoc]
        congr 1
        rw [mul_comm]
        exact (Nat.mul_factorial_pred hx'.ne').symm
      rw [h2, ← mul_assoc, h1]
    rw [split, card_biUnion disj, sum_mul, sum_congr rfl each, ← mul_sum, hn,
      Nat.factorial_succ]
    have : ∑ x ∈ S, c x = n + 1 := by
      rw [hS, sum_filter_of_ne fun x _ h ↦ Nat.pos_of_ne_zero h, hn]
    rw [this, mul_comm]

/-- The places of the letter `z` in `w`. -/
def letterPlaces (w : List α) (z : α) : Finset ℕ := (range w.length).filter fun i ↦ w[i]? = some z

omit [Fintype α] in
theorem card_letterPlaces (w : List α) (z : α) : (letterPlaces w z).card = w.count z := by
  induction w using List.reverseRecOn with
  | nil => simp [letterPlaces]
  | append_singleton w a ih =>
    have e : letterPlaces (w ++ [a]) z =
        letterPlaces w z ∪ if a = z then {w.length} else ∅ := by
      ext i
      unfold letterPlaces
      rw [mem_filter, mem_range, mem_union, mem_filter, mem_range, List.length_append,
        List.length_singleton]
      rcases lt_trichotomy i w.length with h | h | h
      · rw [List.getElem?_append_left h]
        have h' : i < w.length + 1 := by omega
        have : i ∉ (if a = z then ({w.length} : Finset ℕ) else ∅) := by
          split_ifs
          · rw [mem_singleton]
            omega
          · simp
        simp [h, h', this]
      · subst h
        rw [List.getElem?_concat_length]
        split_ifs with c
        · simp [c]
        · simp [c]
      · have : i ∉ (if a = z then ({w.length} : Finset ℕ) else ∅) := by
          split_ifs
          · rw [mem_singleton]
            omega
          · simp
        have h1 : ¬i < w.length + 1 := by omega
        have h2 : ¬i < w.length := by omega
        simp [h1, h2, this]
    have d : Disjoint (letterPlaces w z) (if a = z then {w.length} else ∅) := by
      split_ifs
      · rw [disjoint_singleton_right]
        simp [letterPlaces]
      · exact disjoint_empty_right _
    rw [e, card_union_of_disjoint d, ih, List.count_append, List.count_singleton]
    by_cases c : a = z
    · simp [c]
    · simp [c]

end count

section fill

variable {A : Type*}

/-- The word of defects behind a word. -/
def shape (w : List (Bool ⊕ A)) : List (Option A) := w.map (Sum.elim (fun _ ↦ none) some)

/-- The signs of a word. -/
def signs (w : List (Bool ⊕ A)) : List Bool := w.filterMap Sum.getLeft?

/-- The signs written into the empty places. -/
def fill : List (Option A) → List Bool → List (Bool ⊕ A)
  | [], _ => []
  | some a :: m, σ => .inr a :: fill m σ
  | none :: m, b :: σ => .inl b :: fill m σ
  | none :: m, [] => fill m []

@[simp] theorem signs_nil : signs ([] : List (Bool ⊕ A)) = [] := rfl

@[simp] theorem signs_inl (b : Bool) (w : List (Bool ⊕ A)) : signs (.inl b :: w) = b :: signs w :=
  rfl

@[simp] theorem signs_inr (a : A) (w : List (Bool ⊕ A)) : signs (.inr a :: w) = signs w := rfl

@[simp] theorem shape_nil : shape ([] : List (Bool ⊕ A)) = [] := rfl

@[simp] theorem shape_inl (b : Bool) (w : List (Bool ⊕ A)) :
    shape (.inl b :: w) = none :: shape w := rfl

@[simp] theorem shape_inr (a : A) (w : List (Bool ⊕ A)) :
    shape (.inr a :: w) = some a :: shape w := rfl

theorem fill_shape (w : List (Bool ⊕ A)) : fill (shape w) (signs w) = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | inl b => simp [fill, ih]
    | inr a => simp [fill, ih]

variable [DecidableEq A]

theorem shape_fill (m : List (Option A)) (σ : List Bool) (h : m.count none = σ.length) :
    shape (fill m σ) = m ∧ signs (fill m σ) = σ := by
  induction m generalizing σ with
  | nil =>
    have : σ = [] := List.eq_nil_of_length_eq_zero (by simpa using h.symm)
    subst this
    exact ⟨rfl, rfl⟩
  | cons x m ih =>
    cases x with
    | some a =>
      have h' : m.count none = σ.length := by simpa using h
      obtain ⟨h1, h2⟩ := ih σ h'
      exact ⟨by simp [fill, h1], by simp [fill, h2]⟩
    | none =>
      cases σ with
      | nil => simp at h
      | cons b σ =>
        have h' : m.count none = σ.length := by simpa using h
        obtain ⟨h1, h2⟩ := ih σ h'
        exact ⟨by simp [fill, h1], by simp [fill, h2]⟩

theorem count_inr (w : List (Bool ⊕ A)) (a : A) : w.count (.inr a) = (shape w).count (some a) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | inl b => simp [List.count_cons, ih]
    | inr c => simp [List.count_cons, ih]

theorem count_inl (w : List (Bool ⊕ A)) (b : Bool) : w.count (.inl b) = (signs w).count b := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | inl c => simp [List.count_cons, ih]
    | inr a => simp [List.count_cons, ih]

theorem count_none (w : List (Bool ⊕ A)) : (shape w).count none = (signs w).length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | inl c => simp [List.count_cons, ih]
    | inr a => simp [List.count_cons, ih]

end fill

end ColdIsing.Words
