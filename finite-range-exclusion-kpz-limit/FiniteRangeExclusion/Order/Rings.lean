/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Int.Even
public import FiniteRangeExclusion.Challenge

/-!
# Rings on a window, and the words that connect two configurations

A ring of type `b` at `i` exchanges the entries `i`, `i+1` of a word of occupations if they are
`(b, !b)`: for `b = true` a particle jumps to the right (a minimum of the height rises), for
`b = false` it jumps to the left. With common rings the order of the heights is kept, and words of
rings realise every rearrangement needed for [FR], Lemma 3.
-/

@[expose] public section

namespace FiniteRangeExclusion

/-- One ring of type `b` at `i`, on a word of occupations. -/
def ringL (b : Bool) : ℕ → List Bool → List Bool
  | 0, x :: y :: t => if x = b ∧ y = !b then y :: x :: t else x :: y :: t
  | i + 1, x :: t => x :: ringL b i t
  | _, l => l

/-- A word of rings. -/
def runL (ws : List (ℕ × Bool)) (l : List Bool) : List Bool :=
  ws.foldl (fun l r => ringL r.2 r.1 l) l

@[simp] theorem runL_nil (l : List Bool) : runL [] l = l := rfl

@[simp] theorem runL_cons (r : ℕ × Bool) (ws : List (ℕ × Bool)) (l : List Bool) :
    runL (r :: ws) l = runL ws (ringL r.2 r.1 l) := rfl

theorem runL_append (u v : List (ℕ × Bool)) (l : List Bool) :
    runL (u ++ v) l = runL v (runL u l) := by
  simp [runL, List.foldl_append]

theorem ringL_prefix (b : Bool) (i : ℕ) (p l : List Bool) :
    ringL b (p.length + i) (p ++ l) = p ++ ringL b i l := by
  induction p with
  | nil => simp
  | cons x p ih =>
    have : (x :: p).length + i = (p.length + i) + 1 := by simp; omega
    rw [this]
    simp [ringL, ih]

/-- The word moved `d` places to the right. -/
def shiftW (d : ℕ) (ws : List (ℕ × Bool)) : List (ℕ × Bool) :=
  ws.map fun r => (d + r.1, r.2)

theorem runL_shiftW (ws : List (ℕ × Bool)) (p l : List Bool) :
    runL (shiftW p.length ws) (p ++ l) = p ++ runL ws l := by
  induction ws generalizing l with
  | nil => simp [shiftW]
  | cons r ws ih =>
    have := ih (ringL r.2 r.1 l)
    simp only [shiftW, List.map_cons, runL_cons, ringL_prefix] at this ⊢
    exact this

/-! ## Rearranging letters

A word of letters is read in two ways, `e` and `f`, as words of occupations. If every exchange of two
neighbouring letters is made by one word of rings in both readings, then every rearrangement is. -/

variable {A : Type}

/-- The word `ws` takes `l₁` to `l₁'` and `l₂` to `l₂'`, whatever follows. -/
def Takes (ws : List (ℕ × Bool)) (l₁ l₁' l₂ l₂' : List Bool) : Prop :=
  ∀ t, runL ws (l₁ ++ t) = l₁' ++ t ∧ runL ws (l₂ ++ t) = l₂' ++ t

theorem exists_word_of_perm (e f : A → List Bool) (hlen : ∀ x, (e x).length = (f x).length)
    (hswap : ∀ x y, ∃ ws, Takes ws (e x ++ e y) (e y ++ e x) (f x ++ f y) (f y ++ f x))
    {u v : List A} (h : u.Perm v) :
    ∃ ws, runL ws (u.flatMap e) = v.flatMap e ∧ runL ws (u.flatMap f) = v.flatMap f := by
  suffices H : ∀ p q : List Bool, p.length = q.length →
      ∃ ws, runL ws (p ++ u.flatMap e) = p ++ v.flatMap e ∧
        runL ws (q ++ u.flatMap f) = q ++ v.flatMap f by
    simpa using H [] [] rfl
  induction h with
  | nil => exact fun p q _ => ⟨[], rfl, rfl⟩
  | cons x _ ih =>
    intro p q hpq
    obtain ⟨ws, h1, h2⟩ := ih (p ++ e x) (q ++ f x) (by simp [hpq, hlen])
    exact ⟨ws, by simpa using h1, by simpa using h2⟩
  | swap x y l =>
    intro p q hpq
    obtain ⟨ws, hw⟩ := hswap y x
    refine ⟨shiftW p.length ws, ?_, ?_⟩
    · have := (hw (l.flatMap e)).1
      simp only [List.flatMap_cons, ← List.append_assoc] at this ⊢
      rw [List.append_assoc p, List.append_assoc p, runL_shiftW, this]
      simp
    · have := (hw (l.flatMap f)).2
      simp only [List.flatMap_cons, ← List.append_assoc] at this ⊢
      rw [hpq, List.append_assoc q, List.append_assoc q, runL_shiftW, this]
      simp
  | trans _ _ ih₁ ih₂ =>
    intro p q hpq
    obtain ⟨w₁, h1, h2⟩ := ih₁ p q hpq
    obtain ⟨w₂, h3, h4⟩ := ih₂ p q hpq
    exact ⟨w₁ ++ w₂, by rw [runL_append, h1, h3], by rw [runL_append, h2, h4]⟩

/-! ### The flip pair: a word with one pair of sites at which the two readings differ -/

/-- The letters: a common step (`some b`), or the pair, read as `10` and as `01`. -/
def pairLo : Option Bool → List Bool
  | some b => [b]
  | none => [true, false]

/-- The second reading of the letters. -/
def pairHi : Option Bool → List Bool
  | some b => [b]
  | none => [false, true]

theorem pair_swap (x y : Option Bool) :
    ∃ ws, Takes ws (pairLo x ++ pairLo y) (pairLo y ++ pairLo x)
      (pairHi x ++ pairHi y) (pairHi y ++ pairHi x) := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _)
  · exact ⟨[], fun t => ⟨rfl, rfl⟩⟩
  · exact ⟨[(1, true), (0, true)], fun t => by simp [pairLo, pairHi, ringL]⟩
  · exact ⟨[(1, false), (0, false)], fun t => by simp [pairLo, pairHi, ringL]⟩
  · exact ⟨[(0, false), (1, false)], fun t => by simp [pairLo, pairHi, ringL]⟩
  · exact ⟨[], fun t => ⟨rfl, rfl⟩⟩
  · exact ⟨[(0, false)], fun t => by simp [pairLo, pairHi, ringL]⟩
  · exact ⟨[(0, true), (1, true)], fun t => by simp [pairLo, pairHi, ringL]⟩
  · exact ⟨[(0, true)], fun t => by simp [pairLo, pairHi, ringL]⟩
  · exact ⟨[], fun t => ⟨rfl, rfl⟩⟩

/-! ### The special step: a word with one site at which the two readings differ -/

/-- The letters: a common step (`some b`), or the special one, read as `1` and as `0`. -/
def oneLo : Option Bool → List Bool
  | some b => [b]
  | none => [true]

/-- The second reading of the letters. -/
def oneHi : Option Bool → List Bool
  | some b => [b]
  | none => [false]

theorem one_swap (x y : Option Bool) :
    ∃ ws, Takes ws (oneLo x ++ oneLo y) (oneLo y ++ oneLo x)
      (oneHi x ++ oneHi y) (oneHi y ++ oneHi x) := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _)
  · exact ⟨[], fun t => ⟨rfl, rfl⟩⟩
  · exact ⟨[(0, true)], fun t => by simp [oneLo, oneHi, ringL]⟩
  · exact ⟨[(0, false)], fun t => by simp [oneLo, oneHi, ringL]⟩
  · exact ⟨[(0, false)], fun t => by simp [oneLo, oneHi, ringL]⟩
  · exact ⟨[], fun t => ⟨rfl, rfl⟩⟩
  · exact ⟨[(0, false)], fun t => by simp [oneLo, oneHi, ringL]⟩
  · exact ⟨[(0, true)], fun t => by simp [oneLo, oneHi, ringL]⟩
  · exact ⟨[(0, true)], fun t => by simp [oneLo, oneHi, ringL]⟩
  · exact ⟨[], fun t => ⟨rfl, rfl⟩⟩

/-! ## Heights on a window -/

/-- The height after `j` steps, from the height `a` at the left end. -/
def ht (a : ℤ) (l : List Bool) (j : ℕ) : ℤ := a + ((l.take j).map stepOf).sum

/-- Two configurations with their left heights, one below the other. -/
structure Below (a : ℤ) (l : List Bool) (a' : ℤ) (l' : List Bool) : Prop where
  length : l.length = l'.length
  even : Even (a' - a)
  le : ∀ j, ht a l j ≤ ht a' l' j

theorem ht_zero (a : ℤ) (l : List Bool) : ht a l 0 = a := by simp [ht]

theorem ht_cons (a : ℤ) (x : Bool) (l : List Bool) (j : ℕ) :
    ht a (x :: l) (j + 1) = ht (a + stepOf x) l j := by
  simp [ht, add_assoc]

theorem ringL_length (b : Bool) (i : ℕ) (l : List Bool) : (ringL b i l).length = l.length := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] => rfl
    | [_] => rfl
    | x :: y :: t => simp only [ringL]; split <;> rfl
  | succ i ih =>
    match l with
    | [] => rfl
    | x :: t => simp [ringL, ih]

theorem runL_length (ws : List (ℕ × Bool)) (l : List Bool) : (runL ws l).length = l.length := by
  induction ws generalizing l with
  | nil => rfl
  | cons r ws ih => rw [runL_cons, ih, ringL_length]

/-- The difference of two heights with common parity of the left ends has the same parity. -/
theorem even_ht_sub {a a' : ℤ} {l l' : List Bool} (h : l.length = l'.length) (e : Even (a' - a))
    (j : ℕ) : Even (ht a' l' j - ht a l j) := by
  induction j generalizing a a' l l' with
  | zero => simpa [ht_zero] using e
  | succ j ih =>
    match l, l', h with
    | [], [], _ => simpa [ht] using e
    | x :: t, y :: t', h =>
      rw [ht_cons, ht_cons]
      refine ih (by simpa using h) ?_
      have : Even (stepOf y - stepOf x) := by cases x <;> cases y <;> decide
      have := e.add this
      convert this using 1; ring

theorem below_cons {a a' : ℤ} {x y : Bool} {l l' : List Bool} :
    Below a (x :: l) a' (y :: l') ↔
      (Even (a' - a) ∧ a ≤ a') ∧ Below (a + stepOf x) l (a' + stepOf y) l' := by
  have hp : Even (stepOf y - stepOf x) := by cases x <;> cases y <;> decide
  constructor
  · intro h
    refine ⟨⟨h.even, by simpa [ht_zero] using h.le 0⟩, by simpa using h.length, ?_, fun j => ?_⟩
    · convert h.even.add hp using 1; ring
    · simpa [ht_cons] using h.le (j + 1)
  · rintro ⟨⟨e, ha⟩, h⟩
    refine ⟨by simpa using h.length, e, fun j => ?_⟩
    cases j with
    | zero => simpa [ht_zero] using ha
    | succ j => simpa [ht_cons] using h.le j

theorem stepOf_true : stepOf true = -1 := rfl

theorem stepOf_false : stepOf false = 1 := rfl

theorem even_stepOf_sub (x y : Bool) : Even (stepOf y - stepOf x) := by
  cases x <;> cases y <;> decide

/-- A common ring keeps the order. -/
theorem Below.ring {a a' : ℤ} {l l' : List Bool} (h : Below a l a' l') (b : Bool) (i : ℕ) :
    Below a (ringL b i l) a' (ringL b i l') := by
  induction i generalizing a a' l l' with
  | zero =>
    match l, l', h with
    | [], [], h => exact h
    | [x], [y], h => exact h
    | x :: x₂ :: t, y :: y₂ :: t', h =>
      obtain ⟨⟨e, ha⟩, h1⟩ := below_cons.1 h
      obtain ⟨⟨e1, ha1⟩, h2⟩ := below_cons.1 h1
      have ha2 : a + stepOf x + stepOf x₂ ≤ a' + stepOf y + stepOf y₂ := by
        simpa [ht_zero] using h2.le 0
      have e2 := h2.even
      have key : ∀ (u v u' v' : Bool), u = v' → v = u' → True := fun _ _ _ _ _ _ => trivial
      have hpar : a' - a ≠ 1 ∧ a' - a ≠ -1 := by
        obtain ⟨k, hk⟩ := e
        omega
      have goal : ∀ (p q r s : Bool), Even (a' + stepOf r - (a + stepOf p)) →
          a + stepOf p ≤ a' + stepOf r → a + stepOf p + stepOf q = a + stepOf x + stepOf x₂ →
          a' + stepOf r + stepOf s = a' + stepOf y + stepOf y₂ →
          Below a (p :: q :: t) a' (r :: s :: t') := by
        intro p q r s hpr hle hpq hrs
        refine below_cons.2 ⟨⟨e, ha⟩, below_cons.2 ⟨⟨hpr, hle⟩, ?_⟩⟩
        rw [hpq, hrs]
        exact h2
      simp only [ringL]
      split <;> split <;> rename_i c c'
      · obtain ⟨rfl, rfl⟩ := c; obtain ⟨rfl, rfl⟩ := c'
        refine goal _ _ _ _ ?_ ?_ (by ring) (by ring)
        · convert e using 1; ring
        · omega
      · obtain ⟨rfl, rfl⟩ := c
        refine goal _ _ _ _ ?_ ?_ (by cases x <;> simp [stepOf]) rfl
        · convert e.add (even_stepOf_sub (!x) y) using 1; ring
        · obtain ⟨k, hk⟩ := e
          cases x <;> cases y <;> cases y₂ <;>
            first
            | exact absurd ⟨rfl, rfl⟩ c'
            | (simp only [stepOf_true, stepOf_false, Bool.not_true, Bool.not_false] at ha1 ha2 ⊢
               omega)
      · obtain ⟨rfl, rfl⟩ := c'
        refine goal _ _ _ _ ?_ ?_ rfl (by cases y <;> simp [stepOf])
        · convert e.add (even_stepOf_sub x (!y)) using 1; ring
        · obtain ⟨k, hk⟩ := e
          cases y <;> cases x <;> cases x₂ <;>
            first
            | exact absurd ⟨rfl, rfl⟩ c
            | (simp only [stepOf_true, stepOf_false, Bool.not_true, Bool.not_false] at ha1 ha2 ⊢
               omega)
      · exact h
  | succ i ih =>
    match l, l', h with
    | [], [], h => exact h
    | x :: t, y :: t', h =>
      obtain ⟨e, h1⟩ := below_cons.1 h
      exact below_cons.2 ⟨e, ih h1⟩

theorem Below.run {a a' : ℤ} {l l' : List Bool} (h : Below a l a' l') (ws : List (ℕ × Bool)) :
    Below a (runL ws l) a' (runL ws l') := by
  induction ws generalizing l l' with
  | nil => exact h
  | cons r ws ih => exact ih (h.ring r.2 r.1)

theorem Below.refl (a : ℤ) (l : List Bool) : Below a l a l :=
  ⟨rfl, by simp, fun _ => le_rfl⟩

theorem Below.trans {a a' a'' : ℤ} {l l' l'' : List Bool} (h : Below a l a' l')
    (h' : Below a' l' a'' l'') : Below a l a'' l'' :=
  ⟨h.length.trans h'.length, by convert h'.even.add h.even using 1; ring,
    fun j => (h.le j).trans (h'.le j)⟩

end FiniteRangeExclusion
