/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Tactic

/-!
# Pairs of letters in reduced words

A letter of the free group on `α` is a pair `(a, true)`, the generator `a`, or `(a, false)`, its
inverse.  Fix one generator `b`.  A pair of letters is *up* if both letters have the same sign and,
in addition, are different or both equal to `b` or `b⁻¹`.  All other pairs are *down*.

What makes this rule work:

* a pair is up exactly when the inverse pair is up (`up_bar`);
* if a word begins with an up pair, and its inverse begins with a down pair, then multiplication by
  this word from the left keeps the words that begin with an up pair (`begins_mul`), and the same
  with up and down exchanged: at most one letter of each word is cancelled;
* between two neighbouring letters `x z` one can insert `c c⁻¹` so that `x c` is down and `c⁻¹ z` is
  up, unless `x` is `b` or `b⁻¹` and `z` is not (`exists_cut`).
-/

@[expose] public section

namespace DeroinNavasRivas.ThreeSteps

open FreeGroup

/-! ## Signs -/

theorem bool_inj {p q : Bool} (h : (!p) = !q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

theorem bool_ne {p : Bool} (h : p = !p) : False := by
  revert h
  cases p <;> decide

theorem bool_not {p q : Bool} (h : ¬p = q) : (!p) = q := by
  cases p <;> cases q <;> first | rfl | exact (h rfl).elim

theorem bool_eq {p q : Bool} (h : ¬(!p) = q) : q = p := by
  cases p <;> cases q <;> first | rfl | exact (h rfl).elim

/-! ## Letters and pairs -/

variable {α : Type*}

/-- The inverse of a letter. -/
def bar (x : α × Bool) : α × Bool := (x.1, !x.2)

/-- A pair of letters is up: the same sign, and different letters or the letter `b` twice. -/
def Up (b : α) (x y : α × Bool) : Prop := x.2 = y.2 ∧ (x.1 ≠ y.1 ∨ x.1 = b)

/-- A pair is up exactly when the inverse pair is up. -/
theorem up_bar {b : α} {x y : α × Bool} : Up b (bar y) (bar x) ↔ Up b x y := by
  constructor
  · rintro ⟨h, k⟩
    refine ⟨(bool_inj (p := y.2) (q := x.2) h).symm, ?_⟩
    by_cases e : x.1 = y.1
    · exact Or.inr (k.elim (fun n ↦ absurd e.symm n) (fun n ↦ e.trans n))
    · exact Or.inl e
  · rintro ⟨h, k⟩
    refine ⟨congrArg not h.symm, ?_⟩
    by_cases e : y.1 = x.1
    · exact Or.inr (k.elim (fun n ↦ absurd e.symm n) (fun n ↦ e.trans n))
    · exact Or.inl e

/-- The place between the neighbouring letters `x` and `z` of a reduced word can be cut: there is a
letter `c` such that `x c` is reduced and down and `c⁻¹ z` is up. -/
theorem exists_cut {a b : α} (hab : a ≠ b) {x z : α × Bool} (hxz : x.1 = z.1 → x.2 = z.2)
    (h : x.1 ≠ b ∨ z.1 = b) :
    ∃ c : α × Bool, (x.1 = c.1 → x.2 = c.2) ∧ ¬Up b x c ∧ Up b (bar c) z := by
  by_cases hs : x.2 = z.2
  · by_cases hx : x.1 = b
    · -- `x = z` is `b` or `b⁻¹`: take the letter `a` with the other sign
      have hz : z.1 = b := h.resolve_left (fun k ↦ k hx)
      exact ⟨(a, !z.2), fun k ↦ absurd (k.symm.trans hx) hab, fun k ↦ bool_ne (hs.symm.trans k.1),
        Bool.not_not _, Or.inl (fun k ↦ hab (k.trans hz))⟩
    · -- the same sign, and `x` is not `b` or `b⁻¹`: take the letter `b` with the other sign
      exact ⟨(b, !z.2), fun k ↦ absurd k hx, fun k ↦ bool_ne (hs.symm.trans k.1),
        Bool.not_not _, Or.inr rfl⟩
  · -- opposite signs: take `x` itself
    have hx : x.1 ≠ b := fun k ↦ h.elim (fun n ↦ n k) (fun n ↦ hs (hxz (k.trans n.symm)))
    exact ⟨x, fun _ ↦ rfl, fun k ↦ k.2.elim (fun n ↦ n rfl) hx, bool_not hs,
      Or.inl (fun k ↦ hs (hxz k))⟩

/-! ## Words that begin with a given kind of pair -/

/-- The word has at least two letters, and its first pair is of the kind `T`. -/
def Begins (T : α × Bool → α × Bool → Prop) : List (α × Bool) → Prop
  | x :: y :: _ => T x y
  | _ => False

theorem exists_of_begins {T : α × Bool → α × Bool → Prop} :
    ∀ {L : List (α × Bool)}, Begins T L → ∃ x y M, L = x :: y :: M ∧ T x y
  | [], h => False.elim h
  | [_], h => False.elim h
  | x :: y :: M, h => ⟨x, y, M, rfl, h⟩

theorem begins_mono {S T : α × Bool → α × Bool → Prop} (h : ∀ x y, S x y → T x y) :
    ∀ {L : List (α × Bool)}, Begins S L → Begins T L
  | [], k => False.elim k
  | [_], k => False.elim k
  | x :: y :: _, k => h x y k

theorem not_begins_both {T : α × Bool → α × Bool → Prop} :
    ∀ {L : List (α × Bool)}, Begins T L → Begins (fun x y ↦ ¬T x y) L → False
  | [], h, _ => False.elim h
  | [_], h, _ => False.elim h
  | x :: y :: _, h, k => (show ¬T x y from k) h

/-- The first pair does not depend on what follows the second letter. -/
theorem begins_append {T : α × Bool → α × Bool → Prop} {n y : α × Bool}
    {N K K' : List (α × Bool)} (h : Begins T (n :: N ++ y :: K)) :
    Begins T (n :: N ++ y :: K') := by
  cases N with
  | nil => exact h
  | cons _ _ => exact h

theorem begins_append_two {T : α × Bool → α × Bool → Prop} {x y : α × Bool}
    {L K K' : List (α × Bool)} (h : Begins T (L ++ x :: y :: K)) :
    Begins T (L ++ x :: y :: K') := by
  cases L with
  | nil => exact h
  | cons _ _ => exact begins_append h

theorem begins_or (T : α × Bool → α × Bool → Prop) (L K : List (α × Bool)) (x y : α × Bool) :
    Begins T (L ++ x :: y :: K) ∨ Begins (fun u v ↦ ¬T u v) (L ++ x :: y :: K) := by
  rcases L with _ | ⟨n, _ | ⟨m, N⟩⟩
  · exact Classical.em (T x y)
  · exact Classical.em (T n x)
  · exact Classical.em (T n m)

/-! ## Inverse words and cancellation -/

theorem invRev_two (x y : α × Bool) (M : List (α × Bool)) :
    invRev (x :: y :: M) = invRev M ++ [bar y, bar x] := by
  simp [invRev, bar]

theorem invRev_append_two (A B : List (α × Bool)) (x y : α × Bool) :
    invRev (A ++ x :: y :: B) = invRev B ++ bar y :: bar x :: invRev A := by
  simp [invRev, bar]

theorem mk_cancel (A B : List (α × Bool)) (c : α × Bool) :
    FreeGroup.mk (A ++ c :: bar c :: B) = FreeGroup.mk (A ++ B) := by
  obtain ⟨z, s⟩ := c
  exact Quot.sound Red.Step.not

theorem mk_cancel' (A B : List (α × Bool)) (c : α × Bool) :
    FreeGroup.mk (A ++ bar c :: c :: B) = FreeGroup.mk (A ++ B) := by
  obtain ⟨z, s⟩ := c
  exact Quot.sound Red.Step.not_rev

theorem length_two (x y : α × Bool) :
    ∀ L : List (α × Bool), (L ++ [x, y]).length = L.length + 2
  | [] => rfl
  | _ :: L => congrArg (· + 1) (length_two x y L)

/-- Every reduced word can be made longer by one letter: repeat the last one. -/
theorem exists_next (b : α) {L : List (α × Bool)} (h : IsReduced L) :
    ∃ x, IsReduced (L ++ [x]) := by
  rcases List.eq_nil_or_concat' L with rfl | ⟨N, x, rfl⟩
  · exact ⟨(b, true), IsReduced.singleton⟩
  · have k : IsReduced [x, x] := isReduced_cons_cons.mpr ⟨fun _ ↦ rfl, IsReduced.singleton⟩
    have k' : IsReduced ([x] ++ [x]) := k
    exact ⟨x, IsReduced.append_overlap h k' (List.cons_ne_nil x [])⟩

section Words

variable [DecidableEq α]

theorem toWord_of_reduced {L : List (α × Bool)} (h : IsReduced L) :
    (FreeGroup.mk L).toWord = L :=
  toWord_mk.trans h.reduce_eq

/-- If the inverse of `g` begins with a pair `x y`, then `g` ends with the pair `y⁻¹ x⁻¹`. -/
theorem exists_end {S : α × Bool → α × Bool → Prop} {g : FreeGroup α}
    (h : Begins S g⁻¹.toWord) : ∃ N x y, g.toWord = N ++ [bar y, bar x] ∧ S x y := by
  obtain ⟨x, y, M, e, k⟩ := exists_of_begins h
  refine ⟨invRev M, x, y, ?_, k⟩
  rw [← invRev_two, ← e, toWord_inv, invRev_invRev]

/-- Let `T` be a kind of pairs that does not change when a pair is inverted.  If `g` begins with a
pair of the kind `T` and its inverse does not, then `g h` begins with a pair of the kind `T` as soon
as `h` does. -/
theorem begins_mul {T : α × Bool → α × Bool → Prop} (hT : ∀ x y, T (bar y) (bar x) → T x y)
    {g h : FreeGroup α} (hg : Begins T g.toWord) (hg' : Begins (fun x y ↦ ¬T x y) g⁻¹.toWord)
    (hh : Begins T h.toWord) : Begins T (g * h).toWord := by
  obtain ⟨N₀, x, y, eg, hxy⟩ := exists_end hg'
  have hxy' : ¬T x y := hxy
  rw [eg] at hg
  have hN : N₀ ≠ [] := by
    intro h0
    rw [h0] at hg
    exact hxy' (hT x y hg)
  obtain ⟨n, N, eN⟩ := List.exists_cons_of_ne_nil hN
  rw [eN] at eg hg
  obtain ⟨c, d, K, eh, hcd⟩ := exists_of_begins hh
  have rg : IsReduced (n :: N ++ [bar y, bar x]) := by
    rw [← eg]
    exact isReduced_toWord
  have rh : IsReduced (c :: d :: K) := by
    rw [← eh]
    exact isReduced_toWord
  have rg' := List.isChain_append_cons_cons.mp rg
  have egh : g * h = FreeGroup.mk (n :: N ++ bar y :: bar x :: c :: d :: K) := by
    have k : n :: N ++ [bar y, bar x] ++ c :: d :: K = n :: N ++ bar y :: bar x :: c :: d :: K :=
      List.append_assoc (n :: N) [bar y, bar x] (c :: d :: K)
    rw [← k, ← mul_mk, ← eg, ← eh, mk_toWord, mk_toWord]
  by_cases hc : c = x
  · -- one letter of each word is cancelled, and no second one
    rw [hc] at egh hcd rh
    have hd : (bar y).1 = d.1 → (bar y).2 = d.2 := by
      intro h1
      by_contra h2
      have e : d = y := Prod.ext h1.symm (bool_eq h2)
      rw [e] at hcd
      exact hxy' hcd
    have s := mk_cancel' (n :: N ++ [bar y]) (d :: K) x
    have k : ∀ L : List (α × Bool), n :: N ++ [bar y] ++ L = n :: N ++ bar y :: L :=
      fun L ↦ List.append_assoc (n :: N) [bar y] L
    rw [k, k] at s
    have hr : IsReduced (n :: N ++ bar y :: d :: K) :=
      List.isChain_append_cons_cons.mpr ⟨rg'.1, hd, (isReduced_cons_cons.mp rh).2⟩
    rw [egh, s, toWord_of_reduced hr]
    exact begins_append hg
  · -- nothing is cancelled
    have hx : (bar x).1 = c.1 → (bar x).2 = c.2 := by
      intro h1
      by_contra h2
      exact hc (Prod.ext h1.symm (bool_eq h2))
    have hr : IsReduced (n :: N ++ bar y :: bar x :: c :: d :: K) :=
      List.isChain_append_cons_cons.mpr ⟨rg'.1, rg'.2.1, isReduced_cons_cons.mpr ⟨hx, rh⟩⟩
    rw [egh, toWord_of_reduced hr]
    exact begins_append hg

end Words

end DeroinNavasRivas.ThreeSteps
