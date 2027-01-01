/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.Sort
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Separation of two ordered paths by a short word of rings

Let the path with start `a` and steps `s` lie below the path with start `b` and steps `t`, let the two
be different, and let `a`, `b` have the same parity.  Then for every flip `(w, flip j w)` in the class of
`s` one word of rings takes `s` to `w` and `t` to a path that lies above `flip j w`
(`WordBound.separate`), and in the same way for flips in the class of `t` (`WordBound.separate'`).
The length of the words is bounded by a number that depends on the size of the window only.

The reason: look at the lowest place of the lower path where the two paths differ.  The lower path can
be raised there and stays below the other one (`exists_raise`).  This is a flip, or it changes the last
step, or the first step together with the start.  In all three cases the difference can be brought to
the wanted place by one word (`reach_inner`, `reach_right`, `reach_left`).
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Window

variable {m : ℕ}

/-- If a path lies below a different one, it can be raised at one place and still lies below it. -/
theorem exists_raise {a b : ℤ} {s t : Steps m} (h : Below a s b t) (he : Even (b - a))
    (hne : ¬ (a = b ∧ s = t)) :
    (∃ j : Fin m, (s j.castSucc = false ∧ s j.succ = true) ∧ Below a (flip j s) b t) ∨
      (s (Fin.last m) = false ∧ Below a (Function.update s (Fin.last m) true) b t) ∨
      (s 0 = true ∧ Below (a + 2) (Function.update s 0 false) b t) := by
  have hgap : ∀ k, a + height s k ≠ b + height t k → a + height s k + 2 ≤ b + height t k := by
    intro k hk
    obtain ⟨c, hc⟩ := he
    obtain ⟨d, hd⟩ := even_height_sub s t k
    have h1 := h k
    omega
  have hex : ∃ k, k < m + 2 ∧ a + height s k ≠ b + height t k := by
    by_contra hall
    have hall' : ∀ k, k < m + 2 → a + height s k = b + height t k := fun k hk ↦ by
      by_contra hc
      exact hall ⟨k, hk, hc⟩
    have h0 := hall' 0 (by omega)
    rw [height_zero, height_zero] at h0
    have hab : a = b := by omega
    refine hne ⟨hab, eq_of_height fun k hk ↦ ?_⟩
    have h1 := hall' k (by omega)
    omega
  obtain ⟨k₀, hk₀, hk₀'⟩ := hex
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image
    ((range (m + 2)).filter fun k ↦ a + height s k ≠ b + height t k) (fun k ↦ height s k)
    ⟨k₀, mem_filter.2 ⟨mem_range.2 hk₀, hk₀'⟩⟩
  obtain ⟨hkr, hkne⟩ := mem_filter.1 hk
  have hkm : k < m + 2 := mem_range.1 hkr
  have hg := hgap k hkne
  have hlow : ∀ l, l < m + 2 → height s l < height s k → a + height s l = b + height t l := by
    intro l hl hlt
    by_contra hl'
    have h1 : height s k ≤ height s l := hmin l (mem_filter.2 ⟨mem_range.2 hl, hl'⟩)
    omega
  have hup : ∀ i : Fin (m + 1), (i : ℕ) = k → s i = true := by
    intro i hi
    rcases inc_cases (s i) with ⟨x, _⟩ | ⟨_, x⟩
    · exact x
    · exfalso
      have h1 := height_succ s i
      have h2 := height_succ t i
      rw [hi] at h1 h2
      have h4 := i.isLt
      have h3 := hlow (k + 1) (by omega) (by omega)
      rcases inc_cases (t i) with ⟨_, y⟩ | ⟨_, y⟩ <;> omega
  have hdown : ∀ i : Fin (m + 1), (i : ℕ) + 1 = k → s i = false := by
    intro i hi
    rcases inc_cases (s i) with ⟨_, x⟩ | ⟨x, _⟩
    · exfalso
      have h1 := height_succ s i
      have h2 := height_succ t i
      rw [hi] at h1 h2
      have h4 := i.isLt
      have h3 := hlow (i : ℕ) (by omega) (by omega)
      rcases inc_cases (t i) with ⟨_, y⟩ | ⟨_, y⟩ <;> omega
    · exact x
  have it : inc true = 1 := rfl
  have iz : inc false = -1 := rfl
  by_cases hk0 : k = 0
  · -- the left end
    have h1 : s 0 = true := hup 0 hk0.symm
    have i1 : inc (s 0) = 1 := congrArg inc h1
    refine Or.inr (Or.inr ⟨h1, fun l ↦ ?_⟩)
    rw [height_update]
    by_cases hl : l = 0
    · have hl' : ¬ ((0 : Fin (m + 1)) : ℕ) < l := by
        rw [hl]
        exact Nat.not_lt_zero _
      rw [if_neg hl', hl]
      rw [hk0] at hg
      omega
    · have hl' : ((0 : Fin (m + 1)) : ℕ) < l := Nat.pos_of_ne_zero hl
      have h2 := h l
      rw [if_pos hl']
      omega
  · by_cases hkl : k = m + 1
    · -- the right end
      have h1 : s (Fin.last m) = false := hdown (Fin.last m) hkl.symm
      have i1 : inc (s (Fin.last m)) = -1 := congrArg inc h1
      refine Or.inr (Or.inl ⟨h1, fun l ↦ ?_⟩)
      rw [height_update]
      by_cases hl : ((Fin.last m : Fin (m + 1)) : ℕ) < l
      · have hl' : m + 1 ≤ l := hl
        have e1 := height_of_ge s hl'
        have e2 := height_of_ge t hl'
        rw [hkl] at hg
        rw [if_pos hl]
        omega
      · have h2 := h l
        rw [if_neg hl]
        omega
    · -- an inner site
      obtain ⟨j, hj⟩ : ∃ j : Fin m, (j : ℕ) + 1 = k := by
        refine ⟨⟨k - 1, by omega⟩, ?_⟩
        change k - 1 + 1 = k
        omega
      have h1 : s j.castSucc = false := hdown j.castSucc hj
      have h2 : s j.succ = true := hup j.succ hj
      have i1 : inc (s j.castSucc) = -1 := congrArg inc h1
      have i2 : inc (s j.succ) = 1 := congrArg inc h2
      refine Or.inl ⟨j, ⟨h1, h2⟩, fun l ↦ ?_⟩
      by_cases hl : l = (j : ℕ) + 1
      · have h3 := height_left s j
        have h4 := height_flip_self j s
        rw [← hj] at hg
        rw [hl]
        omega
      · rw [height_flip_of_ne j s hl]
        exact h l

/-- The two paths are pulled apart by one word: `s` goes to `w`, and a path below `t` goes to a path
above `flip j w`. -/
theorem exists_reach {a b : ℤ} {s t : Steps m} (h : Below a s b t) (he : Even (b - a))
    (hne : ¬ (a = b ∧ s = t)) {w : Steps m} (hw : SameEnds s w) {j : Fin m}
    (hj : w j.castSucc = false ∧ w j.succ = true) :
    ∃ (a' : ℤ) (t₁ t₂ : Steps m), Below a' t₁ b t ∧ Below a (flip j w) a' t₂ ∧ Reach s t₁ w t₂ := by
  rcases exists_raise h he hne with ⟨i, hi, h1⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨a, flip i s, flip j w, h1, Below.refl _ _, reach_inner hw hi hj⟩
  · refine ⟨a, _, _, h2, below_of_le a fun x hx ↦ ?_, reach_right hw h1 hj.1⟩
    by_cases h3 : x = j.castSucc
    · rw [h3, Function.update_self]
    · by_cases h4 : x = j.succ
      · rw [h4, flip_right, hj.1] at hx
        exact absurd hx (by decide)
      · rw [flip_of_ne j w h3 h4] at hx
        rw [Function.update_of_ne h3, hx]
  · refine ⟨a + 2, _, _, h2, fun k ↦ ?_, reach_left hw h1 hj.2⟩
    have i1 : inc (w j.castSucc) = -1 := congrArg inc hj.1
    have i2 : inc (w j.succ) = 1 := congrArg inc hj.2
    have iz : inc false = -1 := rfl
    rw [height_update]
    by_cases hk : k = (j : ℕ) + 1
    · have h3 := height_left w j
      have h4 := height_flip_self j w
      have h5 : ¬ ((j.succ : Fin (m + 1)) : ℕ) < k := by
        change ¬ (j : ℕ) + 1 < k
        omega
      rw [if_neg h5, hk]
      omega
    · rw [height_flip_of_ne j w hk]
      by_cases h5 : ((j.succ : Fin (m + 1)) : ℕ) < k
      · rw [if_pos h5]
        omega
      · rw [if_neg h5]
        omega

/-! ### A bound for the length of the words -/

/-- Whatever a word of rings can do to a pair of paths is done by a word of length at most `L`. -/
def WordBound (m L : ℕ) : Prop :=
  ∀ s t s' t' : Steps m, Reach s t s' t' →
    ∃ w : List (Fin m × Bool), w.length ≤ L ∧ run w s = s' ∧ run w t = t'

theorem exists_wordBound (m : ℕ) : ∃ L : ℕ, WordBound m L := by
  classical
  have h : ∀ q : (Steps m × Steps m) × (Steps m × Steps m), ∃ n : ℕ,
      Reach q.1.1 q.1.2 q.2.1 q.2.2 → ∃ w : List (Fin m × Bool),
        w.length ≤ n ∧ run w q.1.1 = q.2.1 ∧ run w q.1.2 = q.2.2 := by
    intro q
    by_cases hq : Reach q.1.1 q.1.2 q.2.1 q.2.2
    · obtain ⟨w, h1, h2⟩ := hq
      exact ⟨w.length, fun _ ↦ ⟨w, le_rfl, h1, h2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hq⟩
  choose n hn using h
  refine ⟨univ.sup n, fun s t s' t' hr ↦ ?_⟩
  obtain ⟨w, h1, h2⟩ := hn ((s, t), (s', t')) hr
  exact ⟨w, h1.trans (Finset.le_sup (f := n) (mem_univ ((s, t), (s', t')))), h2⟩

namespace WordBound

variable {L : ℕ}

/-- Two paths in the same class are joined by a short word. -/
theorem connect (hL : WordBound m L) {s s' : Steps m} (h : SameEnds s s') :
    ∃ w : List (Fin m × Bool), w.length ≤ L ∧ run w s = s' := by
  obtain ⟨π, h1⟩ := exists_perm h
  have e1 : s ∘ π = s' := funext h1
  have h2 : ∀ u : Steps m, StarFirst u u := fun u p q a b _ _ ↦ by
    rw [a] at b
    exact absurd b (by decide)
  have h3 := reach_of_perm π (h2 s) (h2 (s ∘ π))
  rw [e1] at h3
  obtain ⟨w, h4, h5, -⟩ := hL _ _ _ _ h3
  exact ⟨w, h4, h5⟩

/-- **Connection** by a short word: a flip goes to any other flip in the same class. -/
theorem inner (hL : WordBound m L) {s w : Steps m} {i j : Fin m} (h : SameEnds s w)
    (hs : s i.castSucc = false ∧ s i.succ = true) (hw : w j.castSucc = false ∧ w j.succ = true) :
    ∃ u : List (Fin m × Bool), u.length ≤ L ∧ run u s = w ∧ run u (flip i s) = flip j w :=
  hL _ _ _ _ (reach_inner h hs hw)

/-- **Separation**, for flips in the class of the lower path. -/
theorem separate (hL : WordBound m L) {a b : ℤ} {s t : Steps m} (h : Below a s b t)
    (he : Even (b - a)) (hne : ¬ (a = b ∧ s = t)) {w : Steps m} (hw : SameEnds s w) {j : Fin m}
    (hj : w j.castSucc = false ∧ w j.succ = true) :
    ∃ u : List (Fin m × Bool), u.length ≤ L ∧ run u s = w ∧ Below a (flip j w) b (run u t) := by
  obtain ⟨a', t₁, t₂, h1, h2, h3⟩ := exists_reach h he hne hw hj
  obtain ⟨u, h4, h5, h6⟩ := hL _ _ _ _ h3
  refine ⟨u, h4, h5, h2.trans ?_⟩
  rw [← h6]
  exact below_run h1 u

/-- **Separation**, for flips in the class of the higher path. -/
theorem separate' (hL : WordBound m L) {a b : ℤ} {s t : Steps m} (h : Below a s b t)
    (he : Even (b - a)) (hne : ¬ (a = b ∧ s = t)) {w : Steps m} (hw : SameEnds t w) {j : Fin m}
    (hj : w j.castSucc = false ∧ w j.succ = true) :
    ∃ u : List (Fin m × Bool), u.length ≤ L ∧ run u t = flip j w ∧ Below a (run u s) b w := by
  have he' : Even (-a - -b) := by
    have e : -a - -b = b - a := by ring
    rw [e]
    exact he
  have hne' : ¬ (-b = -a ∧ turn t = turn s) := by
    rintro ⟨h1, h2⟩
    have h3 := congrArg turn h2
    rw [turn_turn, turn_turn] at h3
    exact hne ⟨(neg_inj.1 h1).symm, h3.symm⟩
  have hw' : SameEnds (turn t) (turn (flip j w)) := sameEnds_turn (hw.trans (sameEnds_flip j w))
  have hj' : turn (flip j w) j.castSucc = false ∧ turn (flip j w) j.succ = true := by
    constructor
    · change (!(flip j w j.castSucc)) = false
      rw [flip_left, hj.2]
      rfl
    · change (!(flip j w j.succ)) = true
      rw [flip_right, hj.1]
      rfl
  obtain ⟨u, h1, h2, h3⟩ := separate hL (below_turn h) he' hne' hw' hj'
  refine ⟨turnWord u, (length_turnWord u).trans_le h1, ?_, ?_⟩
  · have h4 := run_turnWord u (turn t)
    rw [turn_turn, h2, turn_turn] at h4
    exact h4
  · have h4 := run_turnWord u (turn s)
    rw [turn_turn] at h4
    have h5 := below_turn h3
    rw [flip_turn, flip_flip, turn_turn, neg_neg, neg_neg, ← h4] at h5
    exact h5

end WordBound

end FiniteRangeExclusion.Growth.Window
