/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeftOrderableLaw.Moving
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Order.Monotone.Basic

/-!
# A word walks along a row of intervals

Let `s 0 < c 0 < s 1 < c 1 < s 2 < …` be points of a totally ordered set on which a group acts, and
let `y 0` and `y 1` be two elements of the group.  Each number `m` has a colour `b m`, which is `0`
or `1`, and the colours alternate.  Suppose that

* `y (b m)` fixes `s m`, and so it maps the interval between `s m` and `s (m + 2)` to itself;
* `y (b m)` moves `[c m, c (m + 1)]`, which lies in this interval, off itself, for all `m < M`.

This is a `Row`.  Apply the letters of a reduced word in `y 0` and `y 1` to a point one after the
other.  A letter of colour `b m` moves a point of `[c m, c (m + 1)]` out of it, to the left into
`[c (m - 1), c m]` or to the right into `[c (m + 1), c (m + 2)]`.  The same letter again moves it
further in the same direction, but not over `s m` or `s (m + 2)`.  A letter of the other colour
finds the point in an interval that it moves.  So a word of `n` letters makes a walk of at most `n`
steps, and at the end the point is none of the points `s k` (`Row.lift_ne_one`).

This is a form of ping-pong for words of bounded length.  It needs no powers of the two elements.
-/

@[expose] public section

set_option autoImplicit false

namespace LeftOrderableLaw

variable {K X : Type*} [Group K] [MulAction K X] [LinearOrder X]

/-- The value of a letter: `(i, true)` stands for `y i`, and `(i, false)` for its inverse. -/
def letter (y : Fin 2 → K) (l : Fin 2 × Bool) : K := cond l.2 (y l.1) (y l.1)⁻¹

omit [LinearOrder X] in
theorem letter_smul_eq {y : Fin 2 → K} {l : Fin 2 × Bool} {x : X} (h : y l.1 • x = x) :
    letter y l • x = x := by
  obtain ⟨i, e⟩ := l
  cases e
  · exact inv_smul_eq_iff.mpr h.symm
  · exact h

theorem moves_letter (hm : Monotonic K X) {y : Fin 2 → K} {l : Fin 2 × Bool} {u v : X}
    (h : Moves (y l.1) u v) : Moves (letter y l) u v := by
  obtain ⟨i, e⟩ := l
  cases e
  · exact h.inv hm
  · exact h

/-- A row of intervals for the elements `y 0` and `y 1`; see the beginning of the file. -/
structure Row (y : Fin 2 → K) (b : ℕ → Fin 2) (s c : ℕ → X) (M : ℕ) : Prop where
  /-- The point `s m` lies below `c m`. -/
  lt_c : ∀ m, s m < c m
  /-- The point `c m` lies below `s (m + 1)`. -/
  c_lt : ∀ m, c m < s (m + 1)
  /-- The colours alternate. -/
  alt : ∀ m, b (m + 1) ≠ b m
  /-- The element of the colour of `m` fixes `s m`. -/
  fix : ∀ m, y (b m) • s m = s m
  /-- The element of the colour of `m` moves `[c m, c (m + 1)]` off itself. -/
  move : ∀ m < M, Moves (y (b m)) (c m) (c (m + 1))

/-- The point `x` lies between `s m` and `s (m + 2)`, outside `[c m, c (m + 1)]`, on the side to
which the letter `l` moves this interval. -/
def At (y : Fin 2 → K) (b : ℕ → Fin 2) (s c : ℕ → X) (l : Fin 2 × Bool) (x : X) (m : ℕ) : Prop :=
  b m = l.1 ∧ s m < x ∧ x < s (m + 2) ∧
    ((letter y l • c (m + 1) < c m ∧ x < c m) ∨ (c (m + 1) < letter y l • c m ∧ c (m + 1) < x))

/-- There are only two colours. -/
theorem eq_of_ne_of_ne {i j k : Fin 2} (h : i ≠ k) (h' : j ≠ k) : i = j := by
  have h1 : (i : ℕ) ≠ k := fun e ↦ h (Fin.ext e)
  have h2 : (j : ℕ) ≠ k := fun e ↦ h' (Fin.ext e)
  have h3 := i.isLt
  have h4 := j.isLt
  have h5 := k.isLt
  exact Fin.ext (by omega)

namespace Row

variable {y : Fin 2 → K} {b : ℕ → Fin 2} {s c : ℕ → X} {M : ℕ}

theorem colour (hr : Row y b s c M) (m : ℕ) : b (m + 2) = b m :=
  eq_of_ne_of_ne (hr.alt (m + 1)) (hr.alt m).symm

theorem c_lt_c (hr : Row y b s c M) (m : ℕ) : c m < c (m + 1) :=
  (hr.c_lt m).trans (hr.lt_c (m + 1))

theorem strictMono (hr : Row y b s c M) : StrictMono s :=
  strictMono_nat_of_lt_succ fun m ↦ (hr.lt_c m).trans (hr.c_lt m)

theorem letter_fix (hr : Row y b s c M) {l : Fin 2 × Bool} {m : ℕ} (hb : b m = l.1) :
    letter y l • s m = s m := by
  refine letter_smul_eq ?_
  rw [← hb]
  exact hr.fix m

theorem letter_fix' (hr : Row y b s c M) {l : Fin 2 × Bool} {m : ℕ} (hb : b m = l.1) :
    letter y l • s (m + 2) = s (m + 2) :=
  hr.letter_fix ((hr.colour m).trans hb)

/-- A letter moves a point out of the interval of its colour. -/
theorem enter (hm : Monotonic K X) (hr : Row y b s c M) {l : Fin 2 × Bool} {x : X} {m : ℕ}
    (hM : m < M) (hb : b m = l.1) (h1 : c m ≤ x) (h2 : x ≤ c (m + 1)) :
    At y b s c l (letter y l • x) m := by
  have hmove : Moves (letter y l) (c m) (c (m + 1)) := by
    have h := hr.move m hM
    rw [hb] at h
    exact moves_letter hm h
  refine ⟨hb, ?_, ?_, ?_⟩
  · have h := (hm.lt_iff (letter y l)).mpr ((hr.lt_c m).trans_le h1)
    rwa [hr.letter_fix hb] at h
  · have h3 : x < s (m + 2) := h2.trans_lt (hr.c_lt (m + 1))
    have h := (hm.lt_iff (letter y l)).mpr h3
    rwa [hr.letter_fix' hb] at h
  · rcases hmove with h | h
    · exact Or.inl ⟨h, (hm _ _ _ h2).trans_lt h⟩
    · exact Or.inr ⟨h, h.trans_le (hm _ _ _ h1)⟩

/-- The same letter again moves the point further in the same direction. -/
theorem again (hm : Monotonic K X) (hr : Row y b s c M) {l : Fin 2 × Bool} {x : X} {m : ℕ}
    (h : At y b s c l x m) : At y b s c l (letter y l • x) m := by
  obtain ⟨hb, h1, h2, h3⟩ := h
  have hc := hm (letter y l) _ _ (hr.c_lt_c m).le
  refine ⟨hb, ?_, ?_, ?_⟩
  · have h := (hm.lt_iff (letter y l)).mpr h1
    rwa [hr.letter_fix hb] at h
  · have h := (hm.lt_iff (letter y l)).mpr h2
    rwa [hr.letter_fix' hb] at h
  · rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact Or.inl ⟨h4, (((hm.lt_iff _).mpr h5).trans_le hc).trans h4⟩
    · exact Or.inr ⟨h4, (h4.trans_le hc).trans ((hm.lt_iff _).mpr h5)⟩

/-- A letter of the other colour takes the point to a neighbouring place. -/
theorem turn (hm : Monotonic K X) (hr : Row y b s c M) {l l' : Fin 2 × Bool} {x : X} {m : ℕ}
    (h : At y b s c l x (m + 1)) (hl : l'.1 ≠ l.1) (hM : m + 2 < M) :
    At y b s c l' (letter y l' • x) m ∨ At y b s c l' (letter y l' • x) (m + 2) := by
  obtain ⟨hb, h1, h2, h3⟩ := h
  have hb' : b m = l'.1 := by
    refine eq_of_ne_of_ne (k := l.1) ?_ hl
    rw [← hb]
    exact (hr.alt m).symm
  rcases h3 with ⟨-, h5⟩ | ⟨-, h5⟩
  · exact Or.inl (hr.enter hm (by omega) hb' ((hr.c_lt m).trans h1).le h5.le)
  · exact Or.inr (hr.enter hm hM ((hr.colour m).trans hb') h5.le (h2.trans (hr.lt_c (m + 3))).le)

/-- After a letter the point is none of the points `s k`. -/
theorem ne (hr : Row y b s c M) {l : Fin 2 × Bool} {x : X} {m : ℕ} (h : At y b s c l x m) (k : ℕ) :
    x ≠ s k := by
  obtain ⟨-, h1, h2, h3⟩ := h
  rintro rfl
  have h4 : m < k := hr.strictMono.lt_iff_lt.mp h1
  have h5 : k < m + 2 := hr.strictMono.lt_iff_lt.mp h2
  obtain rfl : k = m + 1 := by omega
  rcases h3 with ⟨-, h6⟩ | ⟨-, h6⟩
  · exact lt_asymm h6 (hr.c_lt m)
  · exact lt_asymm h6 (hr.lt_c (m + 1))

/-- **The walk.**  The first letter that is applied has a colour `i`.  Start at a point `s (k + 1)`
with `b k = i`.  After the whole word the point is at a place whose distance from `k` is at most the
number of the other letters. -/
theorem walk (hm : Monotonic K X) (hr : Row y b s c M) (L : List (Fin 2 × Bool)) :
    ∀ l : Fin 2 × Bool, FreeGroup.IsReduced (l :: L) → ∃ i : Fin 2, ∀ k, b k = i → L.length ≤ k →
      k + L.length < M → ∃ m, k ≤ m + L.length ∧ m ≤ k + L.length ∧
        At y b s c l (((l :: L).map (letter y)).prod • s (k + 1)) m := by
  induction L with
  | nil =>
    refine fun l _ ↦ ⟨l.1, fun k hk _ hM ↦ ⟨k, by simp, by simp, ?_⟩⟩
    rw [List.map_singleton, List.prod_singleton]
    have hM' : k < M := by simpa using hM
    exact hr.enter hm hM' hk (hr.c_lt k).le (hr.lt_c (k + 1)).le
  | cons l' L ih =>
    intro l hL
    obtain ⟨h1, h2⟩ := FreeGroup.isReduced_cons_cons.mp hL
    obtain ⟨i, hi⟩ := ih l' h2
    refine ⟨i, fun k hk hk1 hk2 ↦ ?_⟩
    rw [List.length_cons] at hk1 hk2 ⊢
    obtain ⟨m, h3, h4, h5⟩ := hi k hk (by omega) (by omega)
    rw [List.map_cons, List.prod_cons, mul_smul]
    by_cases h6 : l.1 = l'.1
    · have h7 : l = l' := Prod.ext h6 (h1 h6)
      refine ⟨m, by omega, by omega, ?_⟩
      rw [h7]
      exact hr.again hm h5
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rcases hr.turn hm h5 h6 (by omega) with h7 | h7
      · exact ⟨m', by omega, by omega, h7⟩
      · exact ⟨m' + 2, by omega, by omega, h7⟩

/-- **Words of bounded length.**  A nontrivial element of the free group with at most `n` letters is
not trivial at `y 0`, `y 1` if the row is long enough. -/
theorem lift_ne_one (hm : Monotonic K X) (hr : Row y b s c M) {n : ℕ} (hM : 2 * n + 2 ≤ M)
    {w : FreeGroup (Fin 2)} (hw : w ≠ 1) (hn : w.toWord.length ≤ n) : FreeGroup.lift y w ≠ 1 := by
  intro h
  obtain ⟨l, L, hL⟩ : ∃ l L, w.toWord = l :: L :=
    List.exists_cons_of_ne_nil fun h0 ↦ hw (FreeGroup.toWord_eq_nil_iff.mp h0)
  have hred : FreeGroup.IsReduced (l :: L) := by
    rw [← hL]
    exact FreeGroup.isReduced_toWord
  rw [hL, List.length_cons] at hn
  have hprod : ((l :: L).map (letter y)).prod = 1 := by
    have h1 : FreeGroup.lift y (FreeGroup.mk w.toWord) = 1 := by
      rw [FreeGroup.mk_toWord]
      exact h
    rw [FreeGroup.lift_mk, hL] at h1
    exact h1
  obtain ⟨i, hi⟩ := hr.walk hm L l hred
  obtain ⟨k, hk, hk1, hk2⟩ : ∃ k, b k = i ∧ n ≤ k ∧ k ≤ n + 1 := by
    by_cases h1 : b n = i
    · exact ⟨n, h1, le_rfl, Nat.le_succ n⟩
    · exact ⟨n + 1, eq_of_ne_of_ne (hr.alt n) (Ne.symm h1), Nat.le_succ n, le_rfl⟩
  obtain ⟨m, -, -, h2⟩ := hi k hk (by omega) (by omega)
  rw [hprod, one_smul] at h2
  exact hr.ne h2 (k + 1) rfl

end Row

end LeftOrderableLaw
