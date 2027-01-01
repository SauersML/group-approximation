/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.List.Count
public import Mathlib.Data.Bool.Count
public import Mathlib.Data.Finset.Max
public import FiniteRangeExclusion.Order.Rings

/-!
# One word of rings that separates two ordered configurations

For `h ≤ g`, `h ≠ g`, and any flip `x⁻ < x⁺` of the window in the class of `h` (or of `g`) there is
a word of common rings that takes `h` below `x⁻` and `g` above `x⁺` ([FR], Section 3, Lemma 3).
A flip is written as `pre ++ true :: false :: post` and `pre ++ false :: true :: post`.
-/

@[expose] public section

namespace FiniteRangeExclusion

theorem below_prefix (pre : List Bool) {a a' : ℤ} {s s' : List Bool} (e : Even (a' - a))
    (ha : a ≤ a')
    (h : Below (a + (pre.map stepOf).sum) s (a' + (pre.map stepOf).sum) s') :
    Below a (pre ++ s) a' (pre ++ s') := by
  induction pre generalizing a a' with
  | nil => simpa using h
  | cons x pre ih =>
    refine below_cons.2 ⟨⟨e, ha⟩, ih ?_ (by omega) ?_⟩
    · convert e using 1; ring
    · simpa [add_assoc] using h

theorem below_shift (l : List Bool) {a a' : ℤ} (e : Even (a' - a)) (ha : a ≤ a') :
    Below a l a' l :=
  ⟨rfl, e, fun j => by simp only [ht]; omega⟩

/-- Taking away a particle raises the heights behind it. -/
theorem below_remove (a : ℤ) (pre post : List Bool) :
    Below a (pre ++ true :: post) a (pre ++ false :: post) := by
  refine below_prefix pre (by simp) le_rfl (below_cons.2 ⟨⟨by simp, le_rfl⟩, ?_⟩)
  simp only [stepOf_true, stepOf_false]
  refine below_shift post ?_ (by omega)
  have e : a + (pre.map stepOf).sum + 1 - (a + (pre.map stepOf).sum + -1) = 2 := by ring
  rw [e]; decide

/-- Adding a particle, with the left end raised by two. -/
theorem below_add (a : ℤ) (pre post : List Bool) :
    Below a (pre ++ false :: post) (a + 2) (pre ++ true :: post) := by
  have e2 : Even (a + 2 - a) := by
    have e : a + 2 - a = 2 := by ring
    rw [e]; decide
  refine below_prefix pre e2 (by omega) (below_cons.2 ⟨⟨?_, by omega⟩, ?_⟩)
  · have e : a + 2 + (pre.map stepOf).sum - (a + (pre.map stepOf).sum) = 2 := by ring
    rw [e]; decide
  simp only [stepOf_true, stepOf_false]
  have e : a + 2 + (pre.map stepOf).sum + -1 = a + (pre.map stepOf).sum + 1 := by ring
  rw [e]
  exact Below.refl _ _

theorem below_flip (a : ℤ) (pre post : List Bool) :
    Below a (pre ++ true :: false :: post) a (pre ++ false :: true :: post) := by
  refine below_prefix pre (by simp) le_rfl (below_cons.2 ⟨⟨by simp, le_rfl⟩, ?_⟩)
  simp only [stepOf_true, stepOf_false]
  have h := below_add (a + (pre.map stepOf).sum + -1) [] post
  have e : a + (pre.map stepOf).sum + -1 + 2 = a + (pre.map stepOf).sum + 1 := by ring
  rw [e] at h
  simpa using h

/-- The flipped word is below the word with the left end raised by two. -/
theorem below_flip_two (a : ℤ) (pre post : List Bool) :
    Below a (pre ++ false :: true :: post) (a + 2) (pre ++ true :: false :: post) := by
  refine (below_add a pre (true :: post)).trans ?_
  have h := below_remove (a + 2) (pre ++ [true]) post
  simpa using h

theorem perm_of_count {l l' : List Bool} (h : l.length = l'.length)
    (hc : l.count true = l'.count true) : l.Perm l' := by
  rw [List.perm_iff_count]
  intro b
  cases b
  · have h1 := List.count_true_add_count_false l
    have h2 := List.count_true_add_count_false l'
    omega
  · exact hc

/-- Rings connect any two words with the same number of particles. -/
theorem exists_word_class {l l' : List Bool} (h : l.Perm l') : ∃ ws, runL ws l = l' := by
  have key := exists_word_of_perm (A := Bool) (fun b => [b]) (fun b => [b]) (fun _ => rfl)
    (fun x y => by
      cases x <;> cases y
      · exact ⟨[], fun t => ⟨rfl, rfl⟩⟩
      · exact ⟨[(0, false)], fun t => by simp [ringL]⟩
      · exact ⟨[(0, true)], fun t => by simp [ringL]⟩
      · exact ⟨[], fun t => ⟨rfl, rfl⟩⟩) h
  obtain ⟨ws, h1, -⟩ := key
  exact ⟨ws, by simpa using h1⟩

theorem perm_insert_none {pre post pre' post' : List Bool}
    (h : (pre ++ post).Perm (pre' ++ post')) :
    (pre.map some ++ none :: post.map some).Perm (pre'.map some ++ none :: post'.map some) := by
  refine List.perm_middle.trans (List.Perm.trans ?_ List.perm_middle.symm)
  refine List.Perm.cons none ?_
  simpa using h.map some

theorem flatMap_some (e : Option Bool → List Bool) (he : ∀ b, e (some b) = [b]) (l : List Bool) :
    (l.map some).flatMap e = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [he, ih]

/-- A ring word that moves the special site: `pre`/`post` become `pre'`/`post'`. -/
theorem exists_word_special {pre post pre' post' : List Bool}
    (h : (pre ++ post).Perm (pre' ++ post')) :
    ∃ ws, runL ws (pre ++ true :: post) = pre' ++ true :: post' ∧
      runL ws (pre ++ false :: post) = pre' ++ false :: post' := by
  obtain ⟨ws, h1, h2⟩ := exists_word_of_perm oneLo oneHi
    (fun x => by cases x <;> rfl) one_swap (perm_insert_none h)
  refine ⟨ws, ?_, ?_⟩
  · simpa [List.flatMap_append, flatMap_some oneLo (fun _ => rfl), oneLo] using h1
  · simpa [List.flatMap_append, flatMap_some oneHi (fun _ => rfl), oneHi] using h2

/-- A ring word that moves the flip pair. -/
theorem exists_word_pair {pre post pre' post' : List Bool}
    (h : (pre ++ post).Perm (pre' ++ post')) :
    ∃ ws, runL ws (pre ++ true :: false :: post) = pre' ++ true :: false :: post' ∧
      runL ws (pre ++ false :: true :: post) = pre' ++ false :: true :: post' := by
  obtain ⟨ws, h1, h2⟩ := exists_word_of_perm pairLo pairHi
    (fun x => by cases x <;> rfl) pair_swap (perm_insert_none h)
  refine ⟨ws, ?_, ?_⟩
  · simpa [List.flatMap_append, flatMap_some pairLo (fun _ => rfl), pairLo] using h1
  · simpa [List.flatMap_append, flatMap_some pairHi (fun _ => rfl), pairHi] using h2

/-! ## Decompositions at a site -/

theorem ht_succ (a : ℤ) (l : List Bool) (j : ℕ) (hj : j < l.length) :
    ht a l (j + 1) = ht a l j + stepOf l[j] := by
  simp only [ht, List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem split_at (l : List Bool) (j : ℕ) (hj : j < l.length) :
    l = l.take j ++ l[j] :: l.drop (j + 1) := by
  rw [List.getElem_cons_drop hj, List.take_append_drop]

theorem ht_of_le (a : ℤ) (l : List Bool) (j : ℕ) (hj : l.length ≤ j) :
    ht a l j = ht a l l.length := by
  simp [ht, List.take_of_length_le hj]

/-- Heights of a word with one particle taken away at `pre.length`. -/
theorem ht_remove (a : ℤ) (pre post : List Bool) (j : ℕ) :
    ht a (pre ++ false :: post) j =
      ht a (pre ++ true :: post) j + if pre.length < j then 2 else 0 := by
  induction pre generalizing a j with
  | nil =>
    cases j with
    | zero => simp [ht_zero]
    | succ j => simp [ht_cons, stepOf_true, stepOf_false, ht]; ring
  | cons x pre ih =>
    cases j with
    | zero => simp [ht_zero]
    | succ j =>
      simp only [List.cons_append, ht_cons, ih, List.length_cons, Nat.add_lt_add_iff_right]

/-! ## The separating word -/

section Separate

variable {a a' : ℤ} {w w' : List Bool}

/-- Same ends: the flip pair is moved. -/
theorem separate_same (h : Below a w a w') (hne : w ≠ w')
    (hend : ht a w w.length = ht a w' w.length) (pre post : List Bool)
    (hp : (pre ++ true :: false :: post).Perm w) :
    ∃ ws, Below a (runL ws w) a (pre ++ true :: false :: post) ∧
      Below a (pre ++ false :: true :: post) a (runL ws w') := by
  have hlen := h.length
  set D := (Finset.range (w.length + 1)).filter (fun j => ht a w j < ht a w' j) with hD
  have hDne : D.Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    have heq : ∀ j ≤ w.length, ht a w j = ht a w' j := by
      intro j hj
      refine le_antisymm (h.le j) (le_of_not_gt fun hlt => ?_)
      have : j ∈ D := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hlt⟩
      simp [hc] at this
    apply hne
    refine List.ext_getElem hlen fun j h1 h2 => ?_
    have e1 := ht_succ a w j h1
    have e2 := ht_succ a w' j h2
    rw [← heq j (by omega), ← heq (j + 1) (by omega), e1] at e2
    have : stepOf w[j] = stepOf w'[j] := by omega
    revert this
    cases w[j] <;> cases w'[j] <;> simp [stepOf]
  obtain ⟨j, hjD, hmin⟩ := D.exists_min_image (fun j => ht a w j) hDne
  obtain ⟨hjr, hjlt⟩ := Finset.mem_filter.1 hjD
  rw [Finset.mem_range] at hjr
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp [ht_zero] at hjlt
  have hjn : j ≠ w.length := by
    rintro rfl
    omega
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hi : i < w.length := by omega
  have hi1 : i + 1 < w.length := by omega
  have gap : ht a w (i + 1) + 2 ≤ ht a w' (i + 1) := by
    obtain ⟨k, hk⟩ := even_ht_sub hlen h.even (i + 1)
    omega
  have s1 : w[i] = true := by
    by_contra hc
    rw [Bool.not_eq_true] at hc
    have e1 := ht_succ a w i hi
    have e2 := ht_succ a w' i (by omega)
    rw [hc, stepOf_false] at e1
    have : stepOf w'[i] ≤ 1 := by cases w'[i] <;> decide
    have hiD : i ∈ D := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩
    have : ht a w (i + 1) ≤ ht a w i := hmin i hiD
    omega
  have s2 : w[i + 1] = false := by
    by_contra hc
    rw [Bool.not_eq_false] at hc
    have e1 := ht_succ a w (i + 1) hi1
    have e2 := ht_succ a w' (i + 1) (by omega)
    rw [hc, stepOf_true] at e1
    have : -1 ≤ stepOf w'[i + 1] := by cases w'[i + 1] <;> decide
    have hiD : i + 1 + 1 ∈ D := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩
    have : ht a w (i + 1) ≤ ht a w (i + 1 + 1) := hmin _ hiD
    omega
  set p := w.take i with hpdef
  set q := w.drop (i + 1 + 1) with hqdef
  have hw : w = p ++ true :: false :: q := by
    have e1 := split_at w i hi
    have e2 : w.drop (i + 1) = false :: q := by
      rw [← s2]; exact (List.getElem_cons_drop hi1).symm
    rw [s1, e2] at e1
    exact e1
  have hplen : p.length = i := by rw [hpdef, List.length_take]; omega
  have hflip : Below a (p ++ false :: true :: q) a w' := by
    refine ⟨?_, by simp, fun k => ?_⟩
    · rw [← hlen]; conv_rhs => rw [hw]
      simp
    · have key : ht a (p ++ false :: true :: q) k =
          ht a w k + if k = i + 1 then 2 else 0 := by
        have e1 := ht_remove a p (false :: q) k
        have e2 := ht_remove a (p ++ [false]) q k
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
          List.length_cons, List.length_nil] at e2
        rw [← hw] at e1
        rw [e1] at e2
        rw [hplen] at e2
        split_ifs at e2 ⊢ <;> omega
      rw [key]
      split_ifs with hk
      · rw [hk]; exact gap
      · simpa using h.le k
  have hpq : (p ++ q).Perm (pre ++ post) := by
    have h1 : (pre ++ true :: false :: post).Perm (p ++ true :: false :: q) := hw ▸ hp
    have h2 : (true :: false :: (pre ++ post)).Perm (true :: false :: (p ++ q)) := by
      have m : ∀ u v : List Bool,
          (u ++ true :: false :: v).Perm (true :: false :: (u ++ v)) := fun u v =>
        List.perm_middle.trans (List.Perm.cons _ List.perm_middle)
      exact (m pre post).symm.trans (h1.trans (m p q))
    exact h2.cons_inv.cons_inv.symm
  obtain ⟨ws, h1, h2⟩ := exists_word_pair hpq
  refine ⟨ws, ?_, ?_⟩
  · rw [hw, h1]; exact Below.refl _ _
  · rw [← h2]; exact hflip.run ws

/-- The right ends differ and no height agrees. -/
theorem below_plus_two (h : Below a w a' w') (hn : ∀ j, ht a w j ≠ ht a' w' j) :
    Below (a + 2) w a' w' := by
  have key : ∀ j, ht a w j + 2 ≤ ht a' w' j := by
    intro j
    obtain ⟨k, hk⟩ := even_ht_sub h.length h.even j
    have := h.le j
    have := hn j
    omega
  have shift : ∀ j, ht (a + 2) w j = ht a w j + 2 := fun j => by simp only [ht]; ring
  refine ⟨h.length, ?_, fun j => by rw [shift]; exact key j⟩
  have e : a' - (a + 2) = (a' - a) - 2 := by ring
  rw [e]; exact h.even.sub (by decide)

/-- A common ring word commutes with raising the left end. -/
theorem below_two (a : ℤ) (l : List Bool) : Below a l (a + 2) l := by
  refine below_shift l ?_ (by omega)
  have e : a + 2 - a = 2 := by ring
  rw [e]; decide

/-- **The separating word**, for a flip in the class of the lower configuration. -/
theorem separate_low (h : Below a w a' w') (hne : a ≠ a' ∨ w ≠ w') (pre post : List Bool)
    (hp : (pre ++ true :: false :: post).Perm w) :
    ∃ ws, Below a (runL ws w) a (pre ++ true :: false :: post) ∧
      Below a (pre ++ false :: true :: post) a' (runL ws w') := by
  have hlen := h.length
  rcases lt_or_eq_of_le (h.le w.length) with hr | hr
  · set E := (Finset.range (w.length + 1)).filter (fun j => ht a w j = ht a' w' j) with hE
    by_cases hEne : E.Nonempty
    · set j := E.max' hEne with hj
      obtain ⟨hjr, hjeq⟩ := Finset.mem_filter.1 (E.max'_mem hEne)
      rw [← hj, Finset.mem_range] at hjr
      rw [← hj] at hjeq
      have hjn : j < w.length := by
        rcases Nat.lt_or_ge j w.length with c | c
        · exact c
        · have : j = w.length := by omega
          rw [this] at hjeq; omega
      have after : ∀ k, j < k → ht a w k + 2 ≤ ht a' w' k := by
        intro k hk
        have hne' : ht a w k ≠ ht a' w' k := by
          rcases Nat.lt_or_ge w.length k with c | c
          · rw [ht_of_le a w k c.le, ht_of_le a' w' k (hlen ▸ c.le), ← hlen]; omega
          · intro heq
            have : k ∈ E := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), heq⟩
            have := E.le_max' k this
            omega
        obtain ⟨t, ht'⟩ := even_ht_sub hlen h.even k
        have := h.le k
        omega
      have s : w[j] = true := by
        by_contra hc
        rw [Bool.not_eq_true] at hc
        have e1 := ht_succ a w j hjn
        have e2 := ht_succ a' w' j (by omega)
        rw [hc, stepOf_false] at e1
        have : stepOf w'[j] ≤ 1 := by cases w'[j] <;> decide
        have := after (j + 1) (by omega)
        omega
      set p := w.take j with hpdef
      set q := w.drop (j + 1) with hqdef
      have hplen : p.length = j := by rw [hpdef, List.length_take]; omega
      have hw : w = p ++ true :: q := by rw [← s]; exact split_at w j hjn
      have hmid : Below a (p ++ false :: q) a' w' := by
        refine ⟨?_, h.even, fun k => ?_⟩
        · rw [← hlen]; conv_rhs => rw [hw]
          simp
        · rw [ht_remove, ← hw, hplen]
          split_ifs with c
          · exact after k c
          · simpa using h.le k
      have hpq : (p ++ q).Perm (pre ++ false :: post) := by
        have h1 : (pre ++ true :: false :: post).Perm (p ++ true :: q) := hw ▸ hp
        have h2 : (true :: (pre ++ false :: post)).Perm (true :: (p ++ q)) := by
          have m1 : (pre ++ true :: false :: post).Perm (true :: (pre ++ false :: post)) :=
            List.perm_middle
          exact m1.symm.trans (h1.trans List.perm_middle)
        exact h2.cons_inv.symm
      obtain ⟨ws, h1, h2⟩ := exists_word_special hpq
      refine ⟨ws, ?_, ?_⟩
      · rw [hw, h1]; exact Below.refl _ _
      · have h3 := hmid.run ws
        rw [h2] at h3
        refine Below.trans ?_ h3
        have := below_remove a (pre ++ [false]) post
        simpa using this
    · have h2 := below_plus_two h (fun j heq => by
        rcases Nat.lt_or_ge w.length j with c | c
        · rw [ht_of_le a w j c.le, ht_of_le a' w' j (hlen ▸ c.le), ← hlen] at heq; omega
        · exact hEne ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), heq⟩⟩)
      obtain ⟨ws, h1⟩ := exists_word_class hp.symm
      refine ⟨ws, ?_, ?_⟩
      · rw [h1]; exact Below.refl _ _
      · have h3 := h2.run ws
        rw [h1] at h3
        exact (below_flip_two a pre post).trans h3
  · rcases eq_or_lt_of_le (show a ≤ a' by simpa [ht_zero] using h.le 0) with ha | ha
    · subst ha
      have hne' : w ≠ w' := hne.resolve_left (by simp)
      exact separate_same h hne' hr pre post hp
    · set E := (Finset.range (w.length + 1)).filter (fun j => ht a w j = ht a' w' j) with hE
      have hEne : E.Nonempty :=
        ⟨w.length, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hr⟩⟩
      set j := E.min' hEne with hj
      obtain ⟨hjr, hjeq⟩ := Finset.mem_filter.1 (E.min'_mem hEne)
      rw [← hj, Finset.mem_range] at hjr
      rw [← hj] at hjeq
      have before : ∀ k, k < j → ht a w k + 2 ≤ ht a' w' k := by
        intro k hk
        have hne' : ht a w k ≠ ht a' w' k := by
          intro heq
          have : k ∈ E := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), heq⟩
          have := E.min'_le k this
          omega
        obtain ⟨t, ht'⟩ := even_ht_sub hlen h.even k
        have := h.le k
        omega
      have hj0 : j ≠ 0 := by
        intro c
        rw [c] at hjeq
        simp [ht_zero] at hjeq
        omega
      obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hin : i < w.length := by omega
      have s : w[i] = false := by
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have e1 := ht_succ a w i hin
        have e2 := ht_succ a' w' i (by omega)
        rw [hc, stepOf_true] at e1
        have : -1 ≤ stepOf w'[i] := by cases w'[i] <;> decide
        have := before i (by omega)
        rw [hi] at hjeq
        omega
      set p := w.take i with hpdef
      set q := w.drop (i + 1) with hqdef
      have hplen : p.length = i := by rw [hpdef, List.length_take]; omega
      have hw : w = p ++ false :: q := by rw [← s]; exact split_at w i hin
      have haa : a + 2 ≤ a' := by
        obtain ⟨t, ht'⟩ := h.even
        omega
      have hmid : Below (a + 2) (p ++ true :: q) a' w' := by
        have hv : ∀ k, ht (a + 2) (p ++ true :: q) k =
            ht a w k + if i < k then 0 else 2 := by
          intro k
          have e1 := ht_remove a p q k
          rw [← hw, hplen] at e1
          have e2 : ht (a + 2) (p ++ true :: q) k = ht a (p ++ true :: q) k + 2 := by
            simp only [ht]; ring
          rw [e2]
          split_ifs at e1 ⊢ <;> omega
        refine ⟨?_, ?_, fun k => ?_⟩
        · rw [← hlen]; conv_rhs => rw [hw]
          simp
        · have e : a' - (a + 2) = (a' - a) - 2 := by ring
          rw [e]; exact h.even.sub (by decide)
        · rw [hv]
          split_ifs with c
          · simpa using h.le k
          · exact before k (by omega)
      have hpq : (p ++ q).Perm ((pre ++ [true]) ++ post) := by
        have h1 : (pre ++ true :: false :: post).Perm (p ++ false :: q) := hw ▸ hp
        have h2 : (false :: (pre ++ true :: post)).Perm (false :: (p ++ q)) := by
          have m1 : (pre ++ true :: false :: post).Perm (false :: (pre ++ true :: post)) := by
            have := List.perm_middle (a := false) (l₁ := pre ++ [true]) (l₂ := post)
            simpa using this
          exact m1.symm.trans (h1.trans List.perm_middle)
        simpa using h2.cons_inv.symm
      obtain ⟨ws, h1, h2⟩ := exists_word_special hpq
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 h2
      refine ⟨ws, ?_, ?_⟩
      · rw [hw, h2]; exact Below.refl _ _
      · have h3 := hmid.run ws
        rw [h1] at h3
        exact (below_add a pre (true :: post)).trans h3

end Separate

/-! ## The mirror image: exchange particles and empty places -/

theorem ht_not (a : ℤ) (l : List Bool) (j : ℕ) : ht (-a) (l.map (!·)) j = -ht a l j := by
  induction l generalizing a j with
  | nil => simp [ht]
  | cons x l ih =>
    cases j with
    | zero => simp [ht_zero]
    | succ j =>
      rw [List.map_cons, ht_cons, ht_cons]
      have : -a + stepOf (!x) = -(a + stepOf x) := by
        cases x <;> simp [stepOf_true, stepOf_false] <;> ring
      rw [this, ih]

theorem Below.mirror {a a' : ℤ} {l l' : List Bool} (h : Below a l a' l') :
    Below (-a') (l'.map (!·)) (-a) (l.map (!·)) := by
  refine ⟨by simp [h.length], ?_, fun j => ?_⟩
  · have e : -a - -a' = a' - a := by ring
    rw [e]; exact h.even
  · rw [ht_not, ht_not]
    exact neg_le_neg (h.le j)

theorem map_not_not (l : List Bool) : (l.map (!·)).map (!·) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem ringL_not (b : Bool) (i : ℕ) (l : List Bool) :
    ringL b i (l.map (!·)) = (ringL (!b) i l).map (!·) := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] => rfl
    | [_] => rfl
    | x :: y :: t => cases b <;> cases x <;> cases y <;> simp [ringL]
  | succ i ih =>
    match l with
    | [] => rfl
    | x :: t => simp [ringL, ih]

theorem runL_not (ws : List (ℕ × Bool)) (l : List Bool) :
    runL ws (l.map (!·)) = (runL (ws.map fun r => (r.1, !r.2)) l).map (!·) := by
  induction ws generalizing l with
  | nil => rfl
  | cons r ws ih => rw [runL_cons, ringL_not, ih]; rfl

/-- **The separating word**, for a flip in the class of the upper configuration. -/
theorem separate_high {a a' : ℤ} {w w' : List Bool} (h : Below a w a' w')
    (hne : a ≠ a' ∨ w ≠ w') (pre post : List Bool)
    (hp : (pre ++ true :: false :: post).Perm w') :
    ∃ ws, Below a (runL ws w) a' (pre ++ true :: false :: post) ∧
      Below a' (pre ++ false :: true :: post) a' (runL ws w') := by
  have hne' : -a' ≠ -a ∨ w'.map (!·) ≠ w.map (!·) := by
    rcases hne with c | c
    · exact Or.inl fun e => c (neg_injective e).symm
    · refine Or.inr fun e => c ?_
      have := congrArg (List.map (!·)) e
      rw [map_not_not, map_not_not] at this
      exact this.symm
  have hp' : (pre.map (!·) ++ true :: false :: post.map (!·)).Perm (w'.map (!·)) := by
    have h1 : (pre ++ false :: true :: post).Perm w' :=
      (List.Perm.append_left pre (List.Perm.swap _ _ _)).trans hp
    simpa using h1.map (!·)
  obtain ⟨ws, h1, h2⟩ := separate_low h.mirror hne' _ _ hp'
  refine ⟨ws.map fun r => (r.1, !r.2), ?_, ?_⟩
  · have := h2.mirror
    rw [runL_not, map_not_not] at this
    have e : ((fun x : Bool => !x) ∘ fun x => !x) = id := by funext x; simp
    simpa [e] using this
  · have := h1.mirror
    rw [runL_not, map_not_not] at this
    have e : ((fun x : Bool => !x) ∘ fun x => !x) = id := by funext x; simp
    simpa [e] using this

end FiniteRangeExclusion
