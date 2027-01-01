/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Words.Statement
public import FiniteRangeExclusion.Growth.Words.Steps
public import Mathlib.Data.ZMod.Basic

/-!
# From sequences to profiles

A window of `m` sites in `V`, with its two neighbours, is read as a sequence of `m + 2` heights
(`seq`). A single ring at a site of the window acts on the profile as `act` acts on the sequence
(`seq_singleRing`); this is the only place where one needs that the `m + 2` sites are different. So a
word found for sequences gives a word for profiles.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Words

/-- On the line every window fits. -/
theorem fits_int (m : ℕ) : Fits ℤ m :=
  fun _ _ _ _ h => Int.ofNat.inj h

/-- On the ring of `N` sites a window of `m` sites fits if `m + 2 ≤ N`. -/
theorem fits_zmod {N m : ℕ} (h : m + 2 ≤ N) : Fits (ZMod N) m := by
  intro i j hi hj hij
  have h1 := (ZMod.natCast_eq_natCast_iff' i j N).1 hij
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1

section Sites

variable {V : Type*} [AddCommGroupWithOne V]

/-- The heights of `h` at `x, x + 1, x + 2, ...`. -/
def seq (x : V) (h : V → ℤ) (i : ℕ) : ℤ :=
  h (x + (i : V))

theorem seq_zero (x : V) (h : V → ℤ) : seq x h 0 = h x := by
  rw [seq, Nat.cast_zero, add_zero]

theorem site_pred (x : V) (k : ℕ) : x + ((k + 1 : ℕ) : V) - 1 = x + (k : V) := by
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]

theorem site_succ (x : V) (k : ℕ) : x + (k : V) + 1 = x + ((k + 1 : ℕ) : V) := by
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc]

theorem site_inj {m : ℕ} (hV : Fits V m) (x : V) {i j : ℕ} (hi : i ≤ m + 1) (hj : j ≤ m + 1)
    (h : x + (i : V) = x + (j : V)) : i = j :=
  hV i j hi hj (add_left_cancel h)

/-- A path has steps `±1` on every closed window. -/
theorem IsPath.pathOn {h : V → ℤ} (hh : IsPath h) (x : V) (m : ℕ) : PathOn x m h := by
  intro i _
  have h1 := hh (x + (i : V))
  rwa [site_succ] at h1

/-- The list of the steps on the closed window. -/
theorem PathOn.exists_steps {x : V} {m : ℕ} {h : V → ℤ} (hh : PathOn x m h) :
    ∃ l : List Bool, l.length = m + 1 ∧ HasSteps (seq x h) 0 l :=
  exists_hasSteps (m + 1) 0 fun i _ hi => hh i (by omega)

end Sites

section Rings

variable {V : Type*} [AddCommGroupWithOne V] [DecidableEq V]

theorem mem_window {x : V} {m : ℕ} {z : V} :
    z ∈ window x m ↔ ∃ k : ℕ, k < m ∧ z = x + ((k + 1 : ℕ) : V) := by
  constructor
  · intro h
    obtain ⟨k, hk, e⟩ := Finset.mem_image.1 h
    exact ⟨k, Finset.mem_range.1 hk, e.symm⟩
  · rintro ⟨k, hk, e⟩
    exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, e.symm⟩

/-- The two ends of the closed window are outside the window. -/
theorem not_mem_window {m : ℕ} (hV : Fits V m) (x : V) {i : ℕ} (hi : i = 0 ∨ i = m + 1) :
    x + (i : V) ∉ window x m := by
  intro h
  obtain ⟨k, hk, e⟩ := mem_window.1 h
  have h1 := site_inj hV x (by omega) (by omega) e
  omega

theorem left_not_mem_window {m : ℕ} (hV : Fits V m) (x : V) : x ∉ window x m := by
  have h := not_mem_window hV x (i := 0) (Or.inl rfl)
  rwa [Nat.cast_zero, add_zero] at h

/-- The ring at the site that belongs to a ring for sequences. -/
def embed (x : V) (r : ℕ × Bool) : V × Bool :=
  (x + ((r.1 + 1 : ℕ) : V), r.2)

/-- A ring at a site of the window acts on the closed window as it acts on sequences. -/
theorem seq_singleRing {x : V} {m : ℕ} (hV : Fits V m) {r : ℕ × Bool} (hr : r.1 < m) {f : V → ℤ}
    {s : ℕ → ℤ} (h : ∀ i, i ≤ m + 1 → seq x f i = s i) :
    ∀ i, i ≤ m + 1 → seq x (singleRing (embed x r) f) i = act r s i := by
  obtain ⟨k, b⟩ := r
  replace hr : k < m := hr
  intro i hi
  have e0 : f (x + ((k + 1 : ℕ) : V) - 1) = s k := by
    rw [site_pred]
    exact h k (by omega)
  have e1 : f (x + ((k + 1 : ℕ) : V)) = s (k + 1) := h (k + 1) (by omega)
  have e2 : f (x + ((k + 1 : ℕ) : V) + 1) = s (k + 1 + 1) := by
    rw [site_succ]
    exact h (k + 1 + 1) (by omega)
  have hsite : i ≠ k + 1 → x + (i : V) ≠ x + ((k + 1 : ℕ) : V) :=
    fun hik e => hik (site_inj hV x hi (by omega) e)
  cases b
  · change downRing (x + ((k + 1 : ℕ) : V)) f (x + (i : V)) = act (k, false) s i
    rw [act_false, downRing]
    by_cases hmax : IsMaxAt f (x + ((k + 1 : ℕ) : V))
    · have hmax' : s k = s (k + 1) - 1 ∧ s (k + 1 + 1) = s (k + 1) - 1 := by
        have h1 := hmax.1
        have h2 := hmax.2
        rw [e0, e1] at h1
        rw [e2, e1] at h2
        exact ⟨h1, h2⟩
      rw [if_pos hmax]
      by_cases hik : i = k + 1
      · subst hik
        rw [Function.update_self, if_pos ⟨rfl, hmax'⟩, e1]
      · rw [Function.update_of_ne (hsite hik), if_neg fun e => hik e.1]
        exact h i hi
    · have hmax' : ¬(i = k + 1 ∧ s k = s (k + 1) - 1 ∧ s (k + 1 + 1) = s (k + 1) - 1) := by
        rintro ⟨-, h1, h2⟩
        rw [← e0, ← e1] at h1
        rw [← e2, ← e1] at h2
        exact hmax ⟨h1, h2⟩
      rw [if_neg hmax, if_neg hmax']
      exact h i hi
  · change upRing (x + ((k + 1 : ℕ) : V)) f (x + (i : V)) = act (k, true) s i
    rw [act_true, upRing]
    by_cases hmin : IsMinAt f (x + ((k + 1 : ℕ) : V))
    · have hmin' : s k = s (k + 1) + 1 ∧ s (k + 1 + 1) = s (k + 1) + 1 := by
        have h1 := hmin.1
        have h2 := hmin.2
        rw [e0, e1] at h1
        rw [e2, e1] at h2
        exact ⟨h1, h2⟩
      rw [if_pos hmin]
      by_cases hik : i = k + 1
      · subst hik
        rw [Function.update_self, if_pos ⟨rfl, hmin'⟩, e1]
      · rw [Function.update_of_ne (hsite hik), if_neg fun e => hik e.1]
        exact h i hi
    · have hmin' : ¬(i = k + 1 ∧ s k = s (k + 1) + 1 ∧ s (k + 1 + 1) = s (k + 1) + 1) := by
        rintro ⟨-, h1, h2⟩
        rw [← e0, ← e1] at h1
        rw [← e2, ← e1] at h2
        exact hmin ⟨h1, h2⟩
      rw [if_neg hmin, if_neg hmin']
      exact h i hi

/-- The word of rings at sites that belongs to a word for sequences. -/
def embedWord (x : V) (w : List (ℕ × Bool)) : List (V × Bool) :=
  w.map (embed x)

theorem seq_runWord {x : V} {m : ℕ} (hV : Fits V m) (w : List (ℕ × Bool)) :
    (∀ r ∈ w, r.1 < m) → ∀ (f : V → ℤ) (s : ℕ → ℤ), (∀ i, i ≤ m + 1 → seq x f i = s i) →
    ∀ i, i ≤ m + 1 → seq x (runWord (embedWord x w) f) i = runSeq w s i := by
  induction w with
  | nil => exact fun _ _ _ h => h
  | cons r w ih =>
    intro hw f s h
    have h1 := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq)) _ _
      (seq_singleRing hV (hw r (by simp)) h)
    exact h1

theorem embedWord_mem {x : V} {m : ℕ} {w : List (ℕ × Bool)} (hw : ∀ r ∈ w, r.1 < m) :
    ∀ r ∈ embedWord x w, r.1 ∈ window x m := by
  intro r hr
  obtain ⟨q, hq, e⟩ := List.mem_map.1 hr
  rw [← e]
  exact mem_window.2 ⟨q.1, hw q hq, rfl⟩

/-- A single ring changes nothing at the other sites. -/
theorem singleRing_of_ne (r : V × Bool) (f : V → ℤ) {z : V} (hz : z ≠ r.1) :
    singleRing r f z = f z := by
  obtain ⟨y, b⟩ := r
  cases b
  · change downRing y f z = f z
    rw [downRing]
    split_ifs
    · exact Function.update_of_ne hz _ _
    · rfl
  · change upRing y f z = f z
    rw [upRing]
    split_ifs
    · exact Function.update_of_ne hz _ _
    · rfl

/-- A word of rings at sites of `W` changes nothing outside `W`. -/
theorem runWord_of_not_mem {W : Finset V} {z : V} (hz : z ∉ W) (w : List (V × Bool)) :
    (∀ r ∈ w, r.1 ∈ W) → ∀ f : V → ℤ, runWord w f z = f z := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons r w ih =>
    intro hw f
    have h1 : runWord (r :: w) f z = runWord w (singleRing r f) z := rfl
    rw [h1, ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))]
    exact singleRing_of_ne r f fun e => hz (e ▸ hw r (by simp))

/-- If after a word the profile `f` has the same steps as `g`, then the two differ by a constant. -/
theorem runWord_eq_add {x : V} {m : ℕ} (hV : Fits V m) {w : List (ℕ × Bool)}
    (hw : ∀ r ∈ w, r.1 < m) {f g : V → ℤ} {l : List Bool} (hl : l.length = m + 1)
    (hf : HasSteps (runSeq w (seq x f)) 0 l) (hg : HasSteps (seq x g) 0 l) :
    ∀ i, i ≤ m + 1 → seq x (runWord (embedWord x w) f) i = seq x g i + (f x - g x) := by
  intro i hi
  have h1 := hasSteps_sub hg hf i (Nat.zero_le i) (by omega)
  rw [runSeq_zero, seq_zero, seq_zero] at h1
  rw [seq_runWord hV w hw f (seq x f) (fun _ _ => rfl) i hi]
  omega

end Rings

end FiniteRangeExclusion.Growth.Words
