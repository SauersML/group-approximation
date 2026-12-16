/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/BooneHigman/V/Cantor.lean` and `GroupApproximation/TwoTapes/Defs.lean` in the repository
SauersML/group-approximation (commit bd15fe9de).
-/
module

public import Brin2vKazhdan.Defs
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Order.Bounds.Basic

/-!
# Tapes, prefix replacements and grids

* `dropN m x` deletes the first `m` letters of `x`, and `firstWord N x` is the word of its first `N` letters;
* `IsStreamPrefix w x` says that the sequence `x` begins with the finite word `w`;
* `ReplacesPrefixes.append`, `.inv`, `.comp`: the calculus of prefix replacements on two tapes;
* `HasDepth f N` says that every cell of the `2^N` by `2^N` grid is moved by one prefix replacement. That the elements
  of `2V` are the permutations with a depth is `mem_brinTwoV_iff_exists_hasDepth` in `Rect.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace Brin2vKazhdan

/-! ### Finite words and infinite sequences -/

/-- Delete the first `m` letters of a stream. -/
def dropN (m : ℕ) (x : Tape) : Tape := fun n ↦ x (n + m)

/-- A finite word is an initial segment of a stream. -/
def IsStreamPrefix (w : List Bool) (x : Tape) : Prop :=
  ∀ k : ℕ, ∀ h : k < w.length, x k = w[k]

/-- The word of the first `N` letters of a stream. -/
def firstWord (N : ℕ) (x : Tape) : List Bool := List.ofFn fun i : Fin N ↦ x i

theorem prepend_getElem (w : List Bool) (x : Tape) {n : ℕ} (hn : n < w.length) :
    prepend w x n = w[n] := by
  rw [prepend, dite_eq_left hn]

theorem prepend_of_length_le (w : List Bool) (x : Tape) {n : ℕ} (hn : ¬ n < w.length) :
    prepend w x n = x (n - w.length) := by
  rw [prepend, dite_eq_right hn]

theorem isStreamPrefix_prepend (w : List Bool) (x : Tape) : IsStreamPrefix w (prepend w x) := by
  intro k h
  rw [prepend_getElem _ _ h]

@[simp] theorem dropN_prepend (w : List Bool) (x : Tape) : dropN w.length (prepend w x) = x := by
  funext n
  simp [dropN, prepend]

theorem prepend_dropN_of_isStreamPrefix (w : List Bool) (x : Tape) (h : IsStreamPrefix w x) :
    prepend w (dropN w.length x) = x := by
  funext n
  by_cases hn : n < w.length
  · rw [prepend_getElem _ _ hn]
    exact (h n hn).symm
  · rw [prepend_of_length_le _ _ hn, dropN]
    congr 1
    omega

theorem prepend_injective (w : List Bool) : Function.Injective (prepend w) := by
  intro x y h
  have h' := congrArg (dropN w.length) h
  rwa [dropN_prepend, dropN_prepend] at h'

@[simp] theorem length_firstWord (N : ℕ) (y : Tape) : (firstWord N y).length = N := by
  simp [firstWord]

theorem prepend_firstWord (N : ℕ) (y : Tape) : prepend (firstWord N y) (dropN N y) = y := by
  funext n
  by_cases hn : n < N
  · rw [prepend_getElem _ _ (by simpa using hn)]
    simp [firstWord]
  · rw [prepend_of_length_le _ _ (by simpa using hn), length_firstWord]
    show y (n - N + N) = y n
    congr 1
    omega

theorem isStreamPrefix_firstWord (N : ℕ) (y : Tape) : IsStreamPrefix (firstWord N y) y := by
  have h := isStreamPrefix_prepend (firstWord N y) (dropN N y)
  rwa [prepend_firstWord] at h

/-- Two initial segments of one stream are comparable words. -/
theorem prefix_or_prefix_of_isStreamPrefix {v w : List Bool} {x : Tape}
    (hv : IsStreamPrefix v x) (hw : IsStreamPrefix w x) : v <+: w ∨ w <+: v := by
  rcases le_total v.length w.length with hle | hle
  · left
    refine List.prefix_iff_getElem.mpr ⟨hle, fun k hk ↦ ?_⟩
    rw [← hv k hk, hw k (lt_of_lt_of_le hk hle)]
  · right
    refine List.prefix_iff_getElem.mpr ⟨hle, fun k hk ↦ ?_⟩
    rw [← hw k hk, hv k (lt_of_lt_of_le hk hle)]

theorem IsStreamPrefix.of_prefix {v w : List Bool} {x : Tape} (h : v <+: w)
    (hw : IsStreamPrefix w x) : IsStreamPrefix v x := by
  obtain ⟨hle, hget⟩ := List.prefix_iff_getElem.mp h
  intro k hk
  rw [hw k (lt_of_lt_of_le hk hle)]
  exact (hget k hk).symm

/-- A word of length at most `|u|` that begins a sequence beginning with `u` is a prefix of `u`. -/
theorem prefix_of_isStreamPrefix_of_length_le {w u : List Bool} {x : Tape}
    (hw : IsStreamPrefix w x) (hu : IsStreamPrefix u x) (hlen : w.length ≤ u.length) : w <+: u := by
  rcases prefix_or_prefix_of_isStreamPrefix hw hu with h | h
  · exact h
  · have heq : u = w := h.eq_of_length (le_antisymm h.length_le hlen)
    subst heq
    exact List.prefix_refl _

/-- A word is determined by the substitution it performs. -/
theorem prepend_injective_word {v w : List Bool}
    (h : ∀ x : Tape, prepend v x = prepend w x) : v = w := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Bool
  have key : ∀ v w : List Bool, (∀ x : Tape, prepend v x = prepend w x) →
      v.length ≤ w.length := by
    intro v w h
    by_contra hle
    have hlt : w.length < v.length := Nat.lt_of_not_le hle
    have h0 := congrFun (h fun _ ↦ a) w.length
    have h1 := congrFun (h fun _ ↦ b) w.length
    rw [prepend_getElem _ _ hlt, prepend_of_length_le _ _ (lt_irrefl _)] at h0 h1
    rw [h0] at h1
    exact hab h1
  have hlen : v.length = w.length :=
    le_antisymm (key v w h) (key w v fun x ↦ (h x).symm)
  apply List.ext_getElem hlen
  intro n h1 h2
  have hc := congrFun (h fun _ ↦ a) n
  rwa [prepend_getElem _ _ h1, prepend_getElem _ _ h2] at hc

/-- The words of a fixed length are finite in number. -/
theorem finite_words_length_eq (N : ℕ) : {w : List Bool | w.length = N}.Finite :=
  List.finite_length_eq Bool N

theorem firstWord_prepend {N : ℕ} {p : List Bool} (hp : p.length = N) (u : Tape) :
    firstWord N (prepend p u) = p := by
  have h1 : prepend (firstWord N (prepend p u)) (dropN N (prepend p u)) = prepend p u :=
    prepend_firstWord N (prepend p u)
  have h2 : firstWord N (prepend p u) <+: p :=
    prefix_of_prepend_eq h1 (by rw [length_firstWord, hp])
  exact h2.eq_of_length (by rw [length_firstWord, hp])

theorem dropN_prepend_of_length {N : ℕ} {p : List Bool} (hp : p.length = N) (u : Tape) :
    dropN N (prepend p u) = u := by
  subst hp
  exact dropN_prepend p u

/-! ### Prefix replacements on both tapes -/

theorem ReplacesPrefixes.unique {f : Equiv.Perm Square} {p q a b a' b' : List Bool}
    (h : ReplacesPrefixes f p q a b) (h' : ReplacesPrefixes f p q a' b') : a = a' ∧ b = b' :=
  ⟨prepend_injective_word fun u ↦
      (Prod.mk.inj ((h u fun _ ↦ false).symm.trans (h' u fun _ ↦ false))).1,
    prepend_injective_word fun v ↦
      (Prod.mk.inj ((h (fun _ ↦ false) v).symm.trans (h' (fun _ ↦ false) v))).2⟩

theorem ReplacesPrefixes.append {f : Equiv.Perm Square} {p q a b : List Bool} (h : ReplacesPrefixes f p q a b)
    (c d : List Bool) : ReplacesPrefixes f (p ++ c) (q ++ d) (a ++ c) (b ++ d) := by
  intro u v
  rw [prepend_append p c u, prepend_append q d v, prepend_append a c u, prepend_append b d v]
  exact h _ _

theorem ReplacesPrefixes.inv {f : Equiv.Perm Square} {p q a b : List Bool} (h : ReplacesPrefixes f p q a b) :
    ReplacesPrefixes f⁻¹ a b p q := by
  intro u v
  rw [← h u v]
  exact f.symm_apply_apply _

theorem ReplacesPrefixes.comp {f g : Equiv.Perm Square} {p q a b c d : List Bool}
    (hg : ReplacesPrefixes g p q a b) (hf : ReplacesPrefixes f a b c d) : ReplacesPrefixes (f * g) p q c d := by
  intro u v
  rw [Equiv.Perm.mul_apply, hg u v, hf u v]

theorem mapsRect_one (p q : List Bool) : ReplacesPrefixes (1 : Equiv.Perm Square) p q p q :=
  fun _ _ ↦ rfl

/-! ### Depth -/

/-- Every cell of the `2^N` by `2^N` dyadic grid is moved by one prefix replacement -/
def HasDepth (f : Equiv.Perm Square) (N : ℕ) : Prop :=
  ∀ p q : List Bool, p.length = N → q.length = N → ∃ a b, ReplacesPrefixes f p q a b

theorem hasDepth_one (N : ℕ) : HasDepth (1 : Equiv.Perm Square) N :=
  fun p q _ _ ↦ ⟨p, q, mapsRect_one p q⟩

/-- A table on a grid refines to every finer grid. -/
theorem HasDepth.mono {f : Equiv.Perm Square} {N M : ℕ} (h : HasDepth f N) (hNM : N ≤ M) :
    HasDepth f M := by
  intro p q hp hq
  obtain ⟨a, b, hab⟩ := h (p.take N) (q.take N)
    (by simp only [List.length_take, hp]; omega) (by simp only [List.length_take, hq]; omega)
  refine ⟨a ++ p.drop N, b ++ q.drop N, ?_⟩
  have h' := hab.append (p.drop N) (q.drop N)
  rwa [List.take_append_drop, List.take_append_drop] at h'

/-- The target prefixes of the finitely many cells of a grid can be chosen, with bounded length. -/
theorem HasDepth.exists_targets {f : Equiv.Perm Square} {N : ℕ} (h : HasDepth f N) :
    ∃ (a b : List Bool → List Bool → List Bool) (M : ℕ), ∀ p q : List Bool,
      p.length = N → q.length = N →
        ReplacesPrefixes f p q (a p q) (b p q) ∧ (a p q).length ≤ M ∧ (b p q).length ≤ M := by
  have h' : ∀ p q : List Bool, p.length = N → q.length = N → ∃ a b, ReplacesPrefixes f p q a b := h
  choose! a b hab using h'
  have hfin : ({l : List Bool | l.length = N} ×ˢ {l : List Bool | l.length = N}).Finite :=
    (finite_words_length_eq N).prod (finite_words_length_eq N)
  obtain ⟨M, hM⟩ := (hfin.image fun r : List Bool × List Bool ↦
    max (a r.1 r.2).length (b r.1 r.2).length).bddAbove
  refine ⟨a, b, M, fun p q hp hq ↦ ⟨hab p q hp hq, ?_⟩⟩
  have hle : max (a p q).length (b p q).length ≤ M :=
    hM ⟨(p, q), ⟨hp, hq⟩, rfl⟩
  exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

/-- Two elements of `2V` are equal when they act alike. -/
theorem twoV_ext {g h : brinTwoV} (H : ∀ u v : Tape, g.1 (u, v) = h.1 (u, v)) : g = h :=
  Subtype.ext (Equiv.ext fun x ↦ H x.1 x.2)

end Brin2vKazhdan
