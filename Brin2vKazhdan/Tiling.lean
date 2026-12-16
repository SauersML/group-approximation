/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/TwoTapes/Tiling.lean` in the repository
SauersML/group-approximation (commit bd15fe9de).
-/
module

public import Brin2vKazhdan.Rect
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Perm.Basic

/-!
# Tilings of the square by rectangles

A cell is a pair of words, standing for the rectangle `rect r.1 r.2`.  `IsTiling L` says that the rectangles of
the list `L` are pairwise disjoint and cover the square.  `vert P Q` puts `P` in the half where tape one begins
with `false` and `Q` in the other; `horiz P Q` does the same with tape two.

* `Cut L`: the list `L` is obtained from the whole square by repeated cuts in half;
* `IsTiling.exists_cut`: up to the order of its cells every tiling is obtained by repeated cuts.  A rectangle of
  full height meets each rectangle of full width, so in a nontrivial tiling one of the two middle lines is not
  crossed.
-/

@[expose] public section

set_option autoImplicit false


namespace Brin2vKazhdan

/-- A pair of words, standing for a rectangle. -/
abbrev Cell := List Bool × List Bool

/-- The rectangles of two cells are disjoint. -/
def Apart (r s : Cell) : Prop := Disjoint (rect r.1 r.2) (rect s.1 s.2)

theorem Apart.symm {r s : Cell} (h : Apart r s) : Apart s r := Disjoint.symm h

instance : Std.Symm Apart := ⟨fun _ _ h ↦ h.symm⟩

/-- The two halves of a list of cells, cut by the first bit of tape one. -/
def vert (P Q : List Cell) : List Cell :=
  P.map (fun r ↦ (false :: r.1, r.2)) ++ Q.map fun r ↦ (true :: r.1, r.2)

/-- The two halves of a list of cells, cut by the first bit of tape two. -/
def horiz (P Q : List Cell) : List Cell :=
  P.map (fun r ↦ (r.1, false :: r.2)) ++ Q.map fun r ↦ (r.1, true :: r.2)

theorem length_vert (P Q : List Cell) : (vert P Q).length = P.length + Q.length := by
  simp [vert]

theorem length_horiz (P Q : List Cell) : (horiz P Q).length = P.length + Q.length := by
  simp [horiz]

/-- The rectangles of the list are pairwise disjoint and cover the square. -/
structure IsTiling (L : List Cell) : Prop where
  apart : L.Pairwise Apart
  cover : ∀ x : Square, ∃ r ∈ L, x ∈ rect r.1 r.2

/-- The lists obtained from the whole square by repeated cuts in half. -/
inductive Cut : List Cell → Prop
  | one : Cut [([], [])]
  | vert {P Q : List Cell} : Cut P → Cut Q → Cut (vert P Q)
  | horiz {P Q : List Cell} : Cut P → Cut Q → Cut (horiz P Q)

theorem IsTiling.perm {L L' : List Cell} (h : IsTiling L) (hp : L.Perm L') : IsTiling L' where
  apart := (hp.pairwise_iff fun {_ _} h ↦ Apart.symm h).1 h.apart
  cover x := by
    obtain ⟨r, hr, hx⟩ := h.cover x
    exact ⟨r, hp.mem_iff.1 hr, hx⟩

theorem apart_cons_fst {e : Bool} {r s : Cell} :
    Apart (e :: r.1, r.2) (e :: s.1, s.2) ↔ Apart r s := by
  simp only [Apart, disjoint_rect_iff, List.cons_prefix_cons, true_and]

theorem apart_cons_snd {e : Bool} {r s : Cell} :
    Apart (r.1, e :: r.2) (s.1, e :: s.2) ↔ Apart r s := by
  simp only [Apart, disjoint_rect_iff, List.cons_prefix_cons, true_and]

theorem mem_rect_cons_fst {e e' : Bool} {p q : List Bool} {u v : Tape}
    (h : ((prepend [e] u, v) : Square) ∈ rect (e' :: p) q) :
    e' = e ∧ ((u, v) : Square) ∈ rect p q := by
  obtain ⟨u', v', huv⟩ := mem_rect_iff.1 h
  obtain ⟨h1, h2⟩ := Prod.mk.inj huv
  rw [show e' :: p = [e'] ++ p from rfl, prepend_append] at h1
  have h3 : [e'] = [e] := (prefix_of_prepend_eq h1.symm le_rfl).eq_of_length rfl
  obtain rfl : e' = e := List.head_eq_of_cons_eq h3
  exact ⟨rfl, mem_rect_iff.2 ⟨u', v', Prod.ext (prepend_injective _ h1) h2⟩⟩

theorem mem_rect_cons_snd {e e' : Bool} {p q : List Bool} {u v : Tape}
    (h : ((u, prepend [e] v) : Square) ∈ rect p (e' :: q)) :
    e' = e ∧ ((u, v) : Square) ∈ rect p q := by
  have h' : ((prepend [e] v, u) : Square) ∈ rect (e' :: q) p := ⟨h.2, h.1⟩
  obtain ⟨h1, h2⟩ := mem_rect_cons_fst h'
  exact ⟨h1, h2.2, h2.1⟩

theorem IsTiling.of_vert {P Q : List Cell} (h : IsTiling (vert P Q)) :
    IsTiling P ∧ IsTiling Q := by
  have h1 := List.pairwise_append.1 h.apart
  refine ⟨⟨(List.pairwise_map.1 h1.1).imp fun {_ _} h ↦ apart_cons_fst.1 h, fun x ↦ ?_⟩,
    ⟨(List.pairwise_map.1 h1.2.1).imp fun {_ _} h ↦ apart_cons_fst.1 h, fun x ↦ ?_⟩⟩
  · obtain ⟨r, hr, hx⟩ := h.cover (prepend [false] x.1, x.2)
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      exact ⟨s, hs, (mem_rect_cons_fst hx).2⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      exact absurd (mem_rect_cons_fst hx).1 (by decide)
  · obtain ⟨r, hr, hx⟩ := h.cover (prepend [true] x.1, x.2)
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      exact absurd (mem_rect_cons_fst hx).1 (by decide)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      exact ⟨s, hs, (mem_rect_cons_fst hx).2⟩

theorem IsTiling.of_horiz {P Q : List Cell} (h : IsTiling (horiz P Q)) :
    IsTiling P ∧ IsTiling Q := by
  have h1 := List.pairwise_append.1 h.apart
  refine ⟨⟨(List.pairwise_map.1 h1.1).imp fun {_ _} h ↦ apart_cons_snd.1 h, fun x ↦ ?_⟩,
    ⟨(List.pairwise_map.1 h1.2.1).imp fun {_ _} h ↦ apart_cons_snd.1 h, fun x ↦ ?_⟩⟩
  · obtain ⟨r, hr, hx⟩ := h.cover (x.1, prepend [false] x.2)
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      exact ⟨s, hs, (mem_rect_cons_snd hx).2⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      exact absurd (mem_rect_cons_snd hx).1 (by decide)
  · obtain ⟨r, hr, hx⟩ := h.cover (x.1, prepend [true] x.2)
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      exact absurd (mem_rect_cons_snd hx).1 (by decide)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      exact ⟨s, hs, (mem_rect_cons_snd hx).2⟩

theorem exists_vert_perm (L : List Cell) (h : ∀ r ∈ L, r.1 ≠ []) :
    ∃ P Q, L.Perm (vert P Q) := by
  induction L with
  | nil => exact ⟨[], [], List.Perm.refl _⟩
  | cons r L ih =>
    obtain ⟨P, Q, hPQ⟩ := ih fun s hs ↦ h s (List.mem_cons_of_mem _ hs)
    obtain ⟨p, q⟩ := r
    obtain ⟨e, p, rfl⟩ := List.exists_cons_of_ne_nil (h _ List.mem_cons_self)
    cases e
    · exact ⟨(p, q) :: P, Q, hPQ.cons _⟩
    · exact ⟨P, (p, q) :: Q, (hPQ.cons _).trans List.perm_middle.symm⟩

theorem exists_horiz_perm (L : List Cell) (h : ∀ r ∈ L, r.2 ≠ []) :
    ∃ P Q, L.Perm (horiz P Q) := by
  induction L with
  | nil => exact ⟨[], [], List.Perm.refl _⟩
  | cons r L ih =>
    obtain ⟨P, Q, hPQ⟩ := ih fun s hs ↦ h s (List.mem_cons_of_mem _ hs)
    obtain ⟨p, q⟩ := r
    obtain ⟨e, q, rfl⟩ := List.exists_cons_of_ne_nil (h _ List.mem_cons_self)
    cases e
    · exact ⟨(p, q) :: P, Q, hPQ.cons _⟩
    · exact ⟨P, (p, q) :: Q, (hPQ.cons _).trans List.perm_middle.symm⟩

theorem IsTiling.length_pos {L : List Cell} (h : IsTiling L) : 0 < L.length := by
  obtain ⟨r, hr, -⟩ := h.cover (fun _ ↦ false, fun _ ↦ false)
  exact List.length_pos_of_mem hr

/-- A tiling with a rectangle of full height and one of full width is the whole square. -/
theorem IsTiling.eq_whole {L : List Cell} (h : IsTiling L) {r s : Cell} (hr : r ∈ L) (hs : s ∈ L)
    (hr1 : r.1 = []) (hs2 : s.2 = []) : L.Perm [([], [])] := by
  have hrs : r = s := by
    by_contra hne
    have h1 := h.apart.forall hr hs hne
    rcases disjoint_rect_iff.1 h1 with h2 | h2
    · exact h2.1 (hr1 ▸ List.nil_prefix)
    · exact h2.2 (hs2 ▸ List.nil_prefix)
  subst hrs
  obtain rfl : r = ([], []) := Prod.ext hr1 hs2
  have hp := List.perm_cons_erase hr
  have h1 := (h.perm hp).apart
  have h2 : L.erase ([], []) = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun t ht ↦ ?_
    have h3 : Apart ([], []) t := (List.pairwise_cons.1 h1).1 t ht
    rcases disjoint_rect_iff.1 h3 with h4 | h4
    · exact h4.1 List.nil_prefix
    · exact h4.1 List.nil_prefix
  rwa [h2] at hp

/-- The total length of all words of a list of cells. -/
def wordTotal (L : List Cell) : ℕ := (L.map fun r ↦ r.1.length + r.2.length).sum

theorem wordTotal_vert (P Q : List Cell) :
    wordTotal (vert P Q) = wordTotal P + wordTotal Q + P.length + Q.length := by
  have h : ∀ (e : Bool) (P : List Cell),
      wordTotal (P.map fun r ↦ (e :: r.1, r.2)) = wordTotal P + P.length := by
    intro e P
    induction P with
    | nil => rfl
    | cons r P ih =>
      simp only [wordTotal, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega
  have h1 : wordTotal (vert P Q) = wordTotal (P.map fun r ↦ (false :: r.1, r.2)) +
      wordTotal (Q.map fun r ↦ (true :: r.1, r.2)) := by
    simp only [wordTotal, vert, List.map_append, List.sum_append]
  rw [h1, h, h]
  omega

theorem wordTotal_horiz (P Q : List Cell) :
    wordTotal (horiz P Q) = wordTotal P + wordTotal Q + P.length + Q.length := by
  have h : ∀ (e : Bool) (P : List Cell),
      wordTotal (P.map fun r ↦ (r.1, e :: r.2)) = wordTotal P + P.length := by
    intro e P
    induction P with
    | nil => rfl
    | cons r P ih =>
      simp only [wordTotal, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega
  have h1 : wordTotal (horiz P Q) = wordTotal (P.map fun r ↦ (r.1, false :: r.2)) +
      wordTotal (Q.map fun r ↦ (r.1, true :: r.2)) := by
    simp only [wordTotal, horiz, List.map_append, List.sum_append]
  rw [h1, h, h]
  omega

theorem wordTotal_perm {L L' : List Cell} (h : L.Perm L') : wordTotal L = wordTotal L' := (h.map _).sum_eq

theorem Cut.congr_vert {P P' Q Q' : List Cell} (h : P'.Perm P) (h' : Q'.Perm Q) :
    (Brin2vKazhdan.vert P' Q').Perm (Brin2vKazhdan.vert P Q) := (h.map _).append (h'.map _)

theorem Cut.congr_horiz {P P' Q Q' : List Cell} (h : P'.Perm P) (h' : Q'.Perm Q) :
    (Brin2vKazhdan.horiz P' Q').Perm (Brin2vKazhdan.horiz P Q) := (h.map _).append (h'.map _)

/-- **Every tiling of the square is obtained by repeated cuts in half**, up to the order of its cells. -/
theorem IsTiling.exists_cut {L : List Cell} (h : IsTiling L) : ∃ L', L'.Perm L ∧ Cut L' := by
  induction hn : wordTotal L using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    subst hn
    by_cases h1 : ∀ r ∈ L, r.1 ≠ []
    · obtain ⟨P, Q, hp⟩ := exists_vert_perm L h1
      obtain ⟨hP, hQ⟩ := (h.perm hp).of_vert
      have hs := (wordTotal_perm hp).trans (wordTotal_vert P Q)
      have hP0 := hP.length_pos
      have hQ0 := hQ.length_pos
      obtain ⟨P', hP', hPc⟩ := ih (wordTotal P) (by omega) hP rfl
      obtain ⟨Q', hQ', hQc⟩ := ih (wordTotal Q) (by omega) hQ rfl
      exact ⟨_, (Cut.congr_vert hP' hQ').trans hp.symm, hPc.vert hQc⟩
    · by_cases h2 : ∀ r ∈ L, r.2 ≠ []
      · obtain ⟨P, Q, hp⟩ := exists_horiz_perm L h2
        obtain ⟨hP, hQ⟩ := (h.perm hp).of_horiz
        have hs := (wordTotal_perm hp).trans (wordTotal_horiz P Q)
        have hP0 := hP.length_pos
        have hQ0 := hQ.length_pos
        obtain ⟨P', hP', hPc⟩ := ih (wordTotal P) (by omega) hP rfl
        obtain ⟨Q', hQ', hQc⟩ := ih (wordTotal Q) (by omega) hQ rfl
        exact ⟨_, (Cut.congr_horiz hP' hQ').trans hp.symm, hPc.horiz hQc⟩
      · push Not at h1 h2
        obtain ⟨r, hr, hr1⟩ := h1
        obtain ⟨s, hs, hs2⟩ := h2
        exact ⟨_, (h.eq_whole hr hs hr1 hs2).symm, Cut.one⟩

end Brin2vKazhdan
