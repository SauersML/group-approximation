/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/TwoTapes/ExchangeSplit.lean` in the repository
SauersML/group-approximation (commit bd15fe9de).
-/
module

public import Brin2vKazhdan.Exchange

/-!
# Splitting an exchange, and exchanges along a row or a column

* `ReplacesPrefixes.glue_fst`, `ReplacesPrefixes.glue_snd`: a replacement can be tested on the two halves of a rectangle;
* `exch_split_fst`, `exch_split_snd`: an exchange is the product of the exchanges of the matching halves;
* `mem_of_conj`: an exchange lies in a subgroup as soon as a conjugate by an element of the subgroup does.
-/

@[expose] public section

set_option autoImplicit false


namespace Brin2vKazhdan

theorem ReplacesPrefixes.glue_fst {f : Equiv.Perm Square} {p q a b : List Bool}
    (h0 : ReplacesPrefixes f (p ++ [false]) q (a ++ [false]) b)
    (h1 : ReplacesPrefixes f (p ++ [true]) q (a ++ [true]) b) : ReplacesPrefixes f p q a b := by
  intro u v
  obtain ⟨c, u', hc, rfl⟩ := exists_prepend 1 u
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hc
  rw [← prepend_append, ← prepend_append]
  cases x
  · exact h0 u' v
  · exact h1 u' v

theorem ReplacesPrefixes.glue_snd {f : Equiv.Perm Square} {p q a b : List Bool}
    (h0 : ReplacesPrefixes f p (q ++ [false]) a (b ++ [false]))
    (h1 : ReplacesPrefixes f p (q ++ [true]) a (b ++ [true])) : ReplacesPrefixes f p q a b := by
  intro u v
  obtain ⟨c, v', hc, rfl⟩ := exists_prepend 1 v
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hc
  rw [← prepend_append, ← prepend_append]
  cases x
  · exact h0 u v'
  · exact h1 u v'

theorem rect_append_subset (p q c d : List Bool) : rect (p ++ c) (q ++ d) ⊆ rect p q :=
  rect_subset_of_prefix (List.prefix_append _ _) (List.prefix_append _ _)

theorem rect_append_fst_subset (p q c : List Bool) : rect (p ++ c) q ⊆ rect p q :=
  rect_subset_of_prefix (List.prefix_append _ _) (List.prefix_refl _)

theorem rect_append_snd_subset (p q d : List Bool) : rect p (q ++ d) ⊆ rect p q :=
  rect_subset_of_prefix (List.prefix_refl _) (List.prefix_append _ _)

theorem disjoint_halves_fst (p q : List Bool) :
    Disjoint (rect (p ++ [false]) q) (rect (p ++ [true]) q) :=
  disjoint_rect_of_ne q q (by simp) (by simp)

theorem disjoint_halves_snd (p q : List Bool) :
    Disjoint (rect p (q ++ [false])) (rect p (q ++ [true])) :=
  disjoint_rect_snd p p (fun h ↦ by simpa using h.eq_of_length (by simp))
    (fun h ↦ by simpa using h.eq_of_length (by simp))

/-- An exchange is the product of the exchanges of the matching halves on tape one. -/
theorem exch_split_fst {p q a b : List Bool} (h : Disjoint (rect p q) (rect a b)) :
    exch p q a b =
      exch (p ++ [false]) q (a ++ [false]) b * exch (p ++ [true]) q (a ++ [true]) b := by
  have d : ∀ x y : Bool, Disjoint (rect (p ++ [x]) q) (rect (a ++ [y]) b) := fun x y ↦
    h.mono (rect_append_fst_subset p q [x]) (rect_append_fst_subset a b [y])
  have dp := disjoint_halves_fst p q
  have da := disjoint_halves_fst a b
  refine (eq_exch h (ReplacesPrefixes.glue_fst ?_ ?_) (ReplacesPrefixes.glue_fst ?_ ?_) fun x h1 h2 ↦ ?_).symm
  · exact (mapsRect_exch_of_disjoint dp (d _ _)).comp (exch_left (d _ _))
  · exact (exch_left (d _ _)).comp (mapsRect_exch_of_disjoint (d _ _).symm da.symm)
  · exact (mapsRect_exch_of_disjoint (d _ _).symm da).comp (exch_right (d _ _))
  · exact (exch_right (d _ _)).comp (mapsRect_exch_of_disjoint dp.symm (d _ _))
  · have h3 : ∀ y : Bool, (exch (p ++ [y]) q (a ++ [y]) b).1 x = x := fun y ↦
      exch_of_not (fun h4 ↦ h1 (rect_append_fst_subset p q [y] h4))
        fun h4 ↦ h2 (rect_append_fst_subset a b [y] h4)
    show (exch (p ++ [false]) q (a ++ [false]) b).1 ((exch (p ++ [true]) q (a ++ [true]) b).1 x) = x
    rw [h3, h3]

/-- An exchange is the product of the exchanges of the matching halves on tape two. -/
theorem exch_split_snd {p q a b : List Bool} (h : Disjoint (rect p q) (rect a b)) :
    exch p q a b =
      exch p (q ++ [false]) a (b ++ [false]) * exch p (q ++ [true]) a (b ++ [true]) := by
  have d : ∀ x y : Bool, Disjoint (rect p (q ++ [x])) (rect a (b ++ [y])) := fun x y ↦
    h.mono (rect_append_snd_subset p q [x]) (rect_append_snd_subset a b [y])
  have dp := disjoint_halves_snd p q
  have da := disjoint_halves_snd a b
  refine (eq_exch h (ReplacesPrefixes.glue_snd ?_ ?_) (ReplacesPrefixes.glue_snd ?_ ?_) fun x h1 h2 ↦ ?_).symm
  · exact (mapsRect_exch_of_disjoint dp (d _ _)).comp (exch_left (d _ _))
  · exact (exch_left (d _ _)).comp (mapsRect_exch_of_disjoint (d _ _).symm da.symm)
  · exact (mapsRect_exch_of_disjoint (d _ _).symm da).comp (exch_right (d _ _))
  · exact (exch_right (d _ _)).comp (mapsRect_exch_of_disjoint dp.symm (d _ _))
  · have h3 : ∀ y : Bool, (exch p (q ++ [y]) a (b ++ [y])).1 x = x := fun y ↦
      exch_of_not (fun h4 ↦ h1 (rect_append_snd_subset p q [y] h4))
        fun h4 ↦ h2 (rect_append_snd_subset a b [y] h4)
    show (exch p (q ++ [false]) a (b ++ [false])).1 ((exch p (q ++ [true]) a (b ++ [true])).1 x) = x
    rw [h3, h3]

/-- An exchange lies in a subgroup as soon as its conjugate by an element of the subgroup does. -/
theorem mem_of_conj {K : Subgroup brinTwoV} {g : brinTwoV} (hg : g ∈ K)
    {p q a b p' q' a' b' : List Bool} (h1 : ReplacesPrefixes g.1 p q p' q') (h2 : ReplacesPrefixes g.1 a b a' b')
    (h : exch p' q' a' b' ∈ K) : exch p q a b ∈ K := by
  rw [← exch_conj h1 h2] at h
  exact (K.mul_mem_cancel_left hg).1 ((K.mul_mem_cancel_right (K.inv_mem hg)).1 h)

end Brin2vKazhdan
