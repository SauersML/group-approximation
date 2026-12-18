/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.LiteralFork

/-!
# The moves of the cut-and-glue step

The chain is due to David Aldous, "Mixing Times for the Branch-Rotation Chain on Cladograms (or the
Triangulation Walk)", 2003.

Every move of the step happens at a fork, in one of three ways, and replaces `a ∪ b` by `a ∪ c`
(`exists_fork_glue`): `c` is cut and glued to `a`, or `a` is cut and glued to `c`, or `b` is cut and
glued to `a ∪ c`. There are never more than four edges to glue to (`card_places_le`).
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset

variable {α : Type*} [DecidableEq α]

variable {S : Finset α} {T : Finset (Finset α)} {A B C D a b c s x : Finset α}

/-! ### The remaining tree -/

theorem mem_prune : C ∈ prune T D ↔ C ≠ ∅ ∧ ∃ B ∈ T, B \ D = C := by
  rw [prune, mem_erase, mem_image]

theorem mem_places : x ∈ places T D ↔
    x ∈ prune T D ∧ ∃ s, Siblings T D s ∧ Adjacent (prune T D) s x := by
  classical
  rw [places, mem_filter]

theorem nonempty_of_mem_prune (hC : C ∈ prune T D) : C.Nonempty :=
  nonempty_iff_ne_empty.2 (mem_prune.1 hC).1

/-- A cluster without leaves of `D` stays as it is. -/
theorem mem_prune_of_disjoint (h : IsCladogram S T) (hC : C ∈ T) (d : Disjoint D C) :
    C ∈ prune T D :=
  mem_prune.2 ⟨(h.nonempty C hC).ne_empty, C, hC, sdiff_eq_self_of_disjoint d.symm⟩

/-- A cluster above `D` loses the leaves of `D`. -/
theorem mem_prune_of_union (nC : C.Nonempty) (hC : D ∪ C ∈ T) (d : Disjoint D C) :
    C ∈ prune T D :=
  mem_prune.2 ⟨nC.ne_empty, D ∪ C, hC, union_sdiff_cancel_left d⟩

/-- Where a cluster of the remaining tree comes from; `s` is the sibling of `D`. -/
theorem prune_cases (h : IsCladogram S T) (f : Siblings T D s) (hC : C ∈ prune T D) :
    (C ∈ T ∧ Disjoint D C ∧ (C ⊆ s ∨ Disjoint C s)) ∨ (s ⊆ C ∧ D ∪ C ∈ T) := by
  obtain ⟨hne, B, hB, e⟩ := mem_prune.1 hC
  have ds : Disjoint D s := f.2.2.1
  rcases f.cover h hB with h1 | h1 | h1 | h1
  · exact absurd (e.symm.trans (sdiff_eq_empty_iff_subset.2 h1)) hne
  · have d : Disjoint B D := (ds.mono_right h1).symm
    rw [sdiff_eq_self_of_disjoint d] at e
    rw [← e]
    exact Or.inl ⟨hB, d.symm, Or.inl h1⟩
  · refine Or.inr ⟨fun z hz => ?_, ?_⟩
    · rw [← e]
      exact mem_sdiff.2 ⟨h1 (mem_union_right _ hz), disjoint_right.1 ds hz⟩
    · rw [← e, union_sdiff_of_subset (subset_union_left.trans h1)]
      exact hB
  · have d := disjoint_union_right.1 h1
    rw [sdiff_eq_self_of_disjoint d.1] at e
    rw [← e]
    exact Or.inl ⟨hB, d.1.symm, Or.inr d.2⟩

/-! ### The three moves at a fork -/

theorem fork_of_prune (h : IsCladogram S T) (f : Siblings T D s)
    (q : Siblings (prune T D) s x) : Fork T D s x := by
  obtain ⟨-, hx, dsx, hsx⟩ := q
  have ns := h.nonempty s f.2.1
  have nx := nonempty_of_mem_prune hx
  have h1 : x ∈ T ∧ Disjoint D x := by
    rcases prune_cases h f hx with h1 | h1
    · exact ⟨h1.1, h1.2.1⟩
    · exact absurd h1.1 (not_sub' ns dsx)
  have h2 : D ∪ (s ∪ x) ∈ T := by
    rcases prune_cases h f hsx with h2 | h2
    · rcases h2.2.2 with h3 | h3
      · exact absurd (subset_union_right.trans h3) (not_sub' nx dsx.symm)
      · exact absurd Subset.rfl (not_sub' ns (disjoint_union_left.1 h3).1)
    · exact h2.2
  refine ⟨f, ⟨f.2.2.2, h1.1, disjoint_union_left.2 ⟨h1.2, dsx⟩, ?_⟩⟩
  rw [union_assoc]
  exact h2

/-- **Every move happens at a fork,** in one of three ways: `c` is cut and glued to `a`, or `a` is
cut and glued to `c`, or `b` is cut and glued to `a ∪ c`. -/
theorem exists_fork (h : IsCladogram S T) (hx : x ∈ places T D) : ∃ a b c, Fork T a b c ∧
    ((D = c ∧ x = a) ∨ (D = a ∧ x = c) ∨ (D = b ∧ x = a ∪ c)) := by
  obtain ⟨-, s, f, hq⟩ := mem_places.1 hx
  rcases hq with hq | ⟨y, hq, e⟩ | ⟨y, hq, e⟩
  · exact ⟨D, s, x, fork_of_prune h f hq, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨s, D, y, (fork_of_prune h f hq).symm, Or.inr (Or.inr ⟨rfl, e⟩)⟩
  · obtain ⟨hx', hy, dxy, -⟩ := hq
    have nx := nonempty_of_mem_prune hx'
    have ny := nonempty_of_mem_prune hy
    have h1 : x ∈ T := by
      rcases prune_cases h f hx' with h2 | h2
      · exact h2.1
      · have h3 := h2.1
        rw [e] at h3
        exact absurd (subset_union_right.trans h3) (not_sub' ny dxy.symm)
    have h2 : y ∈ T := by
      rcases prune_cases h f hy with h2 | h2
      · exact h2.1
      · have h3 := h2.1
        rw [e] at h3
        exact absurd (subset_union_left.trans h3) (not_sub' nx dxy)
    rw [e] at f
    exact ⟨x, y, D, ⟨⟨h1, h2, dxy, f.2.1⟩, f.symm⟩, Or.inl ⟨rfl, rfl⟩⟩

namespace Fork

theorem siblings_prune (f : Fork T a b c) (h : IsCladogram S T) :
    Siblings (prune T a) b c := by
  refine ⟨mem_prune_of_disjoint h f.hb f.dab, mem_prune_of_disjoint h f.hc f.dac, f.dbc, ?_⟩
  refine mem_prune_of_union ((h.nonempty b f.hb).mono subset_union_left) ?_
    (disjoint_union_right.2 ⟨f.dab, f.dac⟩)
  rw [← union_assoc]
  exact f.hP

theorem mem_places_c (f : Fork T a b c) (h : IsCladogram S T) : a ∈ places T c := by
  have q : Siblings (prune T c) a b := ⟨mem_prune_of_disjoint h f.ha f.dac.symm,
    mem_prune_of_disjoint h f.hb f.dbc.symm, f.dab, mem_prune_of_disjoint h f.hD f.dabc.symm⟩
  exact mem_places.2 ⟨q.1, a ∪ b, f.upper.symm, Or.inr (Or.inr ⟨b, q, rfl⟩)⟩

theorem mem_places_a (f : Fork T a b c) (h : IsCladogram S T) : c ∈ places T a := by
  have q := f.siblings_prune h
  exact mem_places.2 ⟨q.2.1, b, f.lower, Or.inl q⟩

theorem mem_places_b (f : Fork T a b c) (h : IsCladogram S T) : a ∪ c ∈ places T b := by
  have q := f.symm.siblings_prune h
  exact mem_places.2 ⟨q.2.2.2, a, f.lower.symm, Or.inr (Or.inl ⟨c, q, rfl⟩)⟩

end Fork

/-! ### At most four places -/

/-- A cluster has at most one sibling. -/
theorem Siblings.unique (f : Siblings T A B) (f' : Siblings T A C) (h : IsCladogram S T) :
    B = C := by
  have key : ∀ {B C : Finset α}, Siblings T A B → Siblings T A C → B ⊆ C := by
    intro B C f f'
    have nA := h.nonempty A f.1
    have nC := h.nonempty C f'.2.1
    rcases f.cover h f'.2.2.2 with h1 | h1 | h1 | h1
    · exact absurd (subset_union_right.trans h1) (not_sub' nC f'.2.2.1.symm)
    · exact absurd (subset_union_left.trans h1) (not_sub' nA f.2.2.1)
    · intro z hz
      exact (mem_union.1 (h1 (mem_union_right _ hz))).resolve_left (disjoint_right.1 f.2.2.1 hz)
    · exact absurd subset_union_left (not_sub' nA (disjoint_union_left.1 h1).1)
  exact Subset.antisymm (key f f') (key f' f)

/-- A branch point has only two lower edges. -/
theorem Siblings.half (f : Siblings T A B) (f' : Siblings T C D) (h : IsCladogram S T)
    (e : C ∪ D = A ∪ B) : C = A ∨ C = B := by
  have nA := h.nonempty A f.1
  have nB := h.nonempty B f.2.1
  have nC := h.nonempty C f'.1
  have nD := h.nonempty D f'.2.1
  rcases f.cover h f'.1 with h1 | h1 | h1 | h1
  · left
    rcases f'.cover h f.1 with h2 | h2 | h2 | h2
    · exact Subset.antisymm h1 h2
    · exact absurd (h1.trans h2) (not_sub' nC f'.2.2.1)
    · exact absurd ((subset_union_right.trans e.symm.subset).trans h2) (not_sub' nB f.2.2.1.symm)
    · rw [e] at h2
      exact absurd subset_union_left (not_sub' nA h2)
  · right
    rcases f'.cover h f.2.1 with h2 | h2 | h2 | h2
    · exact Subset.antisymm h1 h2
    · exact absurd (h1.trans h2) (not_sub' nC f'.2.2.1)
    · exact absurd ((subset_union_left.trans e.symm.subset).trans h2) (not_sub' nA f.2.2.1)
    · rw [e] at h2
      exact absurd subset_union_right (not_sub' nB h2)
  · exact absurd ((subset_union_right.trans e.subset).trans h1) (not_sub' nD f'.2.2.1.symm)
  · exact absurd (subset_union_left.trans e.subset) (not_sub' nC h1)

/-- **There are at most four edges to glue to.** So no probability in `cutAndGlue` is negative. -/
theorem card_places_le (h : IsCladogram S T) (D : Finset α) : (places T D).card ≤ 4 := by
  by_cases hs : ∃ s, Siblings T D s
  · obtain ⟨s, f⟩ := hs
    obtain ⟨p, q, hpq⟩ : ∃ p q : Finset α, ∀ a b, Siblings T a b → a ∪ b = s →
        a = p ∨ a = q := by
      by_cases h1 : ∃ p q, Siblings T p q ∧ p ∪ q = s
      · obtain ⟨p, q, h2, h3⟩ := h1
        exact ⟨p, q, fun a b h4 h5 => h2.half h4 h (h5.trans h3.symm)⟩
      · exact ⟨∅, ∅, fun a b h4 h5 => absurd ⟨a, b, h4, h5⟩ h1⟩
    obtain ⟨u, hu⟩ : ∃ u : Finset α, ∀ c, Siblings T (D ∪ s) c → c = u := by
      by_cases h1 : ∃ u, Siblings T (D ∪ s) u
      · obtain ⟨u, h2⟩ := h1
        exact ⟨u, fun c h3 => h3.unique h2 h⟩
      · exact ⟨∅, fun c h3 => absurd ⟨c, h3⟩ h1⟩
    have hsub : places T D ⊆ {p, q, u, s ∪ u} := by
      intro x hx
      rw [mem_insert, mem_insert, mem_insert, mem_singleton]
      obtain ⟨a, b, c, g, hk⟩ := exists_fork h hx
      rcases hk with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1] at f
        rcases hpq a b g.lower (g.upper.symm.unique f h) with h2 | h2
        · exact Or.inl (e2.trans h2)
        · exact Or.inr (Or.inl (e2.trans h2))
      · rw [e1] at f hu
        have h1 : b = s := g.lower.unique f h
        have h2 := g.upper
        rw [h1] at h2
        exact Or.inr (Or.inr (Or.inl (e2.trans (hu c h2))))
      · rw [e1] at f hu
        have h1 : a = s := g.lower.symm.unique f h
        have h2 := g.symm.upper
        rw [h1] at h2
        rw [e2, h1, hu c h2]
        exact Or.inr (Or.inr (Or.inr rfl))
    exact (card_le_card hsub).trans card_le_four
  · have h1 : places T D = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hs ?_
      obtain ⟨-, s, f, -⟩ := mem_places.1 hx
      exact ⟨s, f⟩
    rw [h1, card_empty]
    exact Nat.zero_le 4

/-! ### What the glued tree is -/

/-- What becomes of the cluster `B` when `D` is cut and glued to the edge of `x`. -/
def moved (D x B : Finset α) : Finset α :=
  if x ⊂ B \ D then B \ D ∪ D else B \ D

theorem mem_glue {Z : Finset α} : Z ∈ glue T D x ↔
    Z = x ∪ D ∨ (Z ∈ T ∧ Z ⊆ D) ∨ ∃ B ∈ T, B \ D ≠ ∅ ∧ moved D x B = Z := by
  rw [glue, mem_insert, mem_union, mem_filter, mem_image]
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨C, hC, e⟩
    obtain ⟨h1, B, hB, rfl⟩ := mem_prune.1 hC
    exact ⟨B, hB, h1, e⟩
  · rintro ⟨B, hB, h1, e⟩
    exact ⟨B \ D, mem_prune.2 ⟨h1, B, hB, rfl⟩, e⟩

/-- Clusters away from the place `P` of the move do not change. -/
theorem moved_eq {P : Finset α} (hDP : D ⊆ P) (hxP : x ⊆ P) (nx : x.Nonempty)
    (dx : Disjoint x D) (hB : P ⊂ B ∨ Disjoint B P ∨ (Disjoint B D ∧ ¬x ⊂ B)) :
    moved D x B = B := by
  have key : Disjoint B D ∧ ¬x ⊂ B → moved D x B = B := by
    rintro ⟨h1, h2⟩
    rw [moved, sdiff_eq_self_of_disjoint h1, if_neg h2]
  rcases hB with h1 | h1 | h1
  · have h2 : x ⊆ B \ D := fun z hz =>
      mem_sdiff.2 ⟨h1.subset (hxP hz), disjoint_left.1 dx hz⟩
    have h3 : x ≠ B \ D := by
      intro e
      obtain ⟨z, hz, hzP⟩ := exists_of_ssubset h1
      refine hzP (hxP ?_)
      rw [e]
      exact mem_sdiff.2 ⟨hz, fun hz' => hzP (hDP hz')⟩
    rw [moved, if_pos (h2.ssubset_of_ne h3), sdiff_union_of_subset (hDP.trans h1.subset)]
  · refine key ⟨h1.mono_right hDP, fun h2 => ?_⟩
    exact not_sub' nx (h1.symm.mono_left hxP) h2.subset
  · exact key h1

namespace Fork

/-- The common part of the three moves. -/
theorem glue_eq_of (f : Fork T a b c) (h : IsCladogram S T) (hDP : D ⊆ a ∪ b ∪ c)
    (hxP : x ⊆ a ∪ b ∪ c) (nx : x.Nonempty) (dx : Disjoint x D)
    (h1 : ∀ B, B ⊆ a ∨ B ⊆ b ∨ B ⊆ c → B ⊆ D ∨ (Disjoint B D ∧ ¬x ⊂ B))
    (h2 : ¬a ∪ b ⊆ D) (h3 : moved D x (a ∪ b) ∈ turn T a b c)
    (h4 : (x ∪ D = a ∪ c ∧ moved D x (a ∪ b ∪ c) = a ∪ b ∪ c) ∨
      (x ∪ D = a ∪ b ∪ c ∧ moved D x (a ∪ b ∪ c) = a ∪ c)) :
    glue T D x = turn T a b c := by
  have hPT : a ∪ b ∪ c ∈ turn T a b c := mem_turn.2 (Or.inr ⟨f.ne_P h, f.hP⟩)
  have hNT : a ∪ c ∈ turn T a b c := mem_turn.2 (Or.inl rfl)
  have hPD : (a ∪ b ∪ c) \ D ≠ ∅ := by
    obtain ⟨z, hz⟩ := nx
    have h5 : ((a ∪ b ∪ c) \ D).Nonempty :=
      ⟨z, mem_sdiff.2 ⟨hxP hz, disjoint_left.1 dx hz⟩⟩
    exact h5.ne_empty
  have small : ∀ B, B ⊆ a ∨ B ⊆ b ∨ B ⊆ c → B ⊆ D ∨ moved D x B = B := by
    intro B hB
    rcases h1 B hB with h5 | h5
    · exact Or.inl h5
    · exact Or.inr (moved_eq hDP hxP nx dx (Or.inr (Or.inr h5)))
  have stay : ∀ B ∈ T, B ≠ a ∪ b → B ≠ a ∪ b ∪ c → B ⊆ D ∨ moved D x B = B := by
    intro B hB e1 e2
    rcases f.cov h hB with h5 | h5 | h5 | h5 | h5 | h5
    · exact small B (Or.inl h5)
    · exact small B (Or.inr (Or.inl h5))
    · exact small B (Or.inr (Or.inr h5))
    · exact absurd h5 e1
    · exact Or.inr (moved_eq hDP hxP nx dx (Or.inl (h5.ssubset_of_ne (Ne.symm e2))))
    · exact Or.inr (moved_eq hDP hxP nx dx (Or.inr (Or.inl h5)))
  ext Z
  rw [mem_glue]
  constructor
  · rintro (e | ⟨hZ, hZD⟩ | ⟨B, hB, hne, e⟩)
    · rw [e]
      rcases h4 with h5 | h5
      · rw [h5.1]
        exact hNT
      · rw [h5.1]
        exact hPT
    · refine mem_turn.2 (Or.inr ⟨fun e => h2 ?_, hZ⟩)
      rw [← e]
      exact hZD
    · rw [← e]
      by_cases e1 : B = a ∪ b
      · rw [e1]
        exact h3
      by_cases e2 : B = a ∪ b ∪ c
      · rw [e2]
        rcases h4 with h5 | h5
        · rw [h5.2]
          exact hPT
        · rw [h5.2]
          exact hNT
      rcases stay B hB e1 e2 with h5 | h5
      · exact absurd (sdiff_eq_empty_iff_subset.2 h5) hne
      · rw [h5]
        exact mem_turn.2 (Or.inr ⟨e1, hB⟩)
  · intro hZ
    rcases mem_turn.1 hZ with e | ⟨e1, hZT⟩
    · rw [e]
      rcases h4 with h5 | h5
      · exact Or.inl h5.1.symm
      · exact Or.inr (Or.inr ⟨_, f.hP, hPD, h5.2⟩)
    · by_cases e2 : Z = a ∪ b ∪ c
      · rw [e2]
        rcases h4 with h5 | h5
        · exact Or.inr (Or.inr ⟨_, f.hP, hPD, h5.2⟩)
        · exact Or.inl h5.1.symm
      by_cases h5 : Z ⊆ D
      · exact Or.inr (Or.inl ⟨hZT, h5⟩)
      · exact Or.inr (Or.inr ⟨Z, hZT, fun h6 => h5 (sdiff_eq_empty_iff_subset.1 h6),
          (stay Z hZT e1 e2).resolve_left h5⟩)

/-- Cut `c` and glue it to `a`. -/
theorem glue_c (f : Fork T a b c) (h : IsCladogram S T) : glue T c a = turn T a b c := by
  have na := h.nonempty a f.ha
  have hs : a ⊂ a ∪ b := subset_union_left.ssubset_of_ne (f.ne_a h)
  have e1 : moved c a (a ∪ b) = a ∪ b ∪ c := by
    rw [moved, sdiff_eq_self_of_disjoint f.dabc, if_pos hs]
  have e2 : moved c a (a ∪ b ∪ c) = a ∪ b ∪ c := by
    rw [moved, union_sdiff_cancel_right f.dabc, if_pos hs]
  refine f.glue_eq_of h subset_union_right (subset_union_left.trans subset_union_left) na f.dac
    ?_ (fun h1 => not_sub' na f.dac (subset_union_left.trans h1)) ?_ (Or.inl ⟨rfl, e2⟩)
  · rintro B (h1 | h1 | h1)
    · exact Or.inr ⟨f.dac.mono_left h1, fun h2 => (h2.trans_subset h1).ne rfl⟩
    · exact Or.inr ⟨f.dbc.mono_left h1, fun h2 => not_sub' na f.dab (h2.subset.trans h1)⟩
    · exact Or.inl h1
  · rw [e1]
    exact mem_turn.2 (Or.inr ⟨f.ne_P h, f.hP⟩)

/-- Cut `a` and glue it to `c`. -/
theorem glue_a (f : Fork T a b c) (h : IsCladogram S T) : glue T a c = turn T a b c := by
  have nb := h.nonempty b f.hb
  have nc := h.nonempty c f.hc
  have hs : c ⊂ b ∪ c := subset_union_right.ssubset_of_ne fun e =>
    not_sub' nb f.dbc (subset_union_left.trans e.symm.subset)
  have hn : ¬c ⊂ b := fun h1 => not_sub' nc f.dbc.symm h1.subset
  have e1 : moved a c (a ∪ b) = b := by
    rw [moved, union_sdiff_cancel_left f.dab, if_neg hn]
  have e2 : moved a c (a ∪ b ∪ c) = a ∪ b ∪ c := by
    rw [union_assoc, moved, union_sdiff_cancel_left (disjoint_union_right.2 ⟨f.dab, f.dac⟩),
      if_pos hs, union_comm (b ∪ c) a]
  refine f.glue_eq_of h (subset_union_left.trans subset_union_left) subset_union_right nc
    f.dac.symm ?_ (fun h1 => not_sub' nb f.dab.symm (subset_union_right.trans h1)) ?_
    (Or.inl ⟨union_comm c a, e2⟩)
  · rintro B (h1 | h1 | h1)
    · exact Or.inl h1
    · exact Or.inr ⟨f.dab.symm.mono_left h1,
        fun h2 => not_sub' nc f.dbc.symm (h2.subset.trans h1)⟩
    · exact Or.inr ⟨f.dac.symm.mono_left h1, fun h2 => (h2.trans_subset h1).ne rfl⟩
  · rw [e1]
    exact mem_turn.2 (Or.inr ⟨f.ne_b h, f.hb⟩)

/-- Cut `b` and glue it to `a ∪ c`. -/
theorem glue_b (f : Fork T a b c) (h : IsCladogram S T) :
    glue T b (a ∪ c) = turn T a b c := by
  have na := h.nonempty a f.ha
  have nc := h.nonempty c f.hc
  have d : Disjoint (a ∪ c) b := disjoint_union_left.2 ⟨f.dab, f.dbc.symm⟩
  have hn : ¬a ∪ c ⊂ a := fun h1 =>
    not_sub' nc f.dac.symm (subset_union_right.trans h1.subset)
  have hn' : ¬a ∪ c ⊂ a ∪ c := fun h1 => h1.ne rfl
  have e0 : a ∪ b ∪ c = a ∪ c ∪ b := union_right_comm a b c
  have e1 : moved b (a ∪ c) (a ∪ b) = a := by
    rw [moved, union_sdiff_cancel_right f.dab, if_neg hn]
  have e2 : moved b (a ∪ c) (a ∪ b ∪ c) = a ∪ c := by
    rw [e0, moved, union_sdiff_cancel_right d, if_neg hn']
  refine f.glue_eq_of h (subset_union_right.trans subset_union_left)
    (union_subset (subset_union_left.trans subset_union_left) subset_union_right)
    (na.mono subset_union_left) d ?_
    (fun h1 => not_sub' na f.dab (subset_union_left.trans h1)) ?_ (Or.inr ⟨e0.symm, e2⟩)
  · rintro B (h1 | h1 | h1)
    · exact Or.inr ⟨f.dab.mono_left h1, fun h2 =>
        not_sub' nc f.dac.symm ((subset_union_right.trans h2.subset).trans h1)⟩
    · exact Or.inl h1
    · exact Or.inr ⟨f.dbc.symm.mono_left h1, fun h2 =>
        not_sub' na f.dac ((subset_union_left.trans h2.subset).trans h1)⟩
  · rw [e1]
    exact mem_turn.2 (Or.inr ⟨f.ne_a h, f.ha⟩)

end Fork

theorem exists_fork_glue (h : IsCladogram S T) (hx : x ∈ places T D) :
    ∃ a b c, Fork T a b c ∧ glue T D x = turn T a b c ∧
      ((D = c ∧ x = a) ∨ (D = a ∧ x = c) ∨ (D = b ∧ x = a ∪ c)) := by
  obtain ⟨a, b, c, f, hk⟩ := exists_fork h hx
  refine ⟨a, b, c, f, ?_, hk⟩
  rcases hk with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
    exact f.glue_c h
  · rw [e1, e2]
    exact f.glue_a h
  · rw [e1, e2]
    exact f.glue_b h

end SlowWalksOnTriangulations
