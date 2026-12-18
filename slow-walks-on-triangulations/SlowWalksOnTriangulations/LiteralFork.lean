/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Statements
public import SlowWalksOnTriangulations.CladoSplit

/-!
# Forks: the places at which a cladogram can be changed

A cladogram with `m + 1` leaves has `2 m + 1` clusters (`IsCladogram.card_eq`). At a fork, that is
where `a` and `b` are siblings and `a ∪ b` and `c` are siblings, the cluster `a ∪ b` can be replaced
by `a ∪ c`, and this gives a cladogram again (`Fork.isCladogram_turn`).
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset

variable {α : Type*} [DecidableEq α]

/-- A cladogram with `m + 1` leaves has `2 m + 1` clusters. -/
theorem IsCladogram.card_eq (m : ℕ) : ∀ {S : Finset α} {T : Finset (Finset α)}, S.card = m + 1 →
    IsCladogram S T → T.card = 2 * m + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S T hS h
  rcases m with _ | m
  · obtain ⟨y, rfl⟩ := card_eq_one.1 hS
    have h1 := mem_clads.2 h
    rw [clads_singleton, mem_singleton] at h1
    rw [h1, card_singleton]
  · obtain ⟨x, hx⟩ := card_pos.1 (show 0 < S.card by omega)
    have hne : S ≠ {x} := by
      intro e
      rw [e, card_singleton] at hS
      omega
    obtain ⟨A, hxA, hA, hB⟩ := h.exists_split hx hne
    have n₁ := h.nonempty A hA
    have hAS := h.subset A hA
    have c0 : 0 < A.card := card_pos.2 n₁
    have c1 : 0 < (S \ A).card := card_pos.2 (h.nonempty _ hB)
    have c2 : (S \ A).card + A.card = S.card := card_sdiff_add_card_eq_card hAS
    have e1 : (low A T).card = 2 * (A.card - 1) + 1 :=
      ih (A.card - 1) (by omega) (by omega) (h.isCladogram_low hA)
    have e2 : (low (S \ A) T).card = 2 * ((S \ A).card - 1) + 1 :=
      ih ((S \ A).card - 1) (by omega) (by omega) (h.isCladogram_low hB)
    have d1 : Disjoint (low A T) (low (S \ A) T) := disjoint_left.2 fun C h1 h2 =>
      not_subset_both (h.nonempty C (mem_low.1 h1).1) (mem_low.1 h1).2 (mem_low.1 h2).2
    have d2 : S ∉ low A T ∪ low (S \ A) T := by
      intro h1
      rcases mem_union.1 h1 with h1 | h1
      · exact hxA ((mem_low.1 h1).2 hx)
      · obtain ⟨y, hy⟩ := n₁
        exact (mem_sdiff.1 ((mem_low.1 h1).2 (hAS hy))).2 hy
    have e3 : T.card = (low A T).card + (low (S \ A) T).card + 1 := by
      rw [← card_union_of_disjoint d1, ← card_insert_of_notMem d2, h.join_low hA hB]
    omega

variable {S : Finset α} {T : Finset (Finset α)} {A B C D a b c s x : Finset α}

omit [DecidableEq α] in
/-- A nonempty set does not lie in a set that is disjoint from it. -/
theorem not_sub' (nA : A.Nonempty) (h : Disjoint A B) : ¬A ⊆ B := fun h' => by
  obtain ⟨y, hy⟩ := nA
  exact disjoint_left.1 h hy (h' hy)

namespace Siblings

theorem symm (h : Siblings T A B) : Siblings T B A :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [union_comm]; exact h.2.2.2⟩

/-- Where a cluster can lie when `A` and `B` are siblings. -/
theorem cover (f : Siblings T A B) (h : IsCladogram S T) (hC : C ∈ T) :
    C ⊆ A ∨ C ⊆ B ∨ A ∪ B ⊆ C ∨ Disjoint C (A ∪ B) := by
  obtain ⟨hA, hB, -, hP⟩ := f
  rcases h.nested C hC A hA with h1 | h1 | h1
  · exact Or.inl h1
  · rcases h.nested C hC B hB with h2 | h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl (union_subset h1 h2)))
    · rcases h.nested C hC _ hP with h3 | h3 | h3
      · refine Or.inl fun z hz => ?_
        exact (mem_union.1 (h3 hz)).resolve_right (disjoint_left.1 h2 hz)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h3))
  · rcases h.nested C hC _ hP with h3 | h3 | h3
    · refine Or.inr (Or.inl fun z hz => ?_)
      exact (mem_union.1 (h3 hz)).resolve_left (disjoint_left.1 h1 hz)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h3))

/-- A cluster with a sibling is not the set of all leaves. -/
theorem ne_top (f : Siblings T A B) (h : IsCladogram S T) : A ≠ S := by
  intro e
  refine not_sub' (h.nonempty B f.2.1) f.2.2.1.symm ?_
  rw [e]
  exact h.subset B f.2.1

end Siblings

/-- `a` and `b` are siblings, and `a ∪ b` and `c` are siblings: at such a place `a ∪ b` can be
replaced by `a ∪ c`. -/
structure Fork (T : Finset (Finset α)) (a b c : Finset α) : Prop where
  lower : Siblings T a b
  upper : Siblings T (a ∪ b) c

/-- The family in which `a ∪ b` is replaced by `a ∪ c`. -/
def turn (T : Finset (Finset α)) (a b c : Finset α) : Finset (Finset α) :=
  insert (a ∪ c) (T.erase (a ∪ b))

theorem mem_turn : C ∈ turn T a b c ↔ C = a ∪ c ∨ C ≠ a ∪ b ∧ C ∈ T := by
  rw [turn, mem_insert, mem_erase]

namespace Fork

theorem ha (f : Fork T a b c) : a ∈ T := f.lower.1

theorem hb (f : Fork T a b c) : b ∈ T := f.lower.2.1

theorem hc (f : Fork T a b c) : c ∈ T := f.upper.2.1

theorem hD (f : Fork T a b c) : a ∪ b ∈ T := f.upper.1

theorem hP (f : Fork T a b c) : a ∪ b ∪ c ∈ T := f.upper.2.2.2

theorem dab (f : Fork T a b c) : Disjoint a b := f.lower.2.2.1

theorem dabc (f : Fork T a b c) : Disjoint (a ∪ b) c := f.upper.2.2.1

theorem dac (f : Fork T a b c) : Disjoint a c := (disjoint_union_left.1 f.dabc).1

theorem dbc (f : Fork T a b c) : Disjoint b c := (disjoint_union_left.1 f.dabc).2

theorem symm (f : Fork T a b c) : Fork T b a c :=
  ⟨f.lower.symm, by rw [union_comm]; exact f.upper⟩

theorem cov (f : Fork T a b c) (h : IsCladogram S T) (hC : C ∈ T) :
    C ⊆ a ∨ C ⊆ b ∨ C ⊆ c ∨ C = a ∪ b ∨ a ∪ b ∪ c ⊆ C ∨ Disjoint C (a ∪ b ∪ c) := by
  rcases f.upper.cover h hC with h1 | h1 | h1 | h1
  · rcases f.lower.cover h hC with h2 | h2 | h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Subset.antisymm h1 h2))))
    · exact absurd h1 (not_sub' (h.nonempty C hC) h2)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))

theorem not_nested (f : Fork T a b c) (h : IsCladogram S T) : ¬Nested (a ∪ c) (a ∪ b) := by
  rintro (h1 | h1 | h1)
  · exact not_sub' (h.nonempty c f.hc) f.dabc.symm (subset_union_right.trans h1)
  · exact not_sub' (h.nonempty b f.hb) (disjoint_union_right.2 ⟨f.dab.symm, f.dbc⟩)
      (subset_union_right.trans h1)
  · exact not_sub' (h.nonempty a f.ha) (disjoint_union_left.1 h1).1 subset_union_left

theorem nested_new (f : Fork T a b c) (h : IsCladogram S T) (hC : C ∈ T) (hne : C ≠ a ∪ b) :
    Nested (a ∪ c) C := by
  have hs : a ∪ c ⊆ a ∪ b ∪ c :=
    union_subset (subset_union_left.trans subset_union_left) subset_union_right
  rcases f.cov h hC with h1 | h1 | h1 | h1 | h1 | h1
  · exact Or.inr (Or.inl (h1.trans subset_union_left))
  · exact Or.inr (Or.inr (disjoint_union_left.2
      ⟨f.dab.mono_right h1, f.dbc.symm.mono_right h1⟩))
  · exact Or.inr (Or.inl (h1.trans subset_union_right))
  · exact absurd h1 hne
  · exact Or.inl (hs.trans h1)
  · exact Or.inr (Or.inr (h1.symm.mono_left hs))

theorem ne_a (f : Fork T a b c) (h : IsCladogram S T) : a ≠ a ∪ b := fun e =>
  not_sub' (h.nonempty b f.hb) f.dab.symm (subset_union_right.trans e.symm.subset)

theorem ne_b (f : Fork T a b c) (h : IsCladogram S T) : b ≠ a ∪ b := fun e =>
  not_sub' (h.nonempty a f.ha) f.dab (subset_union_left.trans e.symm.subset)

theorem ne_c (f : Fork T a b c) (h : IsCladogram S T) : c ≠ a ∪ b := fun e =>
  not_sub' (h.nonempty a f.ha) f.dac (subset_union_left.trans e.symm.subset)

theorem ne_P (f : Fork T a b c) (h : IsCladogram S T) : a ∪ b ∪ c ≠ a ∪ b := fun e =>
  not_sub' (h.nonempty c f.hc) f.dabc.symm (subset_union_right.trans e.subset)

/-- **The exchange gives a cladogram again.** -/
theorem isCladogram_turn (f : Fork T a b c) (h : IsCladogram S T) :
    IsCladogram S (turn T a b c) where
  subset C hC := by
    rcases mem_turn.1 hC with e | hC
    · rw [e]
      exact union_subset (h.subset a f.ha) (h.subset c f.hc)
    · exact h.subset C hC.2
  nonempty C hC := by
    rcases mem_turn.1 hC with e | hC
    · rw [e]
      exact (h.nonempty a f.ha).mono subset_union_left
    · exact h.nonempty C hC.2
  nested C hC E hE := by
    rcases mem_turn.1 hC with e | hC
    · rcases mem_turn.1 hE with e' | hE
      · rw [e, e']
        exact Or.inl Subset.rfl
      · rw [e]
        exact f.nested_new h hE.2 hE.1
    · rcases mem_turn.1 hE with e' | hE
      · rw [e']
        exact (f.nested_new h hC.2 hC.1).symm
      · exact h.nested C hC.2 E hE.2
  maximal A hAS nA hn := by
    by_cases e : A = a ∪ c
    · exact mem_turn.2 (Or.inl e)
    have hN : Nested A (a ∪ c) := hn _ (mem_turn.2 (Or.inl rfl))
    have hT : ∀ B ∈ T, B ≠ a ∪ b → Nested A B := fun B hB hne =>
      hn B (mem_turn.2 (Or.inr ⟨hne, hB⟩))
    have key : Nested A (a ∪ b) := by
      rcases hT _ f.hP (f.ne_P h) with h1 | h1 | h1
      · rcases hT c f.hc (f.ne_c h) with h2 | h2 | h2
        · exact Or.inr (Or.inr (f.dabc.mono_right h2).symm)
        · rcases hN with h3 | h3 | h3
          · rcases hT a f.ha (f.ne_a h) with h4 | h4 | h4
            · exact Or.inl (h4.trans subset_union_left)
            · exact absurd (Subset.antisymm h3 (union_subset h4 h2)) e
            · have h5 : A ⊆ c := by
                intro z hz
                exact (mem_union.1 (h3 hz)).resolve_left (disjoint_left.1 h4 hz)
              exact Or.inr (Or.inr (f.dabc.mono_right h5).symm)
          · rcases hT b f.hb (f.ne_b h) with h4 | h4 | h4
            · exact Or.inl (h4.trans subset_union_right)
            · exact Or.inr (Or.inl (union_subset (subset_union_left.trans h3) h4))
            · have h5 : A ⊆ a ∪ c := by
                intro z hz
                rcases mem_union.1 (h1 hz) with h6 | h6
                · exact mem_union_left _
                    ((mem_union.1 h6).resolve_right (disjoint_left.1 h4 hz))
                · exact mem_union_right _ h6
              exact absurd (Subset.antisymm h5 h3) e
          · exact absurd subset_union_right (not_sub' (h.nonempty c f.hc) (h3.mono_left h2))
        · have h5 : A ⊆ a ∪ b := by
            intro z hz
            exact (mem_union.1 (h1 hz)).resolve_right (disjoint_left.1 h2 hz)
          exact Or.inl h5
      · exact Or.inr (Or.inl (subset_union_left.trans h1))
      · exact Or.inr (Or.inr (disjoint_union_right.1 h1).1)
    refine mem_turn.2 (Or.inr ⟨fun e' => f.not_nested h ?_, h.maximal A hAS nA fun B hB => ?_⟩)
    · rw [← e']
      exact hN.symm
    · by_cases e' : B = a ∪ b
      · rw [e']
        exact key
      · exact hT B hB e'

theorem new_notMem (f : Fork T a b c) (h : IsCladogram S T) : a ∪ c ∉ T := fun h' =>
  f.not_nested h (h.nested _ h' _ f.hD)

/-- The three branches at a fork are determined by the cluster that goes and the one that comes. -/
theorem parts_eq (f : Fork T a b c) :
    a = (a ∪ b) ∩ (a ∪ c) ∧ b = (a ∪ b) \ (a ∪ c) ∧ c = (a ∪ c) \ (a ∪ b) := by
  have h1 : ∀ z, z ∈ a → z ∉ b := fun z hz => disjoint_left.1 f.dab hz
  have h2 : ∀ z, z ∈ a → z ∉ c := fun z hz => disjoint_left.1 f.dac hz
  have h3 : ∀ z, z ∈ b → z ∉ c := fun z hz => disjoint_left.1 f.dbc hz
  refine ⟨?_, ?_, ?_⟩
  · ext z
    have := h3 z
    rw [mem_inter, mem_union, mem_union]
    tauto
  · ext z
    have := h1 z
    have := h3 z
    rw [mem_sdiff, mem_union, mem_union]
    tauto
  · ext z
    have := h2 z
    have := h3 z
    rw [mem_sdiff, mem_union, mem_union]
    tauto

/-- Two forks with the same exchange are the same. -/
theorem unique {a' b' c' : Finset α} (f : Fork T a b c) (f' : Fork T a' b' c')
    (h : IsCladogram S T) (e : turn T a b c = turn T a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  have e1 : a ∪ b = a' ∪ b' := by
    by_contra hne
    have h1 : a ∪ b ∈ turn T a' b' c' := mem_turn.2 (Or.inr ⟨hne, f.hD⟩)
    rw [← e] at h1
    rcases mem_turn.1 h1 with h2 | h2
    · refine f.new_notMem h ?_
      rw [← h2]
      exact f.hD
    · exact h2.1 rfl
  have e2 : a ∪ c = a' ∪ c' := by
    have h1 : a ∪ c ∈ turn T a b c := mem_turn.2 (Or.inl rfl)
    rw [e] at h1
    exact (mem_turn.1 h1).resolve_right fun h2 => f.new_notMem h h2.2
  obtain ⟨p1, p2, p3⟩ := f.parts_eq
  obtain ⟨q1, q2, q3⟩ := f'.parts_eq
  rw [e1, e2] at p1 p2 p3
  exact ⟨p1.trans q1.symm, p2.trans q2.symm, p3.trans q3.symm⟩

end Fork

end SlowWalksOnTriangulations
