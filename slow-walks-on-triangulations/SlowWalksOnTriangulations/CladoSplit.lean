/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Statements
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Splitting a cladogram at the root

A cladogram on at least two leaves consists of the set of all leaves and of one cladogram on each of
the two halves. If one leaf `x` is marked, the half without `x` can be any nonempty set that does not
contain `x`; so sums over all cladograms become sums over such sets and over two smaller cladograms
(`sum_clads`).
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset

section Basic

variable {α : Type*}

theorem Nested.symm {A B : Finset α} (h : Nested A B) : Nested B A := by
  rcases h with h1 | h1 | h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h1
  · exact Or.inr (Or.inr h1.symm)

theorem IsCladogram.self_mem {S : Finset α} {T : Finset (Finset α)} (h : IsCladogram S T)
    (hS : S.Nonempty) : S ∈ T :=
  h.maximal S Subset.rfl hS fun B hB => Or.inr (Or.inl (h.subset B hB))

theorem IsCladogram.singleton_mem {S : Finset α} {T : Finset (Finset α)} (h : IsCladogram S T)
    {x : α} (hx : x ∈ S) : {x} ∈ T := by
  refine h.maximal {x} (singleton_subset_iff.2 hx) (singleton_nonempty x) fun B _ => ?_
  by_cases hxB : x ∈ B
  · exact Or.inl (singleton_subset_iff.2 hxB)
  · exact Or.inr (Or.inr (disjoint_singleton_left.2 hxB))

open Classical in
/-- All cladograms on the set `S` of leaves. -/
noncomputable def clads (S : Finset α) : Finset (Finset (Finset α)) :=
  S.powerset.powerset.filter fun T => IsCladogram S T

theorem mem_clads {S : Finset α} {T : Finset (Finset α)} : T ∈ clads S ↔ IsCladogram S T := by
  classical
  rw [clads, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_powerset.2 fun C hC => mem_powerset.2 (h.subset C hC), h⟩⟩

theorem clads_singleton (x : α) : clads ({x} : Finset α) = {{{x}}} := by
  have key : ∀ C : Finset α, C ⊆ {x} → C.Nonempty → C = {x} := fun C h1 h2 =>
    (subset_singleton_iff.1 h1).resolve_left h2.ne_empty
  ext T
  rw [mem_clads, mem_singleton]
  constructor
  · intro h
    ext C
    rw [mem_singleton]
    constructor
    · exact fun hC => key C (h.subset C hC) (h.nonempty C hC)
    · rintro rfl
      exact h.self_mem (singleton_nonempty x)
  · rintro rfl
    refine ⟨fun C hC => ?_, fun C hC => ?_, fun C hC D hD => ?_, fun C h1 h2 _ => ?_⟩
    · rw [mem_singleton.1 hC]
    · rw [mem_singleton.1 hC]
      exact singleton_nonempty x
    · rw [mem_singleton.1 hC, mem_singleton.1 hD]
      exact Or.inl Subset.rfl
    · exact mem_singleton.2 (key C h1 h2)

end Basic

variable {α : Type*} [DecidableEq α]

/-- The clusters inside `A`. -/
def low (A : Finset α) (T : Finset (Finset α)) : Finset (Finset α) :=
  T.filter fun C => C ⊆ A

theorem mem_low {A C : Finset α} {T : Finset (Finset α)} : C ∈ low A T ↔ C ∈ T ∧ C ⊆ A := by
  rw [low, mem_filter]

namespace IsCladogram

variable {S : Finset α} {T : Finset (Finset α)}

/-- If `A` and `S \ A` are clusters, every other cluster lies in one of them. -/
theorem cases_of_split (h : IsCladogram S T) {A C : Finset α} (hA : A ∈ T) (hB : S \ A ∈ T)
    (hC : C ∈ T) : C = S ∨ C ⊆ A ∨ C ⊆ S \ A := by
  have hCS := h.subset C hC
  rcases h.nested C hC A hA with h1 | h1 | h1
  · exact Or.inr (Or.inl h1)
  · rcases h.nested C hC _ hB with h2 | h2 | h2
    · obtain ⟨y, hy⟩ := h.nonempty A hA
      exact absurd hy (mem_sdiff.1 (h2 (h1 hy))).2
    · refine Or.inl (Subset.antisymm hCS fun y hy => ?_)
      by_cases hyA : y ∈ A
      · exact h1 hyA
      · exact h2 (mem_sdiff.2 ⟨hy, hyA⟩)
    · refine Or.inr (Or.inl fun y hy => ?_)
      by_contra hyA
      exact disjoint_left.1 h2 hy (mem_sdiff.2 ⟨hCS hy, hyA⟩)
  · exact Or.inr (Or.inr fun y hy => mem_sdiff.2 ⟨hCS hy, disjoint_left.1 h1 hy⟩)

/-- The split at the root; `A` is the half without `x`. -/
theorem exists_split (h : IsCladogram S T) {x : α} (hx : x ∈ S) (hS : S ≠ {x}) :
    ∃ A, x ∉ A ∧ A ∈ T ∧ S \ A ∈ T := by
  have hne : (T.filter fun C => x ∈ C ∧ C ≠ S).Nonempty :=
    ⟨{x}, mem_filter.2 ⟨h.singleton_mem hx, mem_singleton_self x, hS.symm⟩⟩
  obtain ⟨B, hB, hmax⟩ := exists_max_image _ card hne
  obtain ⟨hBT, hxB, hBS⟩ := mem_filter.1 hB
  have hBsub := h.subset B hBT
  have hlow : ∀ C ∈ T, C ≠ S → C ⊆ B ∨ C ⊆ S \ B := by
    intro C hC hCS
    by_cases hxC : x ∈ C
    · left
      rcases h.nested C hC B hBT with h1 | h1 | h1
      · exact h1
      · have h2 := hmax C (mem_filter.2 ⟨hC, hxC, hCS⟩)
        exact (eq_of_subset_of_card_le h1 h2).symm.subset
      · exact absurd hxB (disjoint_left.1 h1 hxC)
    · rcases h.nested C hC B hBT with h1 | h1 | h1
      · exact Or.inl h1
      · exact absurd (h1 hxB) hxC
      · exact Or.inr fun y hy => mem_sdiff.2 ⟨h.subset C hC hy, disjoint_left.1 h1 hy⟩
  have hAT : S \ B ∈ T := by
    refine h.maximal _ sdiff_subset
      (sdiff_nonempty.2 fun h' => hBS (Subset.antisymm hBsub h')) fun C hC => ?_
    by_cases hCS : C = S
    · rw [hCS]
      exact Or.inl sdiff_subset
    · rcases hlow C hC hCS with h1 | h1
      · exact Or.inr (Or.inr (disjoint_left.2 fun y hy hyC => (mem_sdiff.1 hy).2 (h1 hyC)))
      · exact Or.inr (Or.inl h1)
  refine ⟨S \ B, fun hx' => (mem_sdiff.1 hx').2 hxB, hAT, ?_⟩
  rwa [Finset.sdiff_sdiff_eq_self hBsub]

/-- The split at the root is unique. -/
theorem split_unique (h : IsCladogram S T) {x : α} (hx : x ∈ S) {A A' : Finset α} (hA : A ∈ T)
    (hB : S \ A ∈ T) (hxA : x ∉ A) (hA' : A' ∈ T) (hB' : S \ A' ∈ T) (hxA' : x ∉ A') : A' = A := by
  have key : ∀ C C' : Finset α, C ∈ T → S \ C ∈ T → x ∉ C → C' ∈ T → S \ C' ∈ T → x ∉ C' →
      C ⊆ C' := by
    intro C C' h1 h2 h3 h4 h5 h6
    rcases h.cases_of_split h1 h2 h5 with h7 | h7 | h7
    · obtain ⟨y, hy⟩ := h.nonempty C' h4
      have hyS := h.subset C' h4 hy
      rw [← h7] at hyS
      exact absurd hy (mem_sdiff.1 hyS).2
    · exact absurd (h7 (mem_sdiff.2 ⟨hx, h6⟩)) h3
    · intro y hy
      by_contra hy'
      exact (mem_sdiff.1 (h7 (mem_sdiff.2 ⟨h.subset C h1 hy, hy'⟩))).2 hy
  exact Subset.antisymm (key A' A hA' hB' hxA' hA hB hxA) (key A A' hA hB hxA hA' hB' hxA')

/-- The clusters inside a cluster form a cladogram. -/
theorem isCladogram_low (h : IsCladogram S T) {A : Finset α} (hA : A ∈ T) :
    IsCladogram A (low A T) where
  subset C hC := (mem_low.1 hC).2
  nonempty C hC := h.nonempty C (mem_low.1 hC).1
  nested C hC D hD := h.nested C (mem_low.1 hC).1 D (mem_low.1 hD).1
  maximal C hCA hC hn := by
    refine mem_low.2 ⟨h.maximal C (hCA.trans (h.subset A hA)) hC fun B hB => ?_, hCA⟩
    rcases h.nested B hB A hA with h1 | h1 | h1
    · exact hn B (mem_low.2 ⟨hB, h1⟩)
    · exact Or.inl (hCA.trans h1)
    · exact Or.inr (Or.inr (disjoint_left.2 fun y hy hyB => disjoint_left.1 h1 hyB (hCA hy)))

/-- A cladogram is put together again from its two halves. -/
theorem join_low (h : IsCladogram S T) {A : Finset α} (hA : A ∈ T) (hB : S \ A ∈ T) :
    insert S (low A T ∪ low (S \ A) T) = T := by
  ext C
  rw [mem_insert, mem_union, mem_low, mem_low]
  constructor
  · rintro (rfl | h1 | h1)
    · obtain ⟨y, hy⟩ := h.nonempty A hA
      exact h.self_mem ⟨y, h.subset A hA hy⟩
    · exact h1.1
    · exact h1.1
  · intro hC
    rcases h.cases_of_split hA hB hC with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨hC, h1⟩)
    · exact Or.inr (Or.inr ⟨hC, h1⟩)

end IsCladogram

section Join

variable {S A : Finset α} {T₁ T₂ : Finset (Finset α)}

theorem not_subset_both {C : Finset α} (hC : C.Nonempty) (h₁ : C ⊆ A) (h₂ : C ⊆ S \ A) : False := by
  obtain ⟨y, hy⟩ := hC
  exact (mem_sdiff.1 (h₂ hy)).2 (h₁ hy)

/-- Two cladograms on the halves give a cladogram. -/
theorem isCladogram_join (hA : A ⊆ S) (h₁ : IsCladogram A T₁) (h₂ : IsCladogram (S \ A) T₂)
    (n₁ : A.Nonempty) (n₂ : (S \ A).Nonempty) : IsCladogram S (insert S (T₁ ∪ T₂)) where
  subset C hC := by
    rcases mem_insert.1 hC with rfl | hC
    · exact Subset.rfl
    · rcases mem_union.1 hC with hC | hC
      · exact (h₁.subset C hC).trans hA
      · exact (h₂.subset C hC).trans sdiff_subset
  nonempty C hC := by
    rcases mem_insert.1 hC with rfl | hC
    · exact n₁.mono hA
    · rcases mem_union.1 hC with hC | hC
      · exact h₁.nonempty C hC
      · exact h₂.nonempty C hC
  nested C hC D hD := by
    have hsub : ∀ E ∈ T₁ ∪ T₂, E ⊆ S := by
      intro E hE
      rcases mem_union.1 hE with hE | hE
      · exact (h₁.subset E hE).trans hA
      · exact (h₂.subset E hE).trans sdiff_subset
    have hdis : ∀ E ∈ T₁, ∀ F ∈ T₂, Disjoint E F := fun E hE F hF =>
      disjoint_left.2 fun y hy hy' => (mem_sdiff.1 (h₂.subset F hF hy')).2 (h₁.subset E hE hy)
    rcases mem_insert.1 hC with rfl | hC
    · rcases mem_insert.1 hD with rfl | hD
      · exact Or.inl Subset.rfl
      · exact Or.inr (Or.inl (hsub D hD))
    · rcases mem_insert.1 hD with hDS | hD
      · rw [hDS]
        exact Or.inl (hsub C hC)
      · rcases mem_union.1 hC with hC | hC
        · rcases mem_union.1 hD with hD | hD
          · exact h₁.nested C hC D hD
          · exact Or.inr (Or.inr (hdis C hC D hD))
        · rcases mem_union.1 hD with hD | hD
          · exact Or.inr (Or.inr (hdis D hD C hC).symm)
          · exact h₂.nested C hC D hD
  maximal C hCS hC hn := by
    have mem₁ : ∀ E ∈ T₁, E ∈ insert S (T₁ ∪ T₂) := fun E hE =>
      mem_insert_of_mem (mem_union_left _ hE)
    have mem₂ : ∀ E ∈ T₂, E ∈ insert S (T₁ ∪ T₂) := fun E hE =>
      mem_insert_of_mem (mem_union_right _ hE)
    have c₁ : C ⊆ A → C ∈ insert S (T₁ ∪ T₂) := fun h =>
      mem₁ C (h₁.maximal C h hC fun B hB => hn B (mem₁ B hB))
    have c₂ : C ⊆ S \ A → C ∈ insert S (T₁ ∪ T₂) := fun h =>
      mem₂ C (h₂.maximal C h hC fun B hB => hn B (mem₂ B hB))
    rcases hn A (mem₁ A (h₁.self_mem n₁)) with h | h | h
    · exact c₁ h
    · rcases hn _ (mem₂ _ (h₂.self_mem n₂)) with h' | h' | h'
      · exact c₂ h'
      · have : C = S := by
          refine Subset.antisymm hCS fun y hy => ?_
          by_cases hyA : y ∈ A
          · exact h hyA
          · exact h' (mem_sdiff.2 ⟨hy, hyA⟩)
        rw [this]
        exact mem_insert_self _ _
      · refine c₁ fun y hy => ?_
        by_contra hyA
        exact disjoint_left.1 h' hy (mem_sdiff.2 ⟨hCS hy, hyA⟩)
    · exact c₂ fun y hy => mem_sdiff.2 ⟨hCS hy, disjoint_left.1 h hy⟩

theorem low_join_left (h₁ : IsCladogram A T₁) (h₂ : IsCladogram (S \ A) T₂)
    (n₂ : (S \ A).Nonempty) : low A (insert S (T₁ ∪ T₂)) = T₁ := by
  ext C
  rw [mem_low, mem_insert, mem_union]
  constructor
  · rintro ⟨rfl | h | h, hCA⟩
    · obtain ⟨y, hy⟩ := n₂
      exact absurd (hCA (mem_sdiff.1 hy).1) (mem_sdiff.1 hy).2
    · exact h
    · exact (not_subset_both (h₂.nonempty C h) hCA (h₂.subset C h)).elim
  · exact fun h => ⟨Or.inr (Or.inl h), h₁.subset C h⟩

/-- Inside a cluster of the second half the join looks like the second half. -/
theorem low_join_right (h₁ : IsCladogram A T₁) (hA : A ⊆ S) (n₁ : A.Nonempty) {D : Finset α}
    (hD : D ⊆ S \ A) : low D (insert S (T₁ ∪ T₂)) = low D T₂ := by
  ext C
  rw [mem_low, mem_low, mem_insert, mem_union]
  constructor
  · rintro ⟨rfl | h | h, hCD⟩
    · exact (not_subset_both n₁ Subset.rfl (hA.trans (hCD.trans hD))).elim
    · exact (not_subset_both (h₁.nonempty C h) (h₁.subset C h) (hCD.trans hD)).elim
    · exact ⟨h, hCD⟩
  · exact fun h => ⟨Or.inr (Or.inr h.1), h.2⟩

theorem low_self (h₂ : IsCladogram S T₂) : low S T₂ = T₂ := by
  ext C
  rw [mem_low]
  exact ⟨fun h => h.1, fun h => ⟨h, h₂.subset C h⟩⟩

end Join

section Sums

theorem mem_parts {S A : Finset α} {x : α} :
    A ∈ (S.erase x).powerset.erase ∅ ↔ A.Nonempty ∧ A ⊆ S ∧ x ∉ A := by
  rw [mem_erase, mem_powerset, nonempty_iff_ne_empty]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.trans (erase_subset x S), fun h => (mem_erase.1 (h2 h)).1 rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun y hy => mem_erase.2 ⟨fun e => h3 (e ▸ hy), h2 hy⟩⟩

/-- **Splitting at the root,** with a marked leaf `x`. -/
theorem sum_clads {M : Type*} [AddCommMonoid M] {S : Finset α} {x : α} (hx : x ∈ S)
    (hS : S ≠ {x}) (G : Finset (Finset α) → M) :
    ∑ T ∈ clads S, G T = ∑ A ∈ (S.erase x).powerset.erase ∅,
      ∑ T₁ ∈ clads A, ∑ T₂ ∈ clads (S \ A), G (insert S (T₁ ∪ T₂)) := by
  have h1 : ∀ T ∈ clads S, G T = ∑ A ∈ (S.erase x).powerset.erase ∅,
      if A ∈ T ∧ S \ A ∈ T then G T else 0 := by
    intro T hT
    have hT' := mem_clads.1 hT
    obtain ⟨A, hxA, hA, hB⟩ := hT'.exists_split hx hS
    have hAP : A ∈ (S.erase x).powerset.erase ∅ :=
      mem_parts.2 ⟨hT'.nonempty A hA, hT'.subset A hA, hxA⟩
    rw [sum_eq_single A, if_pos ⟨hA, hB⟩]
    · intro A' hA' hne
      refine if_neg fun h => hne ?_
      exact hT'.split_unique hx hA hB hxA h.1 h.2 (mem_parts.1 hA').2.2
    · exact fun e => absurd hAP e
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨n₁, hAS, hxA⟩ := mem_parts.1 hA
  have n₂ : (S \ A).Nonempty := ⟨x, mem_sdiff.2 ⟨hx, hxA⟩⟩
  rw [← sum_filter, ← sum_product']
  refine sum_nbij' (fun T => (low A T, low (S \ A) T)) (fun p => insert S (p.1 ∪ p.2)) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨h2, h3, h4⟩ := mem_filter.1 hT
    exact mem_product.2 ⟨mem_clads.2 ((mem_clads.1 h2).isCladogram_low h3),
      mem_clads.2 ((mem_clads.1 h2).isCladogram_low h4)⟩
  · rintro ⟨T₁, T₂⟩ hp
    have h₁ : IsCladogram A T₁ := mem_clads.1 (mem_product.1 hp).1
    have h₂ : IsCladogram (S \ A) T₂ := mem_clads.1 (mem_product.1 hp).2
    exact mem_filter.2 ⟨mem_clads.2 (isCladogram_join hAS h₁ h₂ n₁ n₂),
      mem_insert_of_mem (mem_union_left _ (h₁.self_mem n₁)),
      mem_insert_of_mem (mem_union_right _ (h₂.self_mem n₂))⟩
  · intro T hT
    obtain ⟨h2, h3, h4⟩ := mem_filter.1 hT
    exact (mem_clads.1 h2).join_low h3 h4
  · rintro ⟨T₁, T₂⟩ hp
    have h₁ : IsCladogram A T₁ := mem_clads.1 (mem_product.1 hp).1
    have h₂ : IsCladogram (S \ A) T₂ := mem_clads.1 (mem_product.1 hp).2
    exact Prod.ext (low_join_left h₁ h₂ n₂)
      ((low_join_right h₁ hAS n₁ Subset.rfl).trans (low_self h₂))
  · intro T hT
    obtain ⟨h2, h3, h4⟩ := mem_filter.1 hT
    exact congrArg G ((mem_clads.1 h2).join_low h3 h4).symm

/-- A sum over the nonempty sets without `x`, for a function of their size. -/
theorem sum_parts {S : Finset α} {x : α} (hx : x ∈ S) {m : ℕ} (hS : S.card = m + 1 + 1)
    (F : ℕ → ℝ) : ∑ A ∈ (S.erase x).powerset.erase ∅, F A.card =
      ∑ ij ∈ antidiagonal m, ((m + 1).choose (ij.1 + 1) : ℝ) * F (ij.1 + 1) := by
  obtain ⟨F', h0, hs⟩ : ∃ F' : ℕ → ℝ, F' 0 = 0 ∧ ∀ a, F' (a + 1) = F (a + 1) :=
    ⟨fun a => if a = 0 then 0 else F a, if_pos rfl, fun a => if_neg (Nat.succ_ne_zero a)⟩
  have h1 : ∀ A ∈ (S.erase x).powerset.erase ∅, F A.card = F' A.card := by
    intro A hA
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.2 (mem_parts.1 hA).1).ne'
    rw [hc]
    exact (hs c).symm
  have h2 : (S.erase x).card = m + 1 := by
    rw [card_erase_of_mem hx, hS, Nat.add_sub_cancel]
  have h3 : ∑ A ∈ (S.erase x).powerset, F' A.card =
      ∑ a ∈ range (m + 1 + 1), (m + 1).choose a • F' a := by
    rw [sum_powerset, h2]
    exact sum_congr rfl fun a _ => (sum_powersetCard a (S.erase x) F').trans (by rw [h2])
  rw [sum_congr rfl h1, sum_erase _ (by exact (congrArg F' card_empty).trans h0), h3,
    sum_range_succ', h0, smul_zero, add_zero, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun a _ => (congrArg _ (hs a)).trans (nsmul_eq_mul _ _)

end Sums

end SlowWalksOnTriangulations
