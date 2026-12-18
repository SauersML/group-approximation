/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.CladoMove

/-!
# All exchanges of a cladogram, sorted by the place where they happen

Let `A` and `S \ A` be the two halves of a cladogram `T` on `S`. An exchange of one cluster happens
inside `A`, or inside `S \ A`, or one of the two halves itself goes (`sum_exchanges_split`). If a
half `D` goes and `D` has the halves `F` and `D \ F`, there are exactly two such exchanges: the new
cluster is `S \ F` or `S \ (D \ F)` (`TwoSplits.sum_gone`).
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset

variable {α : Type*} [DecidableEq α]

section Halves

variable {S A : Finset α} {T₁ T₂ U₁ U₂ : Finset (Finset α)}

omit [DecidableEq α] in
theorem IsCladogram.eq_of_subset {U U' : Finset (Finset α)} (h : IsCladogram S U)
    (h' : IsCladogram S U') (hs : U ⊆ U') : U = U' :=
  Subset.antisymm hs fun C hC => h.maximal C (h'.subset C hC) (h'.nonempty C hC)
    fun B hB => h'.nested C hC B (hs hB)

theorem join_sdiff (hA : A ⊆ S) (n₁ : A.Nonempty) (n₂ : (S \ A).Nonempty)
    (h₁ : IsCladogram A T₁) (h₂ : IsCladogram (S \ A) T₂) (k₁ : IsCladogram A U₁)
    (k₂ : IsCladogram (S \ A) U₂) :
    insert S (T₁ ∪ T₂) \ insert S (U₁ ∪ U₂) = (T₁ \ U₁) ∪ (T₂ \ U₂) := by
  ext C
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := mem_sdiff.1 h
    rcases mem_insert.1 h1 with h3 | h3
    · exact absurd (mem_insert.2 (Or.inl h3)) h2
    · rcases mem_union.1 h3 with h4 | h4
      · exact mem_union_left _ (mem_sdiff.2
          ⟨h4, fun h5 => h2 (mem_insert_of_mem (mem_union_left _ h5))⟩)
      · exact mem_union_right _ (mem_sdiff.2
          ⟨h4, fun h5 => h2 (mem_insert_of_mem (mem_union_right _ h5))⟩)
  · intro h
    rcases mem_union.1 h with h | h
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 h
      refine mem_sdiff.2 ⟨mem_insert_of_mem (mem_union_left _ h1), fun h3 => ?_⟩
      have h6 := h₁.subset C h1
      rcases mem_insert.1 h3 with h4 | h4
      · obtain ⟨y, hy⟩ := n₂
        rw [h4] at h6
        exact (mem_sdiff.1 hy).2 (h6 (mem_sdiff.1 hy).1)
      · rcases mem_union.1 h4 with h5 | h5
        · exact h2 h5
        · exact not_subset_both (h₁.nonempty C h1) h6 (k₂.subset C h5)
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 h
      refine mem_sdiff.2 ⟨mem_insert_of_mem (mem_union_right _ h1), fun h3 => ?_⟩
      have h6 := h₂.subset C h1
      rcases mem_insert.1 h3 with h4 | h4
      · obtain ⟨y, hy⟩ := n₁
        rw [h4] at h6
        exact (mem_sdiff.1 (h6 (hA hy))).2 hy
      · rcases mem_union.1 h4 with h5 | h5
        · exact not_subset_both (h₂.nonempty C h1) (k₁.subset C h5) h6
        · exact h2 h5

theorem card_join_sdiff (hA : A ⊆ S) (n₁ : A.Nonempty) (n₂ : (S \ A).Nonempty)
    (h₁ : IsCladogram A T₁) (h₂ : IsCladogram (S \ A) T₂) (k₁ : IsCladogram A U₁)
    (k₂ : IsCladogram (S \ A) U₂) :
    (insert S (T₁ ∪ T₂) \ insert S (U₁ ∪ U₂)).card = (T₁ \ U₁).card + (T₂ \ U₂).card := by
  rw [join_sdiff hA n₁ n₂ h₁ h₂ k₁ k₂, card_union_of_disjoint]
  refine disjoint_left.2 fun C h1 h2 => ?_
  have h3 := (mem_sdiff.1 h1).1
  exact not_subset_both (h₁.nonempty C h3) (h₁.subset C h3) (h₂.subset C (mem_sdiff.1 h2).1)

/-- An exchange that keeps both halves happens in one of them. -/
theorem exch_join (hA : A ⊆ S) (n₁ : A.Nonempty) (n₂ : (S \ A).Nonempty)
    (h₁ : IsCladogram A T₁) (h₂ : IsCladogram (S \ A) T₂) (k₁ : IsCladogram A U₁)
    (k₂ : IsCladogram (S \ A) U₂) (h : Exch (insert S (T₁ ∪ T₂)) (insert S (U₁ ∪ U₂))) :
    (Exch T₁ U₁ ∧ U₂ = T₂) ∨ (U₁ = T₁ ∧ Exch T₂ U₂) := by
  have h1 := h.1
  have h2 := h.2
  rw [card_join_sdiff hA n₁ n₂ h₁ h₂ k₁ k₂] at h1
  rw [card_join_sdiff hA n₁ n₂ k₁ k₂ h₁ h₂] at h2
  rcases Nat.eq_zero_or_pos (T₁ \ U₁).card with h3 | h3
  · have h4 := h₁.eq_of_subset k₁ (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h3))
    have h5 : (U₁ \ T₁).card = 0 := card_eq_zero.2 (sdiff_eq_empty_iff_subset.2 h4.symm.subset)
    exact Or.inr ⟨h4.symm, by omega, by omega⟩
  · have h6 : (T₂ \ U₂).card = 0 := by omega
    have h4 := h₂.eq_of_subset k₂ (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h6))
    have h5 : (U₂ \ T₂).card = 0 := card_eq_zero.2 (sdiff_eq_empty_iff_subset.2 h4.symm.subset)
    exact Or.inl ⟨⟨by omega, by omega⟩, h4.symm⟩

/-- The exchanges that keep both halves. -/
theorem sum_kept (hA : A ⊆ S) (n₁ : A.Nonempty) (n₂ : (S \ A).Nonempty)
    (h₁ : IsCladogram A T₁) (h₂ : IsCladogram (S \ A) T₂) (H : Finset (Finset α) → ℝ) :
    ∑ T' ∈ (exchanges S (insert S (T₁ ∪ T₂))).filter fun T' => A ∈ T' ∧ S \ A ∈ T', H T' =
      ∑ U ∈ exchanges A T₁, H (insert S (U ∪ T₂)) +
        ∑ V ∈ exchanges (S \ A) T₂, H (insert S (T₁ ∪ V)) := by
  have e : (exchanges S (insert S (T₁ ∪ T₂))).filter (fun T' => A ∈ T' ∧ S \ A ∈ T') =
      (exchanges A T₁).image (fun U => insert S (U ∪ T₂)) ∪
        (exchanges (S \ A) T₂).image (fun V => insert S (T₁ ∪ V)) := by
    ext T'
    rw [mem_filter, mem_exchanges, mem_union, mem_image, mem_image]
    constructor
    · rintro ⟨⟨h3, h4⟩, hA', hB'⟩
      have c1 := h3.isCladogram_low hA'
      have c2 := h3.isCladogram_low hB'
      have e1 := h3.join_low hA' hB'
      have h7 : Exch (insert S (T₁ ∪ T₂)) (insert S (low A T' ∪ low (S \ A) T')) := by
        rw [e1]
        exact h4
      rcases exch_join hA n₁ n₂ h₁ h₂ c1 c2 h7 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · refine Or.inl ⟨low A T', mem_exchanges.2 ⟨c1, h5⟩, ?_⟩
        rw [h6] at e1
        exact e1
      · refine Or.inr ⟨low (S \ A) T', mem_exchanges.2 ⟨c2, h6⟩, ?_⟩
        rw [h5] at e1
        exact e1
    · rintro (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩)
      · obtain ⟨u1, u2⟩ := mem_exchanges.1 hU
        exact ⟨⟨isCladogram_join hA u1 h₂ n₁ n₂, exch_left n₂ h₁ u1 h₂ u2⟩,
          mem_insert_of_mem (mem_union_left _ (u1.self_mem n₁)),
          mem_insert_of_mem (mem_union_right _ (h₂.self_mem n₂))⟩
      · obtain ⟨v1, v2⟩ := mem_exchanges.1 hV
        exact ⟨⟨isCladogram_join hA h₁ v1 n₁ n₂, exch_right hA n₁ h₁ h₂ v1 v2⟩,
          mem_insert_of_mem (mem_union_left _ (h₁.self_mem n₁)),
          mem_insert_of_mem (mem_union_right _ (v1.self_mem n₂))⟩
  have hd : Disjoint ((exchanges A T₁).image fun U => insert S (U ∪ T₂))
      ((exchanges (S \ A) T₂).image fun V => insert S (T₁ ∪ V)) := by
    refine disjoint_left.2 fun T' h3 h4 => ?_
    obtain ⟨U, hU, e3⟩ := mem_image.1 h3
    obtain ⟨V, hV, e4⟩ := mem_image.1 h4
    obtain ⟨u1, u2⟩ := mem_exchanges.1 hU
    have e5 : insert S (T₁ ∪ V) = insert S (U ∪ T₂) := e4.trans e3.symm
    have e6 := congrArg (low A) e5
    rw [low_join_left h₁ (mem_exchanges.1 hV).1 n₂, low_join_left u1 h₂ n₂] at e6
    have h7 := u2.1
    rw [card_eq_zero.2 (sdiff_eq_empty_iff_subset.2 e6.subset)] at h7
    omega
  have hi : Set.InjOn (fun U => insert S (U ∪ T₂)) (exchanges A T₁) := by
    intro U hU U' hU' e3
    have e5 : insert S (U ∪ T₂) = insert S (U' ∪ T₂) := e3
    have e6 := congrArg (low A) e5
    rwa [low_join_left (mem_exchanges.1 (mem_coe.1 hU)).1 h₂ n₂,
      low_join_left (mem_exchanges.1 (mem_coe.1 hU')).1 h₂ n₂] at e6
  have hj : Set.InjOn (fun V => insert S (T₁ ∪ V)) (exchanges (S \ A) T₂) := by
    intro V hV V' hV' e3
    have e5 : insert S (T₁ ∪ V) = insert S (T₁ ∪ V') := e3
    have e6 := congrArg (low (S \ A)) e5
    have e7 : ∀ W, IsCladogram (S \ A) W → low (S \ A) (insert S (T₁ ∪ W)) = W := fun W hW =>
      (low_join_right h₁ hA n₁ Subset.rfl).trans (low_self hW)
    rwa [e7 V (mem_exchanges.1 (mem_coe.1 hV)).1, e7 V' (mem_exchanges.1 (mem_coe.1 hV')).1] at e6
  rw [e, sum_union hd]
  exact congrArg₂ (· + ·) (sum_image hi) (sum_image hj)

/-- **All exchanges, sorted by their place:** inside `A`, inside `S \ A`, or a half goes. -/
theorem sum_exchanges_split {T : Finset (Finset α)} (h : IsCladogram S T) (hA : A ∈ T)
    (hB : S \ A ∈ T) (H : Finset (Finset α) → ℝ) :
    ∑ T' ∈ exchanges S T, H T' =
      ∑ U ∈ exchanges A (low A T), H (insert S (U ∪ low (S \ A) T)) +
        ∑ V ∈ exchanges (S \ A) (low (S \ A) T), H (insert S (low A T ∪ V)) +
          ∑ T' ∈ (exchanges S T).filter fun T' => A ∉ T', H T' +
            ∑ T' ∈ (exchanges S T).filter fun T' => S \ A ∉ T', H T' := by
  have n₁ := h.nonempty A hA
  have key : ∀ T' ∈ exchanges S T, S \ A ∉ T' → A ∈ T' := by
    intro T' hT' h1
    by_contra h2
    obtain ⟨X, hX⟩ := card_eq_one.1 (mem_exchanges.1 hT').2.1
    have h3 := mem_sdiff.2 ⟨hA, h2⟩
    have h4 := mem_sdiff.2 ⟨hB, h1⟩
    rw [hX, mem_singleton] at h3 h4
    exact not_subset_both n₁ Subset.rfl (h3.trans h4.symm).subset
  have s0 : ∑ T' ∈ (exchanges S T).filter fun T' => A ∈ T', H T' +
      ∑ T' ∈ (exchanges S T).filter fun T' => A ∉ T', H T' = ∑ T' ∈ exchanges S T, H T' :=
    sum_filter_add_sum_filter_not _ _ _
  have s1 : ∑ T' ∈ (exchanges S T).filter fun T' => A ∈ T' ∧ S \ A ∈ T', H T' +
      ∑ T' ∈ (exchanges S T).filter fun T' => S \ A ∉ T', H T' =
        ∑ T' ∈ (exchanges S T).filter fun T' => A ∈ T', H T' := by
    have e1 : (exchanges S T).filter (fun T' => S \ A ∉ T') =
        ((exchanges S T).filter fun T' => A ∈ T').filter fun T' => S \ A ∉ T' := by
      ext T'
      rw [mem_filter, mem_filter, mem_filter]
      exact ⟨fun h1 => ⟨⟨h1.1, key T' h1.1 h1.2⟩, h1.2⟩, fun h1 => ⟨h1.1.1, h1.2⟩⟩
    have e2 : (exchanges S T).filter (fun T' => A ∈ T' ∧ S \ A ∈ T') =
        ((exchanges S T).filter fun T' => A ∈ T').filter fun T' => S \ A ∈ T' := by
      ext T'
      rw [mem_filter, mem_filter, mem_filter]
      exact ⟨fun h1 => ⟨⟨h1.1, h1.2.1⟩, h1.2.2⟩, fun h1 => ⟨h1.1.1, h1.1.2, h1.2⟩⟩
    rw [e1, e2]
    exact sum_filter_add_sum_filter_not _ _ _
  have s2 := sum_kept (h.subset A hA) n₁ (h.nonempty _ hB) (h.isCladogram_low hA)
    (h.isCladogram_low hB) H
  rw [h.join_low hA hB] at s2
  rw [← s0, ← s1, s2]
  ring

end Halves

section Gone

/-- `D` and `S \ D` are the halves of `T`, and `F` and `D \ F` are the halves of `D`. -/
structure TwoSplits (S D F : Finset α) (T : Finset (Finset α)) : Prop where
  clad : IsCladogram S T
  hD : D ∈ T
  hs : S \ D ∈ T
  hF : F ∈ T
  hFD : F ⊆ D
  hE : D \ F ∈ T

/-- The half `D` goes, and `S \ F` is the new half. -/
def turned (S D F : Finset α) (T : Finset (Finset α)) : Finset (Finset α) :=
  insert S (low F T ∪ insert (S \ F) (low (D \ F) T ∪ low (S \ D) T))

theorem mem_turned {S D F C : Finset α} {T : Finset (Finset α)} : C ∈ turned S D F T ↔
    C = S ∨ (C ∈ T ∧ C ⊆ F) ∨ C = S \ F ∨ (C ∈ T ∧ C ⊆ D \ F) ∨ (C ∈ T ∧ C ⊆ S \ D) := by
  rw [turned, mem_insert, mem_union, mem_insert, mem_union, mem_low, mem_low, mem_low]

namespace TwoSplits

variable {S D F : Finset α} {T : Finset (Finset α)}

theorem sdiff_half (h : TwoSplits S D F T) : D \ (D \ F) = F :=
  Finset.sdiff_sdiff_eq_self h.hFD

/-- The two halves of `D` play the same role. -/
theorem flip (h : TwoSplits S D F T) : TwoSplits S D (D \ F) T where
  clad := h.clad
  hD := h.hD
  hs := h.hs
  hF := h.hE
  hFD := sdiff_subset
  hE := by
    rw [h.sdiff_half]
    exact h.hF

theorem hDS (h : TwoSplits S D F T) : D ⊆ S := h.clad.subset D h.hD

theorem hFS (h : TwoSplits S D F T) : F ⊆ S := h.hFD.trans h.hDS

theorem rest_eq (h : TwoSplits S D F T) : (S \ F) \ (D \ F) = S \ D := by
  ext y
  have h1 : y ∈ F → y ∈ D := fun h2 => h.hFD h2
  simp only [mem_sdiff]
  tauto

theorem half_subset (h : TwoSplits S D F T) : D \ F ⊆ S \ F :=
  sdiff_subset_sdiff h.hDS Subset.rfl

theorem rest_nonempty (h : TwoSplits S D F T) : ((S \ F) \ (D \ F)).Nonempty := by
  rw [h.rest_eq]
  exact h.clad.nonempty _ h.hs

theorem new_nonempty (h : TwoSplits S D F T) : (S \ F).Nonempty :=
  (h.clad.nonempty _ h.hE).mono h.half_subset

theorem clad_rest (h : TwoSplits S D F T) :
    IsCladogram ((S \ F) \ (D \ F)) (low (S \ D) T) := by
  rw [h.rest_eq]
  exact h.clad.isCladogram_low h.hs

/-- The new half with its clusters. -/
theorem clad_new (h : TwoSplits S D F T) :
    IsCladogram (S \ F) (insert (S \ F) (low (D \ F) T ∪ low (S \ D) T)) :=
  isCladogram_join h.half_subset (h.clad.isCladogram_low h.hE) h.clad_rest
    (h.clad.nonempty _ h.hE) h.rest_nonempty

theorem clad_turned (h : TwoSplits S D F T) : IsCladogram S (turned S D F T) :=
  isCladogram_join h.hFS (h.clad.isCladogram_low h.hF) h.clad_new (h.clad.nonempty _ h.hF)
    h.new_nonempty

theorem mem_cases (h : TwoSplits S D F T) {C : Finset α} (hC : C ∈ T) :
    C = S ∨ C = D ∨ C ⊆ F ∨ C ⊆ D \ F ∨ C ⊆ S \ D := by
  rcases h.clad.cases_of_split h.hD h.hs hC with h1 | h1 | h1
  · exact Or.inl h1
  · rcases (h.clad.isCladogram_low h.hD).cases_of_split (mem_low.2 ⟨h.hF, h.hFD⟩)
      (mem_low.2 ⟨h.hE, sdiff_subset⟩) (mem_low.2 ⟨hC, h1⟩) with h2 | h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))

theorem old_notMem (h : TwoSplits S D F T) : D ∉ turned S D F T := by
  intro h1
  obtain ⟨y, hy⟩ := h.clad.nonempty _ h.hF
  have hyD := h.hFD hy
  rcases mem_turned.1 h1 with h2 | h2 | h2 | h2 | h2
  · obtain ⟨w, hw⟩ := h.clad.nonempty _ h.hs
    exact (mem_sdiff.1 hw).2 (h2.symm.subset (mem_sdiff.1 hw).1)
  · obtain ⟨z, hz⟩ := h.clad.nonempty _ h.hE
    exact (mem_sdiff.1 hz).2 (h2.2 (mem_sdiff.1 hz).1)
  · exact (mem_sdiff.1 (h2.subset hyD)).2 hy
  · exact (mem_sdiff.1 (h2.2 hyD)).2 hy
  · exact (mem_sdiff.1 (h2.2 hyD)).2 hyD

theorem new_mem : S \ F ∈ turned S D F T := mem_turned.2 (Or.inr (Or.inr (Or.inl rfl)))

theorem new_notMem (h : TwoSplits S D F T) : S \ F ∉ T := by
  intro h1
  rcases h.clad.cases_of_split h.hD h.hs h1 with h2 | h2 | h2
  · obtain ⟨y, hy⟩ := h.clad.nonempty _ h.hF
    exact (mem_sdiff.1 (h2.symm.subset (h.hFS hy))).2 hy
  · obtain ⟨w, hw⟩ := h.clad.nonempty _ h.hs
    obtain ⟨w1, w2⟩ := mem_sdiff.1 hw
    exact w2 (h2 (mem_sdiff.2 ⟨w1, fun h' => w2 (h.hFD h')⟩))
  · obtain ⟨z, hz⟩ := h.clad.nonempty _ h.hE
    exact (mem_sdiff.1 (h2 (h.half_subset hz))).2 (mem_sdiff.1 hz).1

theorem eq_new (h : TwoSplits S D F T) {C : Finset α} (h1 : C ∈ turned S D F T) (h2 : C ∉ T) :
    C = S \ F := by
  rcases mem_turned.1 h1 with h3 | h3 | h3 | h3 | h3
  · refine absurd ?_ h2
    rw [h3]
    exact h.clad.self_mem ((h.clad.nonempty _ h.hD).mono h.hDS)
  · exact absurd h3.1 h2
  · exact h3
  · exact absurd h3.1 h2
  · exact absurd h3.1 h2

theorem exch (h : TwoSplits S D F T) : Exch T (turned S D F T) := by
  refine ⟨card_eq_one.2 ⟨D, ?_⟩, card_eq_one.2 ⟨S \ F, ?_⟩⟩
  · ext C
    rw [mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h.mem_cases h1 with h3 | h3 | h3 | h3 | h3
      · exact absurd (mem_turned.2 (Or.inl h3)) h2
      · exact h3
      · exact absurd (mem_turned.2 (Or.inr (Or.inl ⟨h1, h3⟩))) h2
      · exact absurd (mem_turned.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h3⟩))))) h2
      · exact absurd (mem_turned.2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h3⟩))))) h2
    · intro h1
      rw [h1]
      exact ⟨h.hD, h.old_notMem⟩
  · ext C
    rw [mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact h.eq_new h1 h2
    · intro h1
      rw [h1]
      exact ⟨new_mem, h.new_notMem⟩

/-- In an exchange that removes `D`, the half that is kept together is `F` or `D \ F`. -/
theorem half_cases (h : TwoSplits S D F T) {T' : Finset (Finset α)} {a b c : Finset α}
    (sw : Switch T T' a b c) (hD : D ∉ T') : a ∪ b = D ∧ (a = F ∨ a = D \ F) := by
  have e : a ∪ b = D := by
    by_contra hne
    refine hD ((sw.same D (Ne.symm hne) fun e' => sw.hN' ?_).1 h.hD)
    rw [← e']
    exact h.hD
  refine ⟨e, ?_⟩
  obtain ⟨h1, h2, h3⟩ := mem_halves.1 sw.mem_halves_left
  rw [e] at h2 h3
  have p : ∀ G ∈ T, G ⊂ D → a ⊆ G → a = G := by
    intro G hG hGD haG
    by_contra hne
    exact h3 G hG (haG.ssubset_of_ne hne) hGD
  rcases (h.clad.isCladogram_low h.hD).cases_of_split (mem_low.2 ⟨h.hF, h.hFD⟩)
    (mem_low.2 ⟨h.hE, sdiff_subset⟩) (mem_low.2 ⟨h1, h2.subset⟩) with h4 | h4 | h4
  · exact absurd h4 h2.ne
  · refine Or.inl (p F h.hF (h.hFD.ssubset_of_ne fun e' => ?_) h4)
    obtain ⟨z, hz⟩ := h.clad.nonempty _ h.hE
    exact (mem_sdiff.1 hz).2 (e'.symm.subset (mem_sdiff.1 hz).1)
  · refine Or.inr (p _ h.hE (sdiff_subset.ssubset_of_ne fun e' => ?_) h4)
    obtain ⟨y, hy⟩ := h.clad.nonempty _ h.hF
    exact (mem_sdiff.1 (e'.symm.subset (h.hFD hy))).2 hy

theorem switch_turned (h : TwoSplits S D F T) :
    ∃ b c, Switch T (turned S D F T) (D \ F) b c ∧ D \ F ∪ b = D := by
  obtain ⟨a, b, c, sw⟩ := exists_switch h.clad h.clad_turned h.exch
  obtain ⟨e, ha | ha⟩ := h.half_cases sw h.old_notMem
  · exfalso
    obtain ⟨y, hy⟩ := h.clad.nonempty _ h.hF
    have h1 := h.eq_new sw.hN sw.hN'
    exact (mem_sdiff.1 (h1.subset (mem_union_left c (ha.symm.subset hy)))).2 hy
  · rw [ha] at sw e
    exact ⟨b, c, sw, e⟩

theorem eq_turned (h : TwoSplits S D F T) {T' : Finset (Finset α)} (hT' : IsCladogram S T')
    (hE : Exch T T') (hD : D ∉ T') : T' = turned S D F T ∨ T' = turned S D (D \ F) T := by
  obtain ⟨a, b, c, sw⟩ := exists_switch h.clad hT' hE
  obtain ⟨e, ha | ha⟩ := h.half_cases sw hD
  · right
    obtain ⟨b', c', sw', e'⟩ := h.flip.switch_turned
    rw [h.sdiff_half] at sw' e'
    rw [ha] at sw e
    exact sw.inj sw' (e.trans e'.symm)
  · left
    obtain ⟨b', c', sw', e'⟩ := h.switch_turned
    rw [ha] at sw e
    exact sw.inj sw' (e.trans e'.symm)

/-- **Exactly two exchanges remove the half `D`.** -/
theorem sum_gone (h : TwoSplits S D F T) (H : Finset (Finset α) → ℝ) :
    ∑ T' ∈ (exchanges S T).filter fun T' => D ∉ T', H T' =
      H (turned S D F T) + H (turned S D (D \ F) T) := by
  have hne : turned S D F T ≠ turned S D (D \ F) T := by
    intro he
    obtain ⟨y, hy⟩ := h.clad.nonempty _ h.hF
    have h1 : S \ F ∈ turned S D (D \ F) T := by
      rw [← he]
      exact new_mem
    have h2 := h.flip.eq_new h1 h.new_notMem
    have h3 : y ∈ S \ (D \ F) :=
      mem_sdiff.2 ⟨h.hFS hy, fun h' => (mem_sdiff.1 h').2 hy⟩
    exact (mem_sdiff.1 (h2.symm.subset h3)).2 hy
  have e : (exchanges S T).filter (fun T' => D ∉ T') =
      {turned S D F T, turned S D (D \ F) T} := by
    ext T'
    rw [mem_filter, mem_exchanges, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact h.eq_turned h1 h2 h3
    · rintro (h1 | h1)
      · rw [h1]
        exact ⟨⟨h.clad_turned, h.exch⟩, h.old_notMem⟩
      · rw [h1]
        exact ⟨⟨h.flip.clad_turned, h.flip.exch⟩, h.flip.old_notMem⟩
  rw [e, sum_pair hne]

end TwoSplits

end Gone

end SlowWalksOnTriangulations
