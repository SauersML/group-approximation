import GroupApproximation.Dye.Folner
import Mathlib

/-!
# Quasi-tilings

Let `𝓕` be a family of finite subsets of a group that contains sets which are as invariant as we
like.  For every `ε` there are finitely many shapes in `𝓕` such that every sufficiently invariant
finite set is, up to the share `ε`, a disjoint union of sets each of which fills at least the share
`1 - ε` of a right translate of one of the shapes (`exists_quasitiling`).  This is due to Ornstein
and Weiss (1987).

The proof takes one very invariant shape `S`, puts translates of it greedily into the given set,
and goes on with the rest, which is still invariant.  Each round covers at least the share `ε / 2`.
-/

open Finset

namespace NoQuantitativeDye

variable {G : Type} [Group G]

/-! ### Invariant sets -/

open Classical in
/-- Points of an invariant set that are moved out of it are few. -/
theorem Invariant.card_le {K F B : Finset G} {δ : ℝ} (h : Invariant K δ F) {k : G} (hk : k ∈ K)
    (hB : ∀ f ∈ B, f ∈ F ∧ k * f ∉ F) : (#B : ℝ) ≤ δ * #F :=
  le_trans (Nat.cast_le.2 (card_le_card fun f hf ↦ mem_filter.2 (hB f hf))) (h.2 k hk)

open Classical in
/-- A way to show that a set is invariant. -/
theorem invariant_of_card_le {K F : Finset G} {δ : ℝ} (hF : F.Nonempty)
    (h : ∀ k ∈ K, ∀ B : Finset G, (∀ f ∈ B, f ∈ F ∧ k * f ∉ F) → (#B : ℝ) ≤ δ * #F) :
    Invariant K δ F :=
  ⟨hF, fun k hk ↦ h k hk _ fun _ hf ↦ mem_filter.1 hf⟩

theorem Invariant.mono {K K' F : Finset G} {δ δ' : ℝ} (h : Invariant K' δ' F) (hK : K ⊆ K')
    (hδ : δ' ≤ δ) : Invariant K δ F :=
  ⟨h.1, fun k hk ↦ (h.2 k (hK hk)).trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))⟩

/-! ### One shape, put greedily into a finite set -/

open Classical in
/-- Translates `S c`, `c ∈ D`, are looked at one after the other.  If more than the share `1 - ε`
of `S c` is still free, the free part becomes a tile.  In the end the union `U` of the translates
that were used meets every `S c` in at least the share `ε`. -/
theorem exists_greedy (S : Finset G) {ε : ℝ} (h1 : ε ≤ 1) (D : Finset G) :
    ∃ (𝓟 : Finset (Finset G)) (C U : Finset G),
      (𝓟 : Set (Finset G)).PairwiseDisjoint id ∧
      (∀ P ∈ 𝓟, P ⊆ U ∧ ∃ c, P ⊆ tile S c ∧ (1 - ε) * #S ≤ #P) ∧
      (∀ u ∈ U, ∃ P ∈ 𝓟, u ∈ P) ∧
      C ⊆ D ∧ (∀ g, g ∈ U ↔ ∃ c ∈ C, g ∈ tile S c) ∧
      (#C : ℝ) * ((1 - ε) * #S) ≤ #U ∧
      ∀ c ∈ D, ε * #S ≤ #(tile S c ∩ U) := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨∅, ∅, ∅, ?_, ?_, ?_, Finset.Subset.refl _, ?_, ?_, ?_⟩
    · rw [coe_empty]
      exact Set.pairwiseDisjoint_empty
    · exact fun P hP ↦ absurd hP (notMem_empty P)
    · exact fun u hu ↦ absurd hu (notMem_empty u)
    · intro g
      constructor
      · exact fun hg ↦ absurd hg (notMem_empty g)
      · rintro ⟨c, hc, -⟩
        exact absurd hc (notMem_empty c)
    · simp
    · exact fun c hc ↦ absurd hc (notMem_empty c)
  | insert a D _ ih =>
    obtain ⟨𝓟, C, U, hd, hP, hcov, hCD, hU, hcard, hbig⟩ := ih
    by_cases h : ε * #S ≤ #(tile S a ∩ U)
    · refine ⟨𝓟, C, U, hd, hP, hcov, hCD.trans (subset_insert a D), hU, hcard, fun c hc ↦ ?_⟩
      rcases mem_insert.1 hc with hc | hc
      · rw [hc]
        exact h
      · exact hbig c hc
    · have e1 : #(tile S a ∩ U) + #(tile S a \ U) = #S :=
        (card_inter_add_card_sdiff _ _).trans (card_tile S a)
      have e2 : (#(tile S a ∩ U) : ℝ) + #(tile S a \ U) = #S := by exact_mod_cast e1
      have hnew : (1 - ε) * #S ≤ #(tile S a \ U) := by linarith
      refine ⟨insert (tile S a \ U) 𝓟, insert a C, U ∪ tile S a, ?_, ?_, ?_,
        insert_subset_insert a hCD, ?_, ?_, ?_⟩
      · rw [coe_insert]
        exact hd.insert fun P hP' _ ↦
          disjoint_of_subset_right (hP P (mem_coe.1 hP')).1 Finset.sdiff_disjoint
      · intro P hP'
        rcases mem_insert.1 hP' with hP' | hP'
        · rw [hP']
          exact ⟨fun g hg ↦ mem_union.2 (Or.inr (mem_sdiff.1 hg).1), a, sdiff_subset, hnew⟩
        · obtain ⟨h2, h3⟩ := hP P hP'
          exact ⟨h2.trans subset_union_left, h3⟩
      · intro u hu
        by_cases h3 : u ∈ U
        · obtain ⟨P, h4, h5⟩ := hcov u h3
          exact ⟨P, mem_insert_of_mem h4, h5⟩
        · have h4 : u ∈ tile S a := (mem_union.1 hu).resolve_left h3
          exact ⟨_, mem_insert_self _ _, mem_sdiff.2 ⟨h4, h3⟩⟩
      · intro g
        rw [mem_union, hU g]
        constructor
        · rintro (⟨c, hc, hg⟩ | hg)
          · exact ⟨c, mem_insert_of_mem hc, hg⟩
          · exact ⟨a, mem_insert_self a C, hg⟩
        · rintro ⟨c, hc, hg⟩
          rcases mem_insert.1 hc with hc | hc
          · rw [hc] at hg
            exact Or.inr hg
          · exact Or.inl ⟨c, hc, hg⟩
      · have e3 : #(U ∪ tile S a) + #(U ∩ tile S a) = #U + #(tile S a) :=
          card_union_add_card_inter _ _
        rw [inter_comm U, card_tile] at e3
        have e4 : #(U ∪ tile S a) = #U + #(tile S a \ U) := by omega
        have e5 : (#(U ∪ tile S a) : ℝ) = #U + #(tile S a \ U) := by exact_mod_cast e4
        have e6 : (#(insert a C) : ℝ) ≤ #C + 1 := by exact_mod_cast card_insert_le a C
        have e7 : 0 ≤ (1 - ε) * (#S : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
        have e8 := mul_le_mul_of_nonneg_right e6 e7
        rw [e5]
        linarith
      · intro c hc
        rcases mem_insert.1 hc with hc | hc
        · rw [hc, inter_eq_left.2 subset_union_right, card_tile]
          exact mul_le_of_le_one_left (Nat.cast_nonneg _) h1
        · refine (hbig c hc).trans (Nat.cast_le.2 (card_le_card fun g hg ↦ ?_))
          exact mem_inter.2 ⟨(mem_inter.1 hg).1, mem_union.2 (Or.inl (mem_inter.1 hg).2)⟩

open Classical in
/-- If `U` meets every `S c`, `c ∈ D`, in at least the share `ε`, then `U` has at least `ε |D|`
points: each point of `U` lies in at most `|S|` of the translates. -/
theorem mul_card_le_of_inter {S D U : Finset G} {ε : ℝ} (hS : S.Nonempty)
    (h : ∀ c ∈ D, ε * #S ≤ #(tile S c ∩ U)) : ε * #D ≤ #U := by
  have h1 : #(D.sigma fun c ↦ tile S c ∩ U) ≤ #(S ×ˢ U) := by
    refine card_le_card_of_injOn (fun p ↦ (p.2 * p.1⁻¹, p.2)) (fun p hp ↦ ?_) ?_
    · have h2 := mem_inter.1 (mem_sigma.1 (mem_coe.1 hp)).2
      exact mem_coe.2 (mem_product.2 ⟨mem_tile.1 h2.1, h2.2⟩)
    · rintro ⟨c, u⟩ - ⟨c', u'⟩ - h2
      have h3 : u * c⁻¹ = u' * c'⁻¹ := congrArg Prod.fst h2
      have h4 : u = u' := congrArg Prod.snd h2
      subst h4
      have h5 : c = c' := inv_inj.1 (mul_left_cancel h3)
      subst h5
      rfl
  rw [card_sigma, card_product] at h1
  have h2 : #D • (ε * #S) ≤ ∑ c ∈ D, (#(tile S c ∩ U) : ℝ) := card_nsmul_le_sum D _ _ h
  have h3 : ∑ c ∈ D, (#(tile S c ∩ U) : ℝ) ≤ #S * #U := by exact_mod_cast h1
  have h4 : (0 : ℝ) < #S := Nat.cast_pos.2 hS.card_pos
  rw [nsmul_eq_mul] at h2
  have h5 : (#S : ℝ) * (ε * #D) ≤ #S * #U := by linarith
  exact le_of_mul_le_mul_left h5 h4

open Classical in
/-- If `F` is very invariant under `S`, then at least half of the translates `S c`, `c ∈ F`, lie
in `F`. -/
theorem card_le_two_mul_card_base {S F K : Finset G} {δ : ℝ} (hF : Invariant K δ F) (hSK : S ⊆ K)
    (hδ : (#S : ℝ) * δ ≤ 1 / 2) : (#F : ℝ) ≤ 2 * #{c ∈ F | tile S c ⊆ F} := by
  have h1 : F \ {c ∈ F | tile S c ⊆ F} ⊆ S.biUnion fun s ↦ {c ∈ F | s * c ∉ F} := by
    intro c hc
    obtain ⟨h2, h3⟩ := mem_sdiff.1 hc
    have h4 : ¬tile S c ⊆ F := fun h ↦ h3 (mem_filter.2 ⟨h2, h⟩)
    obtain ⟨g, h5, h6⟩ := Finset.not_subset.1 h4
    refine mem_biUnion.2 ⟨g * c⁻¹, mem_tile.1 h5, mem_filter.2 ⟨h2, ?_⟩⟩
    rwa [inv_mul_cancel_right]
  have h2 : (#(F \ {c ∈ F | tile S c ⊆ F}) : ℝ) ≤ #S * (δ * #F) := by
    calc (#(F \ {c ∈ F | tile S c ⊆ F}) : ℝ)
        ≤ ∑ s ∈ S, (#{c ∈ F | s * c ∉ F} : ℝ) := by
          exact_mod_cast (card_le_card h1).trans card_biUnion_le
      _ ≤ #S • (δ * #F) := sum_le_card_nsmul S _ _ fun s hs ↦
          hF.card_le (hSK hs) fun f hf ↦ mem_filter.1 hf
      _ = #S * (δ * #F) := nsmul_eq_mul _ _
  have h3 : #(F \ {c ∈ F | tile S c ⊆ F}) + #{c ∈ F | tile S c ⊆ F} = #F :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have h4 : (#(F \ {c ∈ F | tile S c ⊆ F}) : ℝ) + #{c ∈ F | tile S c ⊆ F} = #F := by
    exact_mod_cast h3
  have h5 : (#S : ℝ) * δ * #F ≤ 1 / 2 * #F :=
    mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)
  linarith

open Classical in
/-- What is left of an invariant set, when few very invariant translates are taken away, is
invariant, if it is not too small. -/
theorem invariant_sdiff {K S C F U : Finset G} {δ δ₁ δ₂ ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2)
    (hδ : 0 < δ) (hδ₁ : 0 ≤ δ₁) (h3 : 3 * δ₁ ≤ ε * δ) (h21 : δ₂ ≤ δ₁)
    (hS : Invariant (K.image fun k ↦ k⁻¹) δ₁ S) (hF : Invariant K δ₂ F)
    (hU : ∀ g, g ∈ U ↔ ∃ c ∈ C, g ∈ tile S c) (hUF : U ⊆ F)
    (hC : (#C : ℝ) * ((1 - ε) * #S) ≤ #U) (hR : ε * #F < #(F \ U)) :
    Invariant K δ (F \ U) := by
  have hR0 : (0 : ℝ) < #(F \ U) := lt_of_le_of_lt (mul_nonneg h0.le (Nat.cast_nonneg _)) hR
  refine invariant_of_card_le (card_pos.1 (Nat.cast_pos.1 hR0)) fun k hk B hB ↦ ?_
  have hsub : B ⊆ {f ∈ B | k * f ∉ F} ∪ C.biUnion fun c ↦ {f ∈ B | k * f ∈ tile S c} := by
    intro f hf
    by_cases h : k * f ∈ F
    · have h4 : k * f ∈ U := by
        by_contra h5
        exact (hB f hf).2 (mem_sdiff.2 ⟨h, h5⟩)
      obtain ⟨c, hc, h5⟩ := (hU _).1 h4
      exact mem_union.2 (Or.inr (mem_biUnion.2 ⟨c, hc, mem_filter.2 ⟨hf, h5⟩⟩))
    · exact mem_union.2 (Or.inl (mem_filter.2 ⟨hf, h⟩))
  have hB1 : (#{f ∈ B | k * f ∉ F} : ℝ) ≤ δ₂ * #F :=
    hF.card_le hk fun f hf ↦
      ⟨(mem_sdiff.1 (hB f (mem_filter.1 hf).1).1).1, (mem_filter.1 hf).2⟩
  have hk' : k⁻¹ ∈ K.image fun k ↦ k⁻¹ := mem_image.2 ⟨k, hk, rfl⟩
  have hB2 : ∀ c ∈ C, (#{f ∈ B | k * f ∈ tile S c} : ℝ) ≤ δ₁ * #S := by
    intro c hc
    have hinj : Function.Injective fun f : G ↦ k * f * c⁻¹ :=
      fun a b h ↦ mul_left_cancel (mul_right_cancel h)
    rw [← card_image_of_injective {f ∈ B | k * f ∈ tile S c} hinj]
    refine hS.card_le hk' fun s hs ↦ ?_
    obtain ⟨f, hf, h4⟩ := mem_image.1 hs
    obtain ⟨h5, h6⟩ := mem_filter.1 hf
    have h7 : k * f * c⁻¹ ∈ S := mem_tile.1 h6
    have h8 : k⁻¹ * (k * f * c⁻¹) = f * c⁻¹ := by rw [mul_assoc k f, inv_mul_cancel_left]
    rw [← h4]
    refine ⟨h7, fun h9 ↦ ?_⟩
    have h10 : f * c⁻¹ ∈ S := by
      rw [← h8]
      exact h9
    exact (mem_sdiff.1 (hB f h5).1).2 ((hU f).2 ⟨c, hc, mem_tile.2 h10⟩)
  have hsum : (#B : ℝ) ≤ δ₂ * #F + #C * (δ₁ * #S) := by
    calc (#B : ℝ)
        ≤ #{f ∈ B | k * f ∉ F} + ∑ c ∈ C, (#{f ∈ B | k * f ∈ tile S c} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans
            ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
      _ ≤ δ₂ * #F + #C • (δ₁ * #S) := add_le_add hB1 (sum_le_card_nsmul C _ _ hB2)
      _ = δ₂ * #F + #C * (δ₁ * #S) := by rw [nsmul_eq_mul]
  have hCS : (#C : ℝ) * #S ≤ 2 * #F := by
    have h4 : (#U : ℝ) ≤ #F := Nat.cast_le.2 (card_le_card hUF)
    have h5 : 0 ≤ (1 / 2 - ε) * ((#C : ℝ) * #S) := mul_nonneg (by linarith) (by positivity)
    linarith
  have h4 : δ₂ * #F ≤ δ₁ * #F := mul_le_mul_of_nonneg_right h21 (Nat.cast_nonneg _)
  have h5 : δ₁ * ((#C : ℝ) * #S) ≤ δ₁ * (2 * #F) := mul_le_mul_of_nonneg_left hCS hδ₁
  have h6 : 3 * δ₁ * #F ≤ ε * δ * #F := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
  have h7 : δ * (ε * #F) ≤ δ * #(F \ U) := mul_le_mul_of_nonneg_left hR.le hδ.le
  linarith

/-! ### Tilings up to a share `ρ` -/

/-- `F` is, up to the share `ρ`, a disjoint union of sets each of which fills at least the share
`1 - ε` of a right translate of a member of `𝓢`. -/
def TiledUpTo (𝓢 : Finset (Finset G)) (ε ρ : ℝ) (F : Finset G) : Prop :=
  ∃ (𝓟 : Finset (Finset G)) (U : Finset G),
    (𝓟 : Set (Finset G)).PairwiseDisjoint id ∧
    (∀ P ∈ 𝓟, P ⊆ U ∧ ∃ S ∈ 𝓢, ∃ c, P ⊆ tile S c ∧ (1 - ε) * #S ≤ #P) ∧
    (∀ u ∈ U, ∃ P ∈ 𝓟, u ∈ P) ∧ U ⊆ F ∧ (1 - ρ) * #F ≤ #U

theorem TiledUpTo.mono {𝓢 : Finset (Finset G)} {ε ρ ρ' : ℝ} {F : Finset G}
    (h : TiledUpTo 𝓢 ε ρ F) (hρ : ρ ≤ ρ') : TiledUpTo 𝓢 ε ρ' F := by
  obtain ⟨𝓟, U, hd, hP, hcov, hUF, hc⟩ := h
  exact ⟨𝓟, U, hd, hP, hcov, hUF,
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hc⟩

open Classical in
/-- One round: translates of one more shape `S` cover the share `ε / 2`, and the rest is tiled as
before. -/
theorem tiledUpTo_step {𝓢 : Finset (Finset G)} {K S F : Finset G} {δ δ₁ δ₂ ε ρ : ℝ}
    (h0 : 0 < ε) (h1 : ε < 1 / 2) (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hδ₁ : 0 ≤ δ₁)
    (h3 : 3 * δ₁ ≤ ε * δ) (hS : Invariant (K.image fun k ↦ k⁻¹) δ₁ S) (h21 : δ₂ ≤ δ₁)
    (h2S : (#S : ℝ) * δ₂ ≤ 1 / 2) (hF : Invariant (K ∪ S) δ₂ F)
    (hQ : ∀ F, Invariant K δ F → TiledUpTo 𝓢 ε ρ F) :
    TiledUpTo (insert S 𝓢) ε (max ε (ρ * (1 - ε / 2))) F := by
  obtain ⟨𝓟, C, U, hd, hP, hcov, hCD, hU, hcard, hbig⟩ :=
    exists_greedy S (by linarith : ε ≤ 1) {c ∈ F | tile S c ⊆ F}
  have hUF : U ⊆ F := by
    intro g hg
    obtain ⟨c, hc, h⟩ := (hU g).1 hg
    exact (mem_filter.1 (hCD hc)).2 h
  have hD := card_le_two_mul_card_base hF subset_union_right h2S
  have hUD : ε * #{c ∈ F | tile S c ⊆ F} ≤ #U := mul_card_le_of_inter hS.1 hbig
  have hP' : ∀ P ∈ 𝓟, P ⊆ U ∧
      ∃ S' ∈ insert S 𝓢, ∃ c, P ⊆ tile S' c ∧ (1 - ε) * #S' ≤ #P :=
    fun P h ↦ ⟨(hP P h).1, S, mem_insert_self S 𝓢, (hP P h).2⟩
  have hF0 : (0 : ℝ) ≤ #F := Nat.cast_nonneg _
  have hsplit : (#(F \ U) : ℝ) + #U = #F := by
    exact_mod_cast card_sdiff_add_card_eq_card hUF
  by_cases hR : (#(F \ U) : ℝ) ≤ ε * #F
  · refine ⟨𝓟, U, hd, hP', hcov, hUF, ?_⟩
    have h4 : ε * #F ≤ max ε (ρ * (1 - ε / 2)) * #F :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hF0
    linarith
  · have hinv := invariant_sdiff h0 h1 hδ hδ₁ h3 h21 hS (hF.mono subset_union_left le_rfl) hU hUF
      hcard (not_le.1 hR)
    obtain ⟨𝓠, V, hd', hQ', hcov', hVR, hV⟩ := hQ _ hinv
    have hUV : Disjoint U V := disjoint_of_subset_right hVR Finset.disjoint_sdiff
    refine ⟨𝓟 ∪ 𝓠, U ∪ V, ?_, ?_, ?_, union_subset hUF (hVR.trans sdiff_subset), ?_⟩
    · rw [coe_union, Set.pairwiseDisjoint_union]
      refine ⟨hd, hd', fun P h5 Q h6 _ ↦ ?_⟩
      exact disjoint_of_subset_left (hP P (mem_coe.1 h5)).1
        (disjoint_of_subset_right (hQ' Q (mem_coe.1 h6)).1 hUV)
    · intro P h5
      rcases mem_union.1 h5 with h5 | h5
      · exact ⟨(hP' P h5).1.trans subset_union_left, (hP' P h5).2⟩
      · obtain ⟨h6, S', h7, h8⟩ := hQ' P h5
        exact ⟨h6.trans subset_union_right, S', mem_insert_of_mem h7, h8⟩
    · intro u h5
      rcases mem_union.1 h5 with h5 | h5
      · obtain ⟨P, h6, h7⟩ := hcov u h5
        exact ⟨P, mem_union.2 (Or.inl h6), h7⟩
      · obtain ⟨P, h6, h7⟩ := hcov' u h5
        exact ⟨P, mem_union.2 (Or.inr h6), h7⟩
    · have h5 : (#(U ∪ V) : ℝ) = #U + #V := by
        exact_mod_cast card_union_eq_card_add_card.2 hUV
      have h6 : ρ * (1 - ε / 2) * #F ≤ max ε (ρ * (1 - ε / 2)) * #F :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hF0
      have h7 := mul_le_mul_of_nonneg_left hD h0.le
      have h8 : (#(F \ U) : ℝ) ≤ (1 - ε / 2) * #F := by linarith
      have h9 := mul_le_mul_of_nonneg_left h8 hρ
      rw [h5]
      linarith

/-! ### All rounds -/

/-- Finitely many shapes in `𝓕` tile every sufficiently invariant set up to the share `ρ`. -/
def Quasitiles (𝓕 : Set (Finset G)) (ε ρ : ℝ) : Prop :=
  ∃ (𝓢 : Finset (Finset G)) (K : Finset G) (δ : ℝ), (𝓢 : Set (Finset G)) ⊆ 𝓕 ∧ 0 < δ ∧
    ∀ F, Invariant K δ F → TiledUpTo 𝓢 ε ρ F

theorem Quasitiles.mono {𝓕 : Set (Finset G)} {ε ρ ρ' : ℝ} (h : Quasitiles 𝓕 ε ρ)
    (hρ : ρ ≤ ρ') : Quasitiles 𝓕 ε ρ' := by
  obtain ⟨𝓢, K, δ, h𝓢, hδ, hQ⟩ := h
  exact ⟨𝓢, K, δ, h𝓢, hδ, fun F hF ↦ (hQ F hF).mono hρ⟩

/-- No tiles at all. -/
theorem quasitiles_of_one_le (𝓕 : Set (Finset G)) (ε : ℝ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    Quasitiles 𝓕 ε ρ := by
  refine ⟨∅, ∅, 1, ?_, one_pos, fun F _ ↦ ⟨∅, ∅, ?_, ?_, ?_, empty_subset F, ?_⟩⟩
  · rw [coe_empty]
    exact Set.empty_subset 𝓕
  · rw [coe_empty]
    exact Set.pairwiseDisjoint_empty
  · exact fun P hP ↦ absurd hP (notMem_empty P)
  · exact fun u hu ↦ absurd hu (notMem_empty u)
  · rw [card_empty, Nat.cast_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)

open Classical in
theorem Quasitiles.step {𝓕 : Set (Finset G)} (h : Cofinal 𝓕) {ε ρ : ℝ} (h0 : 0 < ε)
    (h1 : ε < 1 / 2) (hρ : 0 ≤ ρ) (hQ : Quasitiles 𝓕 ε ρ) :
    Quasitiles 𝓕 ε (max ε (ρ * (1 - ε / 2))) := by
  obtain ⟨𝓢, K, δ, h𝓢, hδ, hQ⟩ := hQ
  have hδ₁ : 0 < ε * δ / 3 := by positivity
  obtain ⟨S, hS𝓕, hS⟩ := h (K.image fun k ↦ k⁻¹) (ε * δ / 3) hδ₁
  have hS0 : (0 : ℝ) < #S := Nat.cast_pos.2 hS.1.card_pos
  refine ⟨insert S 𝓢, K ∪ S, min (ε * δ / 3) (1 / 2 / #S), ?_,
    lt_min hδ₁ (div_pos (by norm_num) hS0), fun F hF ↦ ?_⟩
  · rw [coe_insert]
    exact Set.insert_subset hS𝓕 h𝓢
  · exact tiledUpTo_step h0 h1 hρ hδ hδ₁.le (by linarith) hS (min_le_left _ _)
      ((le_div_iff₀' hS0).1 (min_le_right _ _)) hF hQ

theorem quasitiles_pow {𝓕 : Set (Finset G)} (h : Cofinal 𝓕) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < 1 / 2) (n : ℕ) : Quasitiles 𝓕 ε (max ε ((1 - ε / 2) ^ n)) := by
  have h2 : 0 ≤ 1 - ε / 2 := by linarith
  induction n with
  | zero => exact quasitiles_of_one_le 𝓕 ε (by rw [pow_zero]; exact le_max_right _ _)
  | succ n ih =>
    refine (ih.step h h0 h1 (h0.le.trans (le_max_left _ _))).mono (max_le (le_max_left _ _) ?_)
    rw [max_mul_of_nonneg _ _ h2, ← pow_succ]
    refine max_le ((mul_le_of_le_one_right h0.le ?_).trans (le_max_left _ _)) (le_max_right _ _)
    linarith

/-- **The quasi-tiling theorem of Ornstein and Weiss.** -/
theorem exists_quasitiling {𝓕 : Set (Finset G)} (h : Cofinal 𝓕) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < 1 / 2) :
    ∃ (𝓢 : Finset (Finset G)) (K : Finset G) (δ : ℝ), ↑𝓢 ⊆ 𝓕 ∧ 0 < δ ∧
      ∀ F, Invariant K δ F → ∃ 𝓟 : Finset (Finset G),
        (𝓟 : Set (Finset G)).PairwiseDisjoint id ∧
        (∀ P ∈ 𝓟, P ⊆ F ∧ ∃ S ∈ 𝓢, ∃ c, P ⊆ tile S c ∧ (1 - ε) * #S ≤ #P) ∧
        (1 - ε) * #F ≤ ∑ P ∈ 𝓟, (#P : ℝ) := by
  classical
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h0 (by linarith : 1 - ε / 2 < 1)
  obtain ⟨𝓢, K, δ, h𝓢, hδ, hQ⟩ := (quasitiles_pow h h0 h1 n).mono (max_le le_rfl hn.le)
  refine ⟨𝓢, K, δ, h𝓢, hδ, fun F hF ↦ ?_⟩
  obtain ⟨𝓟, U, hd, hP, hcov, hUF, hc⟩ := hQ F hF
  refine ⟨𝓟, hd, fun P h ↦ ⟨(hP P h).1.trans hUF, (hP P h).2⟩, hc.trans ?_⟩
  have h2 : U ⊆ 𝓟.biUnion fun P ↦ P := by
    intro u hu
    obtain ⟨P, h3, h4⟩ := hcov u hu
    exact mem_biUnion.2 ⟨P, h3, h4⟩
  exact_mod_cast (card_le_card h2).trans card_biUnion_le

end NoQuantitativeDye
