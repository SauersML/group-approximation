/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Kun.KunDiagonalPartition
public import SoficSectionConjecture.Library.Kun.KunLocalNeighborhood
public import SoficSectionConjecture.Library.Kun.KunRefinedInvariance
public import SoficSectionConjecture.Library.Kun.KunSelectiveRepairExpansion

/-!
# Constructing Kun's expander decomposition

After G. Kun, *On sofic approximations of Property (T) groups* (arXiv:1606.04471).
-/

@[expose] public section

namespace GroupApproximation
namespace KunDecomposition

open KunDiagonalPartition
open KunLocalNeighborhood
open KunLocalNeighborhood.SoficApproximation
open KunSupport
open KunMarkerSelection
open KunRepairGraph
open KunBadBlocks
open KunSelectiveRepairGraph
open KunSelectiveRepairExpansion
open KunRefinedInvariance
open KunUniformMovement
open KunUniformRounding

variable {G : Type} [Group G] [Infinite G]

/-- A positive real cut constant admits a finite neighborhood multiplicity
large enough for the repair charging argument. -/
theorem exists_neighborhoodMultiplicity {γ : ℝ} (hγ : 0 < γ) :
    ∃ q : ℕ, 2 ≤ γ * q := by
  obtain ⟨q, hq⟩ := exists_nat_gt (2 / γ)
  refine ⟨q, ?_⟩
  have hmul : γ * (2 / γ) < γ * (q : ℝ) :=
    mul_lt_mul_of_pos_left hq hγ
  have hcancel : γ * (2 / γ) = 2 := by
    field_simp
  rw [hcancel] at hmul
  exact hmul.le

/-- Kun's expander decomposition, with every repair datum constructed, on the
given sofic approximation itself. -/
theorem exists_expanderDecomposition
    {Q : Finset G} {ε : ℝ} (hQ : IsKazhdanPair.{0, 0} G Q ε)
    (S : Finset G) (hQS : Q ⊆ S) (hone : 1 ∈ S) (hεone : ε ≤ 1)
    (hsymm : ∀ g ∈ S, g⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (A : SoficApproximation G) :
    Nonempty (ExpanderDecomposition A S) := by
  classical
  obtain ⟨P, hcrossing, hglobal⟩ :=
    exists_partition hQ S hQS hone hεone A
  let γ := uniformInputCutThreshold S (movementConstant S ε + 1)
  have hS : S.Nonempty := ⟨1, hone⟩
  have hγ : 0 < γ := uniformInputCutThreshold_pos S hS _
  obtain ⟨q, hq⟩ := exists_neighborhoodMultiplicity hγ
  let r := witnessRadius S hsymm hgen q
  let K := (S.card + 1) ^ r + (S.card + 1) ^ (2 * r)
  let X : ℕ → FiniteMultiGraph := fun n ↦
    generatorGraph (A.model n) S (A.map n)
  let E : ∀ n, Finset (A.model n) := fun n ↦
    KunLocalNeighborhood.SoficApproximation.localNeighborhoodBad
      A S hsymm hgen q n
  let B : ∀ n, Finset (A.model n) := fun n ↦
    badVertices (X n) (P n) (E n) K
  have hmarkerExists (n : ℕ) :
      ∃ marker : GoodCrossingStub (X n) (P n) (B n) → A.model n,
        (∀ s, marker s ≠ stubEndpoint (X n) (P n) s.1) ∧
        (∀ s, marker s ∉ E n) ∧
        (∀ s, marker s ∈ (P n).block (stubEndpoint (X n) (P n) s.1)) ∧
        (∀ s, forwardNeighborhood (A.model n) (A.map n) S r {marker s} ⊆
          (P n).block (stubEndpoint (X n) (P n) s.1)) ∧
        ∀ s t, s ≠ t →
          Disjoint
            (forwardNeighborhood (A.model n) (A.map n) S r {marker s})
            (forwardNeighborhood (A.model n) (A.map n) S r {marker t}) := by
    apply exists_good_marker_assignment (A.model n) (A.map n) S r
      (P n) (E n) (B n)
    · intro x y hy
      exact mem_badVertices_iff_of_mem_block (X n) (P n) (E n) K hy
    · intro y hy
      simpa [X, B, K, packingCost] using
        (packing_lt_block_of_good (X n) (P n) (E n) K hy)
  let marker : ∀ n, GoodCrossingStub (X n) (P n) (B n) → A.model n :=
    fun n ↦ Classical.choose (hmarkerExists n)
  have marker_spec (n : ℕ) := Classical.choose_spec (hmarkerExists n)
  let marker_ne : ∀ n (s : GoodCrossingStub (X n) (P n) (B n)),
      marker n s ≠ stubEndpoint (X n) (P n) s.1 :=
    fun n ↦ (marker_spec n).1
  have marker_injective (n : ℕ) : Function.Injective (marker n) := by
    intro s t hst
    by_contra hne
    have hdisjoint := (marker_spec n).2.2.2.2 s t hne
    rw [Finset.disjoint_left] at hdisjoint
    have hs0 : marker n s ∈
        forwardNeighborhood (A.model n) (A.map n) S 0 {marker n s} := by
      simp [forwardNeighborhood]
    have ht0 : marker n t ∈
        forwardNeighborhood (A.model n) (A.map n) S 0 {marker n t} := by
      simp [forwardNeighborhood]
    have hs := forwardNeighborhood_mono_time
      (A.model n) (A.map n) S (Nat.zero_le r) {marker n s} hs0
    have ht := forwardNeighborhood_mono_time
      (A.model n) (A.map n) S (Nat.zero_le r) {marker n t} ht0
    exact hdisjoint hs (by simpa [hst] using ht)
  let Z : ℕ → FiniteMultiGraph := fun n ↦
    graph (X n) (P n) (B n) (marker n) (marker_ne n)
  have hE : Negligible (fun n ↦ (Fintype.card (A.model n) : ℝ))
      (fun n ↦ ((E n).card : ℝ)) := by
    simpa [E] using
      (KunLocalNeighborhood.SoficApproximation.localNeighborhoodBad_negligible
        A S hsymm hgen q)
  have hB : Negligible (fun n ↦ (Fintype.card (A.model n) : ℝ))
      (fun n ↦ ((B n).card : ℝ)) := by
    have hmajor := Negligible.add hE
      (Negligible.const_mul (2 * (K : ℝ)) hcrossing)
    apply Negligible.mono_nonneg
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) _ hmajor
    intro n
    have hcard := card_badVertices_le (X n) (P n) (E n) K
    rw [card_crossingStub (X n) (P n)] at hcard
    have hcard' : (B n).card ≤ (E n).card +
        2 * K * ((X n).crossingEdges (P n).block).card := by
      calc
        (B n).card ≤ (E n).card +
            K * (2 * ((X n).crossingEdges (P n).block).card) := by
          change (badVertices (X n) (P n) (E n) K).card ≤ _
          exact hcard
        _ = (E n).card +
            2 * K * ((X n).crossingEdges (P n).block).card := by ring
    exact_mod_cast hcard'
  have hbadSource : Negligible
      (fun n ↦ (Fintype.card (A.model n) : ℝ))
      (fun n ↦ ((badSourceEdges (X n) (B n)).card : ℝ)) := by
    have hmajor := Negligible.const_mul (S.card : ℝ) hB
    apply Negligible.mono_nonneg
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) _ hmajor
    intro n
    exact_mod_cast card_badSourceEdges_generatorGraph_le
      (A.model n) (A.map n) S (B n)
  have hunmatched : Negligible
      (fun n ↦ (Fintype.card (A.model n) : ℝ))
      (fun n ↦ ((editWitness (X n) (P n) (B n)
        (marker n) (marker_ne n)).unmatchedCount : ℝ)) := by
    have hmajor := Negligible.add
      (Negligible.const_mul 3 hcrossing) hbadSource
    apply Negligible.mono_nonneg
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) _ hmajor
    intro n
    exact_mod_cast unmatchedCount_le (X n) (P n) (B n)
      (marker n) (marker_ne n)
  have hedit : Negligible
      (fun n ↦ (Fintype.card (A.model n) : ℝ))
      (fun n ↦ ((X n).editDistance (Z n) (Equiv.refl _) : ℕ)) := by
    have hmajor := Negligible.const_mul 2 hunmatched
    apply Negligible.mono_nonneg
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) _ hmajor
    intro n
    exact_mod_cast
      (editWitness (X n) (P n) (B n) (marker n) (marker_ne n)).editDistance_le_two_mul_unmatchedCount
  refine ⟨{
    blocks := fun n ↦ singletonizeBadBlocks (X n) (P n) (E n) K
    cheeger := γ / 4
    cheeger_pos := div_pos hγ (by norm_num)
    graph := Z
    vertexEquiv := fun n ↦ Equiv.refl (A.model n)
    degreeBound := 2 * (2 * S.card) + 1
    degree_le := by
      intro n
      exact graph_hasDegreeBound (X n) (P n) (B n) (marker n)
        (marker_ne n) (marker_injective n)
        (generatorGraph_hasDegreeBound (A.model n) S (A.map n))
    edit_negligible := by
      apply Negligible.congr hedit
      intro n
      exact_mod_cast
        (FiniteMultiGraph.editDistance_transport_right
          (X n) (Z n) (Equiv.refl _)).symm
    editWitness := fun n ↦ by
      let W := editWitness (X n) (P n) (B n) (marker n) (marker_ne n)
      exact {
        sourceKept := W.sourceKept
        targetKept := W.targetKept
        edgeEquiv := W.edgeEquiv
        preservesEndpoints := by
          intro a
          exact W.preservesEndpoints a }
    unmatched_negligible := by
      apply Negligible.congr hunmatched
      intro n
      rfl
    edge_inside := by
      intro n e
      change
        (singletonizeBadBlocks (X n) (P n) (E n) K).block
            ((Equiv.refl _) ((Z n).first e)) =
          (singletonizeBadBlocks (X n) (P n) (E n) K).block
            ((Equiv.refl _) ((Z n).second e))
      simpa only [Equiv.refl_apply] using
        edge_inside_refined (X n) (P n) (E n) K
          (marker n) (marker_ne n) (marker_spec n).2.2.1 e
    component_expands := by
      intro n y
      apply refined_component_expands (A.model n) (A.map n) S
        (P n) (E n) K (marker n) (marker_ne n) (marker_spec n).2.2.1
        r q
      · intro s
        apply
          KunLocalNeighborhood.SoficApproximation.card_forwardNeighborhood_ge
            A S hsymm hgen q n (marker n s)
        exact (marker_spec n).2.1 s
      · exact (marker_spec n).2.2.2.1
      · exact (marker_spec n).2.2.2.2
      · exact hγ
      · exact hq
      · exact hglobal n
    almost_invariant := by
      intro t ht
      have hold : Negligible
          (fun n ↦ (Fintype.card (A.model n) : ℝ))
          (fun n ↦ ((wordCrossing (P n) (A.map n t)).card : ℝ)) := by
        apply Negligible.mono_nonneg
          (fun _ ↦ by positivity) (fun _ ↦ by positivity) _ hcrossing
        intro n
        exact_mod_cast card_wordCrossing_le_crossingEdges
          (A.model n) (A.map n) S (P n) ht
      have hmajor := Negligible.add hold (Negligible.const_mul 2 hB)
      apply Negligible.mono_nonneg
        (fun _ ↦ by positivity) (fun _ ↦ by positivity) _ hmajor
      intro n
      exact_mod_cast card_wordCrossing_singletonizeBadBlocks_le
        (X n) (P n) (E n) K (A.map n t)
  }⟩

end KunDecomposition
end GroupApproximation
