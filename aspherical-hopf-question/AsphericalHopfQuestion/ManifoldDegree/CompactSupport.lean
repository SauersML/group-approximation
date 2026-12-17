/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Construction.Degree
public import AsphericalHopfQuestion.Construction.Filling
public import AsphericalHopfQuestion.Construction.Loops
public import AsphericalHopfQuestion.Construction.StepSpace
public import AsphericalHopfQuestion.Construction.Transport
public import AsphericalHopfQuestion.Topology.Paths
public import AsphericalHopfQuestion.Construction.ZeroUnion

/-!
# Compact supports, and the homology of the complement of a compact set in `ℝⁿ`

* `exists_compact_support`: for every class `a` of singular homology of a space `X` there is a
  compact set `K` such that `a` comes from every subset that contains `K`.
* `isZero_homology_compl_of_isCompact`: if `C` is a compact subset of a real vector space of
  dimension `n ≥ 2`, then the complement of `C` has no homology in the degrees from `n` on.

The second statement is Hatcher, *Algebraic Topology*, Lemma 3.27 (b), for `ℝⁿ`, by the long exact
sequence of the pair. For a finite union of compact convex sets it is
`isZero_homology_compl_iUnion`. A class of the complement of `C` misses a neighbourhood of `C`, so
it misses a finite union of closed balls that covers `C`.

No human expert has reviewed this.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AsphericalHopfQuestion.ManifoldDegree

open CategoryTheory CategoryTheory.Limits
open AsphericalHopfQuestion.Construction
open AsphericalHopfQuestion.Singular
open AsphericalHopfQuestion.Singular.AffineBarycentricSubdivision

noncomputable section

/-! ## 1. Compact supports -/

/-- Every singular chain lives on a compact set. -/
theorem exists_compact_chain {X : TopCat.{0}} (n : ℕ) (c : singularChainGroup ℤ X n) :
    ∃ K : Set X, IsCompact K ∧ c ∈ subChainSubmodule ℤ X K n := by
  have hc : c ∈ Submodule.span ℤ (Set.range (chainGenerator ℤ X n)) := by
    rw [chainGenerator_span_top]
    exact Submodule.mem_top
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, rfl⟩ := hx
    have hσ : IsSubordinate (Set.range (mvSimplexMap σ)) σ := Set.Subset.refl _
    exact ⟨Set.range (mvSimplexMap σ), isCompact_range (mvSimplexMap σ).continuous,
      chainGenerator_mem_subChainSubmodule hσ⟩
  | zero => exact ⟨∅, isCompact_empty, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨K, hK, hxK⟩ := hx
    obtain ⟨L, hL, hyL⟩ := hy
    exact ⟨K ∪ L, hK.union hL, Submodule.add_mem _
      (subChainSubmodule_mono Set.subset_union_left n hxK)
      (subChainSubmodule_mono Set.subset_union_right n hyL)⟩
  | smul r x _ hx =>
    obtain ⟨K, hK, hxK⟩ := hx
    exact ⟨K, hK, Submodule.smul_mem _ r hxK⟩

/-- Every homology class is represented by a cycle on a compact set. -/
theorem exists_compact_cycle {X : TopCat.{0}} (i : ℕ) (a : (singularChainComplex ℤ X).homology i) :
    ∃ K : Set X, IsCompact K ∧ ∀ S : Set X, K ⊆ S →
      ∃ b : (subChainComplex ℤ X S).homology i, hc i (suppι ℤ X S) b = a := by
  obtain ⟨z, hz⟩ := homologyπ_surjective (singularChainComplex ℤ X) i a
  obtain ⟨c, hcz⟩ : ∃ c : singularChainGroup ℤ X i,
      c = ((singularChainComplex ℤ X).iCycles i).hom z := ⟨_, rfl⟩
  have hcyc : ((singularChainComplex ℤ X).d i ((ComplexShape.down ℕ).next i)).hom c = 0 := by
    rw [hcz]
    exact congrArg (fun m => m.hom z) (HomologicalComplex.iCycles_d (singularChainComplex ℤ X) i
      ((ComplexShape.down ℕ).next i))
  obtain ⟨K, hK, hcK⟩ := exists_compact_chain i c
  refine ⟨K, hK, fun S hS => ?_⟩
  obtain ⟨cS, hcS⟩ : ∃ cS : subChainSubmodule ℤ X S i, (cS : singularChainGroup ℤ X i) = c :=
    ⟨⟨c, subChainSubmodule_mono hS i hcK⟩, rfl⟩
  have hcond : (ConcreteCategory.hom ((forget₂ (ModuleCat.{0} ℤ) Ab).map
      ((subChainComplex ℤ X S).d i ((ComplexShape.down ℕ).next i)))) cS = 0 := by
    show ((subChainComplex ℤ X S).d i ((ComplexShape.down ℕ).next i)).hom cS = 0
    have hinj : Function.Injective
        ((suppι ℤ X S).f ((ComplexShape.down ℕ).next i)).hom :=
      Subtype.val_injective (p := fun c : singularChainGroup ℤ X ((ComplexShape.down ℕ).next i) =>
        c ∈ subChainSubmodule ℤ X S ((ComplexShape.down ℕ).next i))
    apply hinj
    rw [map_zero]
    have h := congrArg (fun m => m.hom cS) ((suppι ℤ X S).comm i ((ComplexShape.down ℕ).next i))
    exact h.symm.trans ((congrArg (fun x : singularChainGroup ℤ X i =>
      ((singularChainComplex ℤ X).d i ((ComplexShape.down ℕ).next i)).hom x) hcS).trans hcyc)
  obtain ⟨zS, hzS⟩ : ∃ zS : (subChainComplex ℤ X S).cycles i,
      ((subChainComplex ℤ X S).iCycles i).hom zS = cS :=
    ⟨(subChainComplex ℤ X S).cyclesMk cS ((ComplexShape.down ℕ).next i) rfl hcond,
      HomologicalComplex.i_cyclesMk (subChainComplex ℤ X S) cS ((ComplexShape.down ℕ).next i) rfl
        hcond⟩
  have hcyceq : (HomologicalComplex.cyclesMap (suppι ℤ X S) i).hom zS = z := by
    apply (ModuleCat.mono_iff_injective ((singularChainComplex ℤ X).iCycles i)).1 inferInstance
    have hL := congrArg (fun m => m.hom zS) (HomologicalComplex.cyclesMap_i (suppι ℤ X S) i)
    exact hL.trans ((congrArg (fun x => ((suppι ℤ X S).f i).hom x) hzS).trans (hcS.trans hcz))
  refine ⟨((subChainComplex ℤ X S).homologyπ i).hom zS, ?_⟩
  have hnat := congrArg (fun m => m.hom zS)
    (HomologicalComplex.homologyπ_naturality (suppι ℤ X S) i)
  exact hnat.trans ((congrArg (fun x => ((singularChainComplex ℤ X).homologyπ i).hom x)
    hcyceq).trans hz)

/-- **Compact supports.**  Every class comes from each set that contains a certain compact set. -/
theorem exists_compact_support {X : Type} [TopologicalSpace X] (i : ℕ) (a : Homology i X) :
    ∃ K : Set X, IsCompact K ∧ ∀ S : Set X, K ⊆ S →
      ∃ b : Homology i S, (homologyMap i (valMap S)).hom b = a := by
  obtain ⟨K, hK, h⟩ := exists_compact_cycle (X := TopCat.of X) i a
  refine ⟨K, hK, fun S hS => ?_⟩
  obtain ⟨b, hb⟩ := h S hS
  refine ⟨hc i (asIso (subChainCorestrict ℤ (TopCat.of X) S)).inv b, ?_⟩
  have e : hc i (chMap ℤ (sInclusion (X := TopCat.of X) S))
      (hc i (asIso (subChainCorestrict ℤ (TopCat.of X) S)).inv b) = a := by
    rw [← corestrict_ι, hc_comp]
    exact (congrArg (fun x => hc i (suppι ℤ (TopCat.of X) S) x)
      (hc_inv_hom i (asIso (subChainCorestrict ℤ (TopCat.of X) S)) b)).trans hb
  exact e

/-- The same for a class of a subset `U`: it comes from each `S` with `K ⊆ S ⊆ U`. -/
theorem exists_compact_support_subset {X : Type} [TopologicalSpace X] (i : ℕ) {U : Set X}
    (a : Homology i U) : ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧
      ∀ (S : Set X) (_ : K ⊆ S) (h : S ⊆ U), ∃ b : Homology i S, (setIncl i h).hom b = a := by
  obtain ⟨K, hK, h⟩ := exists_compact_support i a
  refine ⟨Subtype.val '' K, hK.image continuous_subtypeVal, ?_, fun S hKS hSU => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · obtain ⟨b, hb⟩ := h (Subtype.val ⁻¹' S) fun x hx => hKS ⟨x, hx, rfl⟩
    let g : C(↥(Subtype.val ⁻¹' S : Set U), S) :=
      ⟨fun x => ⟨x.1.1, x.2⟩, (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
    have e : homologyMap i g ≫ setIncl i hSU
        = homologyMap i (valMap (Subtype.val ⁻¹' S : Set U)) :=
      (homologyMap_comp i g (restrictMap (.id X) (mapsTo_id_of_subset hSU))).symm.trans
        (congrArg (homologyMap i) (ContinuousMap.ext fun _ => rfl))
    exact ⟨(homologyMap i g).hom b, (congrArg (fun m => m.hom b) e).trans hb⟩

/-! ## 2. Complements of compact sets -/

/-- **The complement of a compact set in `ℝⁿ` has no homology in the degrees from `n` on.** -/
theorem isZero_homology_compl_of_isCompact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (hk : 1 ≤ k) (hE : Module.finrank ℝ E = k + 1) {C : Set E}
    (hC : IsCompact C) {i : ℕ} (hi : k + 1 ≤ i) : IsZero (Homology i ↥(Cᶜ)) := by
  have h₀ : ∀ a : Homology i ↥(Cᶜ), a = 0 := fun a => by
    obtain ⟨K, hK, hKC, hKS⟩ := exists_compact_support_subset i a
    have hr₀ : ∀ x : E, ∃ r : ℝ, 0 < r ∧ (x ∈ C → Metric.closedBall x r ⊆ Kᶜ) := fun x => by
      by_cases hx : x ∈ C
      · have hxK : Kᶜ ∈ nhds x := hK.isClosed.isOpen_compl.mem_nhds fun h => hKC h hx
        obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hxK
        exact ⟨r, hr, fun _ => hr'⟩
      · exact ⟨1, one_pos, fun h => absurd h hx⟩
    choose r hr hrK using hr₀
    obtain ⟨t, ht, hCt⟩ := hC.elim_nhds_subcover (fun x => Metric.closedBall x (r x))
      fun x _ => Metric.closedBall_mem_nhds x (hr x)
    have hsub : (⋃ j : t, Metric.closedBall (j : E) (r j))ᶜ ⊆ Cᶜ :=
      Set.compl_subset_compl.2 fun x hx => by
        obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hCt hx)
        exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩
    have hKt : K ⊆ (⋃ j : t, Metric.closedBall (j : E) (r j))ᶜ := fun x hx h => by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
      exact hrK j (ht j j.2) hj hx
    obtain ⟨b, hb⟩ := hKS _ hKt hsub
    haveI := ModuleCat.subsingleton_of_isZero (isZero_homology_compl_iUnion hk hE
      (C := fun j : t => Metric.closedBall (j : E) (r j)) (fun _ => isCompact_closedBall _ _)
      (fun _ => convex_closedBall _ _) hi)
    rw [← hb, Subsingleton.elim b 0, map_zero]
  haveI : Subsingleton (Homology i ↥(Cᶜ)) := ⟨fun a b => (h₀ a).trans (h₀ b).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

end

end AsphericalHopfQuestion.ManifoldDegree
