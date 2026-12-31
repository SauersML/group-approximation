/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Dimension.Crossed
public import RankOneMERigidity.Dimension.Vertex
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# The tracial algebra of a coupling

For commuting actions of `G` and `H` on `Ω` and a fundamental domain `Y` of `H`, the group `G`
acts on the invariant sets of `H`, preserving `μ (E ∩ Y)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory
open scoped Pointwise

namespace RankOneMERigidity.Lib.Dim

variable {G H Ω : Type} [Group G] [Group H] [MulAction G Ω] [MulAction H Ω] [SMulCommClass G H Ω]
  [m0 : MeasurableSpace Ω]

/-- The σ-algebra of the `H`-invariant measurable sets. -/
@[reducible] def invariantSets (H Ω : Type) [Group H] [MulAction H Ω] [m0 : MeasurableSpace Ω] :
    MeasurableSpace Ω :=
  ⨅ h : H, @MeasurableSpace.invariants Ω m0 fun w => h • w

theorem measurableSet_invariantSets {E : Set Ω} :
    MeasurableSet[invariantSets H Ω] E ↔
      MeasurableSet E ∧ ∀ h : H, (fun w : Ω => h • w) ⁻¹' E = E := by
  unfold invariantSets
  rw [MeasurableSpace.measurableSet_iInf]
  refine ⟨fun h => ⟨(MeasurableSpace.measurableSet_invariants.1 (h 1)).1, fun g =>
    (MeasurableSpace.measurableSet_invariants.1 (h g)).2⟩, fun h g =>
    MeasurableSpace.measurableSet_invariants.2 ⟨h.1, h.2 g⟩⟩

/-- `Ω` with the σ-algebra of the `H`-invariant measurable sets. -/
def Inv (_H : Type) (Ω : Type) : Type := Ω

instance instMeasurableSpaceInv : MeasurableSpace (Inv H Ω) := invariantSets H Ω

theorem measurableSet_inv {E : Set Ω} :
    @MeasurableSet (Inv H Ω) instMeasurableSpaceInv E ↔
      @MeasurableSet Ω m0 E ∧ ∀ h : H, (fun w : Ω => h • w) ⁻¹' E = E :=
  measurableSet_invariantSets

instance : MulAction G (Inv H Ω) := inferInstanceAs (MulAction G Ω)

theorem measurableConstSMul_inv (hG : ∀ g : G, Measurable fun w : Ω => g • w) :
    MeasurableConstSMul G (Inv H Ω) := by
  refine ⟨fun g => fun E hE => ?_⟩
  rw [measurableSet_inv] at hE ⊢
  refine ⟨(hG g) hE.1, fun h => ?_⟩
  ext w
  change g • h • w ∈ (E : Set Ω) ↔ g • w ∈ (E : Set Ω)
  rw [smul_comm]
  exact Set.ext_iff.1 (hE.2 h) (g • w)

/-- The measure of the part in the fundamental domain. -/
noncomputable def nu (μ : Measure Ω) (Y : Set Ω) : Measure (Inv H Ω) :=
  @Measure.trim Ω (invariantSets H Ω) m0 (μ.restrict Y) fun _ hE =>
    (measurableSet_invariantSets.1 hE).1

theorem nu_apply (μ : Measure Ω) (Y : Set Ω) {E : Set (Inv H Ω)} (hE : MeasurableSet E) :
    nu (H := H) μ Y E = μ ((E : Set Ω) ∩ Y) := by
  refine (trim_measurableSet_eq _ hE).trans ?_
  exact Measure.restrict_apply (measurableSet_inv.1 hE).1

theorem isFiniteMeasure_nu (μ : Measure Ω) (Y : Set Ω) (hY : μ Y ≠ ⊤) :
    IsFiniteMeasure (nu (H := H) μ Y) := by
  refine ⟨?_⟩
  rw [nu_apply μ Y MeasurableSet.univ]
  exact lt_of_le_of_lt (measure_mono Set.inter_subset_right) hY.lt_top

/-- `G` preserves the measure: translates of a fundamental domain are fundamental domains. -/
theorem smulInvariant_nu [Countable H] (μ : Measure Ω)
    (hG : ∀ g : G, MeasurePreserving (fun w : Ω => g • w) μ μ)
    (hH : ∀ h : H, MeasurePreserving (fun w : Ω => h • w) μ μ)
    {Y : Set Ω} (hYm : MeasurableSet Y) (hY : ∀ᵐ w ∂μ, ∃! h : H, h • w ∈ Y) :
    SMulInvariantMeasure G (Inv H Ω) (nu (H := H) μ Y) := by
  refine ⟨fun g E hE => ?_⟩
  haveI : MeasurableConstSMul H Ω := ⟨fun h => (hH h).measurable⟩
  haveI : SMulInvariantMeasure H Ω μ := ⟨fun h s hs => (hH h).measure_preimage hs.nullMeasurableSet⟩
  have hFD : IsFundamentalDomain H Y μ := isFundamentalDomain_of_ae μ hYm hY
  have hgY : IsFundamentalDomain H (g • Y) μ := by
    have h := hFD.preimage_of_equiv (ν := μ) (f := fun w : Ω => g⁻¹ • w)
      (hG g⁻¹).quasiMeasurePreserving (e := id) Function.bijective_id fun h w => smul_comm _ _ _
    have e : (fun w : Ω => g⁻¹ • w) ⁻¹' Y = g • Y := Set.preimage_smul_inv g Y
    rwa [e] at h
  have hm : MeasurableSet (@Set.preimage (Inv H Ω) (Inv H Ω) (fun w => g • w) E) :=
    (measurableConstSMul_inv (H := H) fun g => (hG g).measurable).measurable_const_smul g hE
  rw [nu_apply μ Y hm, nu_apply μ Y hE]
  have hE' := measurableSet_inv.1 hE
  have h1 : μ ((fun w : Ω => g • w) ⁻¹' (E : Set Ω) ∩ Y) = μ ((E : Set Ω) ∩ g • Y) := by
    have e : (fun w : Ω => g • w) ⁻¹' ((E : Set Ω) ∩ g • Y) =
        (fun w : Ω => g • w) ⁻¹' (E : Set Ω) ∩ Y := by
      ext w
      change g • w ∈ (E : Set Ω) ∧ g • w ∈ g • Y ↔ g • w ∈ (E : Set Ω) ∧ w ∈ Y
      rw [Set.smul_mem_smul_set_iff]
    rw [← e]
    exact (hG g).measure_preimage (hE'.1.inter (by
      rw [← Set.preimage_smul_inv]
      exact hYm.preimage (hG g⁻¹).measurable)).nullMeasurableSet
  exact h1.trans (hgY.measure_set_eq hFD hE'.1 fun h => hE'.2 h)

/-- **The tracial algebra of a coupling.** -/
theorem exists_coupling_algebra [Countable H] (μ : Measure Ω)
    (hG : ∀ g : G, MeasurePreserving (fun w : Ω => g • w) μ μ)
    (hH : ∀ h : H, MeasurePreserving (fun w : Ω => h • w) μ μ)
    {Y : Set Ω} (hYm : MeasurableSet Y) (hYf : μ Y ≠ ⊤) (hY : ∀ᵐ w ∂μ, ∃! h : H, h • w ∈ Y) :
    ∃ (N : Type) (_ : TracialVonNeumannAlgebra N) (π : Mono (Inv H Ω) G →* N),
      (∀ a, π (star a) = star (π a)) ∧ (∀ a, τ (π a) = phi (nu (H := H) μ Y) a) ∧
      ∀ x : N, Spans (Set.range π) x := by
  haveI := measurableConstSMul_inv (H := H) (Ω := Ω) fun g : G => (hG g).measurable
  haveI := isFiniteMeasure_nu (H := H) μ Y hYf
  haveI := smulInvariant_nu (G := G) μ hG hH hYm hY
  exact exists_crossed (nu (H := H) μ Y)

end RankOneMERigidity.Lib.Dim
