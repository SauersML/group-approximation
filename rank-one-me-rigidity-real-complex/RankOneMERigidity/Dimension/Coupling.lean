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

/-- A point of `Ω`, seen only through the `H`-invariant sets. -/
structure Inv (H Ω : Type) where
  /-- The point. -/
  val : Ω

instance instMeasurableSpaceInv : MeasurableSpace (Inv H Ω) :=
  (invariantSets H Ω).comap Inv.val

theorem measurableSet_inv {E : Set (Inv H Ω)} :
    MeasurableSet E ↔ MeasurableSet (Inv.mk ⁻¹' E : Set Ω) ∧
      ∀ h : H, (fun w : Ω => h • w) ⁻¹' (Inv.mk ⁻¹' E) = Inv.mk ⁻¹' E := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact measurableSet_invariantSets.1 hF
  · exact fun h => ⟨Inv.mk ⁻¹' E, measurableSet_invariantSets.2 h, rfl⟩

instance : MulAction G (Inv H Ω) where
  smul g w := ⟨g • w.val⟩
  one_smul w := congrArg Inv.mk (one_smul G w.val)
  mul_smul a b w := congrArg Inv.mk (mul_smul a b w.val)

theorem measurableConstSMul_inv (hG : ∀ g : G, Measurable fun w : Ω => g • w) :
    MeasurableConstSMul G (Inv H Ω) := by
  refine ⟨fun g => fun E hE => ?_⟩
  rw [measurableSet_inv] at hE ⊢
  refine ⟨(hG g) hE.1, fun h => ?_⟩
  ext w
  change Inv.mk (g • h • w) ∈ E ↔ Inv.mk (g • w) ∈ E
  rw [smul_comm]
  exact Set.ext_iff.1 (hE.2 h) (g • w)

theorem measurable_mk : Measurable (Inv.mk : Ω → Inv H Ω) :=
  fun _ hE => (measurableSet_inv.1 hE).1

/-- The measure of the part in the fundamental domain. -/
noncomputable def nu (H : Type) [Group H] [MulAction H Ω] (μ : Measure Ω) (Y : Set Ω) :
    Measure (Inv H Ω) :=
  (μ.restrict Y).map Inv.mk

theorem nu_apply (μ : Measure Ω) (Y : Set Ω) {E : Set (Inv H Ω)} (hE : MeasurableSet E) :
    nu H μ Y E = μ (Inv.mk ⁻¹' E ∩ Y) := by
  unfold nu
  rw [Measure.map_apply measurable_mk hE, Measure.restrict_apply (measurableSet_inv.1 hE).1]

theorem isFiniteMeasure_nu (μ : Measure Ω) (Y : Set Ω) (hY : μ Y ≠ ⊤) :
    IsFiniteMeasure (nu H μ Y) := by
  refine ⟨?_⟩
  rw [nu_apply μ Y MeasurableSet.univ]
  exact lt_of_le_of_lt (measure_mono Set.inter_subset_right) hY.lt_top

/-- `G` preserves the measure: translates of a fundamental domain are fundamental domains. -/
theorem smulInvariant_nu [Countable H] (μ : Measure Ω)
    (hG : ∀ g : G, MeasurePreserving (fun w : Ω => g • w) μ μ)
    (hH : ∀ h : H, MeasurePreserving (fun w : Ω => h • w) μ μ)
    {Y : Set Ω} (hYm : MeasurableSet Y) (hY : ∀ᵐ w ∂μ, ∃! h : H, h • w ∈ Y) :
    SMulInvariantMeasure G (Inv H Ω) (nu H μ Y) := by
  refine ⟨fun g E hE => ?_⟩
  haveI : MeasurableConstSMul H Ω := ⟨fun h => (hH h).measurable⟩
  haveI : SMulInvariantMeasure H Ω μ := ⟨fun h s hs => (hH h).measure_preimage hs.nullMeasurableSet⟩
  have hFD : IsFundamentalDomain H Y μ := isFundamentalDomain_of_ae μ hYm hY
  have hgY : IsFundamentalDomain H (g • Y) μ := by
    have h := hFD.preimage_of_equiv (ν := μ) (f := fun w : Ω => g⁻¹ • w)
      (hG g⁻¹).quasiMeasurePreserving (e := id) Function.bijective_id fun h w => smul_comm _ _ _
    have e : (fun w : Ω => g⁻¹ • w) ⁻¹' Y = g • Y := Set.preimage_smul_inv g Y
    rwa [e] at h
  have hm : MeasurableSet ((fun w : Inv H Ω => g • w) ⁻¹' E) :=
    (measurableConstSMul_inv (H := H) fun g => (hG g).measurable).measurable_const_smul g hE
  rw [nu_apply μ Y hm, nu_apply μ Y hE]
  have hE' := measurableSet_inv.1 hE
  set F : Set Ω := Inv.mk ⁻¹' E with hF
  change μ ((fun w : Ω => g • w) ⁻¹' F ∩ Y) = μ (F ∩ Y)
  have h1 : μ ((fun w : Ω => g • w) ⁻¹' F ∩ Y) = μ (F ∩ g • Y) := by
    have e : (fun w : Ω => g • w) ⁻¹' (F ∩ g • Y) = (fun w : Ω => g • w) ⁻¹' F ∩ Y := by
      ext w
      change g • w ∈ F ∧ g • w ∈ g • Y ↔ g • w ∈ F ∧ w ∈ Y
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
    haveI := measurableConstSMul_inv (H := H) (Ω := Ω) fun g : G => (hG g).measurable
    ∃ (N : Type) (_ : TracialVonNeumannAlgebra N) (π : Mono (Inv H Ω) G →* N),
      (∀ a, π (star a) = star (π a)) ∧ (∀ a, τ (π a) = phi (nu H μ Y) a) ∧
      ∀ x : N, Spans (Set.range π) x := by
  haveI := measurableConstSMul_inv (H := H) (Ω := Ω) fun g : G => (hG g).measurable
  haveI := isFiniteMeasure_nu (H := H) μ Y hYf
  haveI := smulInvariant_nu (G := G) μ hG hH hYm hY
  exact exists_crossed (nu H μ Y)

end RankOneMERigidity.Lib.Dim
