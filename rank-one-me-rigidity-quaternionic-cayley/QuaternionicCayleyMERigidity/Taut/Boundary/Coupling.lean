/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Boundary.Statement
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Fundamental domains and subgroups: what the boundary maps of a coupling need

* A set that almost every orbit meets exactly once is a fundamental domain, and a measure with such
  a set of finite measure is σ-finite.
* A group `A` that acts through a bigger group `G` has the centres of measures and the gauge of `G`
  (`HasCentre.through`, `HasGauge.through`).
* A fundamental domain with compact closure in a space on which `G` acts properly gives one of
  finite measure in `G` (`exists_domain_haar`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise

namespace QuaternionicCayleyMERigidity.Lib.Taut.Boundary

section Domain

variable {A Ω : Type*} [Group A] [MeasurableSpace Ω] {m : Measure Ω}

/-- A set that almost every orbit meets exactly once is a fundamental domain. -/
theorem isFundamentalDomain_of_ae_existsUnique [MulAction A Ω] {Y : Set Ω} (hY : MeasurableSet Y)
    (h : ∀ᵐ ω ∂m, ∃! a : A, a • ω ∈ Y) : IsFundamentalDomain A Y m where
  nullMeasurableSet := hY.nullMeasurableSet
  ae_covers := h.mono fun ω hω => hω.exists
  aedisjoint := by
    intro a b hab
    refine measure_mono_null (t := {ω | ¬ ∃! a : A, a • ω ∈ Y}) ?_ (ae_iff.1 h)
    rintro ω ⟨ha, hb⟩ hω
    rw [mem_smul_set_iff_inv_smul_mem] at ha hb
    exact hab (inv_injective (hω.unique ha hb))

/-- A measure with a fundamental domain of finite measure is σ-finite. -/
theorem sigmaFinite_of_domain [Countable A] [MulAction A Ω]
    (hA : ∀ a : A, MeasurePreserving (fun ω : Ω => a • ω) m m) {Y : Set Ω} (hY : MeasurableSet Y)
    (hfin : m Y ≠ ∞) (h : ∀ᵐ ω ∂m, ∃ a : A, a • ω ∈ Y) : SigmaFinite m := by
  refine Measure.sigmaFinite_of_countable
    (S := insert {ω | ¬ ∃ a : A, a • ω ∈ Y} (range fun a : A => (fun ω : Ω => a • ω) ⁻¹' Y))
    ((countable_range _).insert _) ?_ ?_
  · rintro s (rfl | ⟨a, rfl⟩)
    · rw [ae_iff.1 h]
      exact ENNReal.zero_lt_top
    · change m ((fun ω : Ω => a • ω) ⁻¹' Y) < ∞
      rw [(hA a).measure_preimage hY.nullMeasurableSet]
      exact hfin.lt_top
  · refine eq_univ_of_forall fun ω => ?_
    by_cases hω : ∃ a : A, a • ω ∈ Y
    · obtain ⟨a, ha⟩ := hω
      exact ⟨_, mem_insert_of_mem _ (mem_range_self a), ha⟩
    · exact ⟨_, mem_insert _ _, hω⟩

end Domain

section Through

variable {A G S H : Type*} [Group A] [Group G] [MulAction A G] [MulAction G S] [MulAction A S]
  [IsScalarTower A G S] [MulAction G H] [MulAction A H] [IsScalarTower A G H]

theorem HasGauge.through [TopologicalSpace S] (h : HasGauge G S) : HasGauge A S := by
  obtain ⟨κ, h1, h2, h3, h4⟩ := h
  refine ⟨κ, h1, h2, h3, fun a => ?_⟩
  obtain ⟨j, hj, hjκ⟩ := h4 (a • (1 : G))
  refine ⟨j, hj, fun x y => ?_⟩
  have h5 := hjκ x y
  rwa [smul_one_smul, smul_one_smul] at h5

theorem HasCentre.through [MeasurableSpace S] [MeasurableSpace H] (h : HasCentre G S H) :
    HasCentre A S H := by
  obtain ⟨cen, vis, h1, h2, h3, h4⟩ := h
  have he : ∀ a : A, (fun s : S => a • s) = fun s => (a • (1 : G)) • s := fun a =>
    funext fun s => (smul_one_smul G a s).symm
  refine ⟨cen, vis, h1, h2, fun a μ hμ => ?_, fun a z => ?_⟩
  · rw [he a, h3 _ μ hμ, smul_one_smul]
  · rw [he a, ← h4, smul_one_smul]

theorem continuousConstSMul_through [TopologicalSpace S] [ContinuousConstSMul G S] :
    ContinuousConstSMul A S where
  continuous_const_smul a := by
    have he : (fun s : S => a • s) = fun s => (a • (1 : G)) • s :=
      funext fun s => (smul_one_smul G a s).symm
    rw [he]
    exact continuous_const_smul _

theorem isIsometricSMul_through [PseudoEMetricSpace H] [IsIsometricSMul G H] :
    IsIsometricSMul A H where
  isometry_smul a := by
    have he : (fun z : H => a • z) = fun z => (a • (1 : G)) • z :=
      funext fun z => (smul_one_smul G a z).symm
    rw [he]
    exact isometry_smul H _

end Through

section Haar

variable {A G H : Type*} [Group A] [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [MulAction A G] [MulAction G H] [MulAction A H] [IsScalarTower A G H]
  [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [ContinuousSMul G H]

/-- A fundamental domain in `H` with compact closure gives one of finite measure in `G`, if the
elements of `G` that move a base point into a compact set lie in a compact set. -/
theorem exists_domain_haar (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (o : H)
    (hproper : ∀ L : Set H, IsCompact L → ∃ C : Set G, IsCompact C ∧ ∀ g : G, g • o ∈ L → g ∈ C)
    {F : Set H} (hF : MeasurableSet F) (hFc : IsCompact (closure F))
    (hFu : ∀ y : H, ∃! a : A, a • y ∈ F) :
    ∃ D : Set G, IsFundamentalDomain A D μ ∧ μ D ≠ ∞ := by
  have hm : Measurable fun g : G => g • o := (continuous_id.smul continuous_const).measurable
  refine ⟨(fun g : G => g • o) ⁻¹' F, ?_, ?_⟩
  · refine IsFundamentalDomain.mk' (hm hF).nullMeasurableSet fun g => ?_
    simpa only [mem_preimage, smul_assoc] using hFu (g • o)
  · obtain ⟨C, hC, hsub⟩ := hproper _ hFc
    exact ((measure_mono fun g hg => hsub g (subset_closure hg)).trans_lt hC.measure_lt_top).ne

end Haar

end QuaternionicCayleyMERigidity.Lib.Taut.Boundary
