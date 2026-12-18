/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Ergodic.Translate
public import HyperbolicLatticeCouplings.Taut.Lattice.Action
public import HyperbolicLatticeCouplings.Taut.Lattice.Cutoff
public import HyperbolicLatticeCouplings.Taut.Lattice.Orientation
public import HyperbolicLatticeCouplings.Taut.Lattice.Proper

/-!
# A cocompact lattice acting on its group

Let `Γ` be a torsion-free cocompact lattice in the group `G` of the hyperbolic form over `K`,
the real numbers, the complex numbers or the quaternions. `Γ` acts on `G` by multiplication from
the left. This action is free, properly discontinuous and cocompact, because the action of `G` on
hyperbolic space is proper and `Γ` acts on that space in this way (`isUniformAction_group`).

`exists_latticeData` collects what inducing a representation from `Γ` to `G` needs: Haar measure
is invariant from the right, `Γ` is countable, only finitely many elements of `Γ` move one compact
set of `G` into another, there is a Borel fundamental domain with compact closure, and there is a
continuous function with compact support whose translates sum to 1. The function is the cut-off
function on hyperbolic space, pulled back along `g ↦ g • 0`. All of this is standard.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Topology

namespace HyperbolicLatticeCouplings.Lib.Taut.Kazhdan

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ} {Γ : Subgroup (hypGroup K n)}

theorem continuous_smul_zero : Continuous fun g : hypGroup K n => g • (0 : Hyp K n) :=
  continuous_id.smul continuous_const

/-- A cocompact lattice acts on the group freely, properly discontinuously and cocompactly. -/
theorem isUniformAction_group (hΓ : IsUniformLattice Γ) : IsUniformAction Γ (hypGroup K n) := by
  refine ⟨fun γ => ?_, fun γ g h => ?_, fun L L' hL hL' => ?_, ?_⟩
  · change Continuous fun g : hypGroup K n => (γ : hypGroup K n) * g
    exact continuous_const.mul continuous_id
  · have h1 : (γ : hypGroup K n) * g = g := h
    exact Subtype.ext (mul_eq_right.1 h1)
  · refine ((uniformActionOfLattice K n Γ hΓ).finite_inter _ _ (hL.image continuous_smul_zero)
      (hL'.image continuous_smul_zero)).subset ?_
    rintro γ ⟨g, hg, hγ⟩
    exact ⟨g • (0 : Hyp K n), ⟨g, hg, rfl⟩, γ • g, hγ,
      mul_smul (γ : hypGroup K n) g (0 : Hyp K n)⟩
  · obtain ⟨C, hC, hcov⟩ := hΓ.cocompact
    obtain ⟨L, hL, hLg⟩ := exists_isCompact_of_smul_mem
      (isCompact_singleton (x := (0 : Hyp K n))) hC
    refine ⟨L, hL, fun g => ?_⟩
    obtain ⟨γ, hγ, h⟩ := hcov (g • (0 : Hyp K n))
    rw [← mul_smul] at h
    exact ⟨⟨γ, hγ⟩, hLg (γ * g) ⟨0, rfl, h⟩⟩

/-- A continuous function on the group with compact support whose translates sum to 1. -/
theorem exists_cutoff_group (hΓ : IsUniformLattice Γ) :
    ∃ χ : hypGroup K n → ℝ, Continuous χ ∧ (∀ g, 0 ≤ χ g) ∧ HasCompactSupport χ ∧
      ∀ g, ∑ᶠ γ : Γ, χ (γ • g) = 1 := by
  obtain ⟨ψ, hψ, hψc, hψr, hψ0, -, hψ1⟩ := cutoffOfUniform Γ (Hyp K n) (V K n) Hyp.val
    (uniformActionOfLattice K n Γ hΓ) Hyp.isOpenEmbedding_val
    fun γ => smoothAction K n (γ : hypGroup K n)
  have hB : IsCompact ((Hyp.val : Hyp K n → V K n) ⁻¹' tsupport ψ) :=
    (Hyp.isOpenEmbedding_val.isInducing.isCompact_preimage_iff hψr).2 hψc
  obtain ⟨L, hL, hLg⟩ := exists_isCompact_of_smul_mem (isCompact_singleton (x := (0 : Hyp K n))) hB
  refine ⟨fun g => ψ (Hyp.val (g • (0 : Hyp K n))), ?_, fun g => hψ0 _, ?_, fun g => ?_⟩
  · exact hψ.continuous.comp (Hyp.isOpenEmbedding_val.continuous.comp continuous_smul_zero)
  · refine HasCompactSupport.intro hL fun g hg => ?_
    by_contra hne
    exact hg (hLg g ⟨0, rfl, subset_tsupport ψ hne⟩)
  · refine Eq.trans (finsum_congr fun γ : Γ => ?_) (hψ1 (g • (0 : Hyp K n)))
    exact congrArg (fun y : Hyp K n => ψ (Hyp.val y))
      (mul_smul (γ : hypGroup K n) g (0 : Hyp K n))

/-- **What inducing a representation from a cocompact lattice needs.** -/
theorem exists_latticeData (hΓ : IsUniformLattice Γ) [MeasurableSpace (hypGroup K n)]
    [BorelSpace (hypGroup K n)] (μ : Measure (hypGroup K n)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant ∧ Countable Γ ∧
    (∀ L L' : Set (hypGroup K n), IsCompact L → IsCompact L' →
      {γ : Γ | ∃ g ∈ L, γ • g ∈ L'}.Finite) ∧
    (∃ D : Set (hypGroup K n), MeasurableSet D ∧ IsCompact (closure D) ∧
      ∀ g, ∃! γ : Γ, γ • g ∈ D) ∧
    ∃ χ : hypGroup K n → ℝ, Continuous χ ∧ (∀ g, 0 ≤ χ g) ∧ HasCompactSupport χ ∧
      ∀ g, ∑ᶠ γ : Γ, χ (γ • g) = 1 := by
  have hu := isUniformAction_group hΓ
  haveI := hΓ.discrete
  haveI hc : Countable Γ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  haveI : IsScalarTower Γ (hypGroup K n) (hypGroup K n) :=
    ⟨fun γ g h => mul_assoc (γ : hypGroup K n) g h⟩
  obtain ⟨D, hD, hDc, hDu⟩ := fundamentalDomainOfUniform Γ (hypGroup K n) hu
  have hF : IsFundamentalDomain Γ D μ := IsFundamentalDomain.mk' hD.nullMeasurableSet hDu
  exact ⟨Ergodic.isMulRightInvariant_of_fundamentalDomain hF
    ((measure_mono subset_closure).trans_lt hDc.measure_lt_top).ne, hc, hu.finite_inter,
    ⟨D, hD, hDc, hDu⟩, exists_cutoff_group hΓ⟩

end HyperbolicLatticeCouplings.Lib.Taut.Kazhdan
