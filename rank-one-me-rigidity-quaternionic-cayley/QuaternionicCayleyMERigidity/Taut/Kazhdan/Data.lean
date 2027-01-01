/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Couplings.Statement
public import QuaternionicCayleyMERigidity.Taut.Ergodic.Translate
public import QuaternionicCayleyMERigidity.Taut.Lattice.Action
public import QuaternionicCayleyMERigidity.Taut.Lattice.Orientation
public import QuaternionicCayleyMERigidity.Taut.Lattice.Proper
public import QuaternionicCayleyMERigidity.Taut.Lattice.Cutoff

set_option autoImplicit false

/-!
# A cocompact lattice acting on its group

Let `Γ` be a torsion-free cocompact lattice in the group `G` of the hyperbolic form over `K`,
the real numbers, the complex numbers or the quaternions. `Γ` acts on `G` by multiplication from
the left. This action is free, properly discontinuous and cocompact, because the action of `G` on
hyperbolic space is proper and `Γ` acts on that space in this way (`isUniformAction_group`).

So Haar measure on `G` is invariant from the right (`isMulRightInvariant_of_isUniformLattice`).
Torsion-free cocompact lattices are lattices in the sense of `Couplings.IsLattice`: they are
discrete, and a set of finite measure meets every coset (`isLattice_of_isUniformLattice`). All of
this is standard.
-/

@[expose] public section

open MeasureTheory Topology Pointwise

namespace QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan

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

variable [MeasurableSpace (hypGroup K n)] [BorelSpace (hypGroup K n)] (μ : Measure (hypGroup K n))
  [μ.IsHaarMeasure]

/-- A group with a torsion-free cocompact lattice is unimodular. -/
theorem isMulRightInvariant_of_isUniformLattice (hΓ : IsUniformLattice Γ) :
    μ.IsMulRightInvariant := by
  haveI := hΓ.discrete
  haveI : Countable Γ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  haveI : IsScalarTower Γ (hypGroup K n) (hypGroup K n) :=
    ⟨fun γ g h => mul_assoc (γ : hypGroup K n) g h⟩
  obtain ⟨D, hD, hDc, hDu⟩ :=
    fundamentalDomainOfUniform Γ (hypGroup K n) (isUniformAction_group hΓ)
  have hF : IsFundamentalDomain Γ D μ := IsFundamentalDomain.mk' hD.nullMeasurableSet hDu
  exact Ergodic.isMulRightInvariant_of_fundamentalDomain hF
    ((measure_mono subset_closure).trans_lt hDc.measure_lt_top).ne

/-- A torsion-free cocompact lattice is a lattice: it is discrete and has finite covolume. -/
theorem isLattice_of_isUniformLattice (hΓ : IsUniformLattice Γ) : Couplings.IsLattice μ Γ := by
  refine ⟨hΓ.discrete, ?_⟩
  obtain ⟨L, hL, hcov⟩ := (isUniformAction_group hΓ).cocompact
  refine ⟨L⁻¹, hL.inv.isClosed.measurableSet, hL.inv.measure_lt_top.ne, fun g => ?_⟩
  obtain ⟨γ, hγ⟩ := hcov g⁻¹
  refine ⟨(γ : hypGroup K n)⁻¹, Γ.inv_mem γ.2, ?_⟩
  have h : (γ : hypGroup K n) * g⁻¹ ∈ L := hγ
  rwa [Set.mem_inv, mul_inv_rev, inv_inv]

end QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan
