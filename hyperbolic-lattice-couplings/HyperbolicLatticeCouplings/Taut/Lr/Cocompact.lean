/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Kazhdan.Induce
public import HyperbolicLatticeCouplings.Taut.Lattice.Statement

/-!
# Discrete subgroups with compact quotient

A discrete subgroup `Γ` of a locally compact group `G` with compact quotient acts on `G` by
multiplication from the left. This action is free, properly discontinuous and cocompact
(`isUniformAction_of_cocompact`), and `Γ` is a lattice (`isLattice_of_cocompact`). It is not assumed
that `Γ` has no torsion. This is standard.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped Pointwise

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {Γ : Subgroup G}

theorem isUniformAction_of_cocompact (hd : DiscreteTopology Γ)
    (hc : ∃ K : Set G, IsCompact K ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ K) : IsUniformAction Γ G := by
  refine ⟨fun γ => ?_, fun γ g h => ?_,
    fun L L' hL hL' => Kazhdan.finite_translates hd hL hL', ?_⟩
  · change Continuous fun g : G => (γ : G) * g
    exact continuous_const.mul continuous_id
  · have h1 : (γ : G) * g = g := h
    exact Subtype.ext (mul_eq_right.1 h1)
  · obtain ⟨K, hK, hcov⟩ := hc
    refine ⟨K, hK, fun g => ?_⟩
    obtain ⟨γ, hγ, h⟩ := hcov g
    exact ⟨⟨γ, hγ⟩, h⟩

omit [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem isLattice_of_cocompact (μ : Measure G) [μ.IsHaarMeasure] (hd : DiscreteTopology Γ)
    (hc : ∃ K : Set G, IsCompact K ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ K) : Couplings.IsLattice μ Γ := by
  obtain ⟨K, hK, hcov⟩ := hc
  refine ⟨hd, K⁻¹, hK.inv.isClosed.measurableSet, hK.inv.measure_lt_top.ne, fun g => ?_⟩
  obtain ⟨γ, hγ, h⟩ := hcov g⁻¹
  refine ⟨γ⁻¹, Γ.inv_mem hγ, ?_⟩
  rwa [Set.mem_inv, mul_inv_rev, inv_inv]

end HyperbolicLatticeCouplings.Lib.Taut.Lr
