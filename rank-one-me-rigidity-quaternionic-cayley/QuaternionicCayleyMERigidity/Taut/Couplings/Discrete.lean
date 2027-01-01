/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Couplings.Statement
public import QuaternionicCayleyMERigidity.Taut.Couplings.Domain
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.DiscreteSubset

/-!
# Discrete subgroups and lattices: exact fundamental domains

A discrete subgroup `j K` of `G` has a Borel set `D` such that `g * (j k)⁻¹ ∈ D` for exactly one `k`,
for every `g` (`exists_domain_of_discrete`). For a lattice this set has finite measure
(`exists_domain_of_isLattice`). Only finitely many elements of a discrete subgroup lie in a compact
set (`finite_of_isCompact`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace QuaternionicCayleyMERigidity.Lib.Taut.Couplings

variable {K G : Type*} [Group K] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Some neighbourhood of `1` contains no other element of a discrete subgroup. -/
theorem exists_isolating {j : K →* G} (hj : Function.Injective j)
    (hd : DiscreteTopology j.range) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      ∀ (x y : G), x ∈ V → y ∈ V → ∀ k : K, x⁻¹ * y = j k → k = 1 := by
  obtain ⟨U, hU, hU1⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set j.range))
  have h1 : (1 : G) ∈ U := by
    have : (1 : j.range) ∈ ((↑) : j.range → G) ⁻¹' U := by
      rw [hU1]
      exact mem_singleton _
    exact this
  have hUk : ∀ k : K, j k ∈ U → k = 1 := by
    intro k hk
    have h2 : (⟨j k, k, rfl⟩ : j.range) ∈ ((↑) : j.range → G) ⁻¹' U := hk
    rw [hU1, mem_singleton_iff] at h2
    exact hj ((congrArg Subtype.val h2).trans (map_one j).symm)
  have hc : IsOpen {p : G × G | p.1⁻¹ * p.2 ∈ U} :=
    hU.preimage (continuous_fst.inv.mul continuous_snd)
  obtain ⟨V₁, V₂, hV₁, hV₂, h11, h12, hV⟩ := isOpen_prod_iff.1 hc 1 1 (by
    change (1 : G)⁻¹ * 1 ∈ U
    rwa [inv_one, one_mul])
  refine ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨h11, h12⟩, fun x y hx hy k hk => hUk k ?_⟩
  rw [← hk]
  exact hV (mk_mem_prod hx.1 hy.2)

variable [MeasurableSpace G] [BorelSpace G]

/-- A discrete subgroup has a Borel fundamental domain that meets every coset exactly once. -/
theorem exists_domain_of_discrete [SecondCountableTopology G] [Countable K] {j : K →* G}
    (hj : Function.Injective j) (hd : DiscreteTopology j.range) :
    ∃ D : Set G, MeasurableSet D ∧ ∀ g : G, ∃! k : K, g * (j k)⁻¹ ∈ D := by
  classical
  obtain ⟨V, hV, hV1, hVk⟩ := exists_isolating hj hd
  haveI : Nonempty G := ⟨1⟩
  let s : ℕ → G := TopologicalSpace.denseSeq G
  have hs : ∀ g : G, ∃ n, (s n)⁻¹ * g ∈ V := by
    intro g
    have h1 : IsOpen {x : G | x⁻¹ * g ∈ V} := hV.preimage (continuous_inv.mul continuous_const)
    have h2 : g ∈ {x : G | x⁻¹ * g ∈ V} := by
      rw [mem_setOf_eq, inv_mul_cancel]
      exact hV1
    exact (TopologicalSpace.denseRange_denseSeq G).exists_mem_open h1 ⟨g, h2⟩
  let D : Set G := ⋃ n : ℕ, {x | (s n)⁻¹ * x ∈ V} ∩
    ⋂ i : ℕ, ⋂ _ : i < n, ⋂ k : K, {x | (s i)⁻¹ * (x * j k) ∈ V}ᶜ
  have hD : ∀ x, x ∈ D ↔ ∃ n, (s n)⁻¹ * x ∈ V ∧ ∀ i < n, ∀ k : K, (s i)⁻¹ * (x * j k) ∉ V := by
    intro x
    simp only [D, mem_iUnion, mem_inter_iff, mem_iInter, mem_setOf_eq, mem_compl_iff]
  have hm1 : ∀ n, MeasurableSet {x : G | (s n)⁻¹ * x ∈ V} := fun n =>
    (hV.preimage (continuous_const.mul continuous_id)).measurableSet
  have hm2 : ∀ (n : ℕ) (k : K), MeasurableSet {x : G | (s n)⁻¹ * (x * j k) ∈ V} := fun n k =>
    (hV.preimage (continuous_const.mul (continuous_id.mul continuous_const))).measurableSet
  refine ⟨D, MeasurableSet.iUnion fun n => (hm1 n).inter (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun k => (hm2 i k).compl), fun g => ?_⟩
  have hex : ∃ n, ∃ k : K, (s n)⁻¹ * (g * (j k)⁻¹) ∈ V := by
    obtain ⟨n, hn⟩ := hs g
    exact ⟨n, 1, by rwa [map_one, inv_one, mul_one]⟩
  obtain ⟨k, hk⟩ := Nat.find_spec hex
  refine ⟨k, (hD _).2 ⟨Nat.find hex, hk, fun i hi k' h' => ?_⟩, fun k' h' => ?_⟩
  · refine Nat.find_min hex hi ⟨k'⁻¹ * k, ?_⟩
    rwa [map_mul, map_inv, mul_inv_rev, inv_inv, ← mul_assoc g]
  · obtain ⟨n, hn, hmin⟩ := (hD _).1 h'
    have h1 : Nat.find hex ≤ n := Nat.find_min' hex ⟨k', hn⟩
    have h2 : n ≤ Nat.find hex := by
      by_contra hlt
      refine hmin _ (not_le.1 hlt) (k' * k⁻¹) ?_
      rw [map_mul, map_inv, mul_assoc g, inv_mul_cancel_left]
      exact hk
    have h3 : n = Nat.find hex := le_antisymm h2 h1
    rw [h3] at hn
    have h4 := hVk _ _ hn hk (k' * k⁻¹) (by
      rw [map_mul, map_inv]
      group)
    exact mul_inv_eq_one.1 h4

/-- An exact fundamental domain is not larger than a set that meets every coset. -/
theorem measure_domain_le [Countable K] {j : K →* G} {μ : Measure G} [μ.IsMulRightInvariant]
    {D F : Set G} (hDm : MeasurableSet D) (hF : MeasurableSet F)
    (hD : ∀ g : G, ∃! k : K, g * (j k)⁻¹ ∈ D) (hFc : ∀ g : G, ∃ k : K, g * (j k)⁻¹ ∈ F) :
    μ D ≤ μ F := by
  letI : MulAction K G :=
    { smul := fun k g => g * (j k)⁻¹
      one_smul := fun g => by
        change g * (j 1)⁻¹ = g
        rw [map_one, inv_one, mul_one]
      mul_smul := fun k k' g => by
        change g * (j (k * k'))⁻¹ = g * (j k')⁻¹ * (j k)⁻¹
        rw [map_mul, mul_inv_rev, mul_assoc] }
  have h := measure_eq_tsum_domain (K := K) (M := μ)
    (fun k => measurePreserving_mul_right μ (j k)⁻¹) hF hDm (Filter.Eventually.of_forall hD)
  rw [h]
  refine le_trans (measure_mono fun g hg => ?_) (measure_iUnion_le _)
  obtain ⟨k, hk⟩ := hFc g
  exact mem_iUnion.2 ⟨k, hk, hg⟩

/-- A lattice has an exact fundamental domain of finite measure. -/
theorem exists_domain_of_isLattice [SecondCountableTopology G] [Countable K] {j : K →* G}
    (hj : Function.Injective j) {μ : Measure G} [μ.IsMulRightInvariant]
    (hL : IsLattice μ j.range) :
    ∃ D : Set G, MeasurableSet D ∧ μ D ≠ ∞ ∧ ∀ g : G, ∃! k : K, g * (j k)⁻¹ ∈ D := by
  obtain ⟨D, hDm, hD⟩ := exists_domain_of_discrete hj hL.discrete
  obtain ⟨F, hF, hFfin, hFc⟩ := hL.covolume
  refine ⟨D, hDm, ne_top_of_le_ne_top hFfin (measure_domain_le hDm hF hD fun g => ?_), hD⟩
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hFc g
  exact ⟨k⁻¹, by rwa [map_inv, inv_inv]⟩

omit [MeasurableSpace G] [BorelSpace G] in
/-- Only finitely many elements of a discrete subgroup lie in a compact set. -/
theorem finite_of_isCompact [T2Space G] {j : K →* G} (hj : Function.Injective j)
    (hd : DiscreteTopology j.range) {C : Set G} (hC : IsCompact C) : {k : K | j k ∈ C}.Finite := by
  have hcl : IsClosed (j.range : Set G) := Subgroup.isClosed_of_discrete
  have h1 : IsCompact ((j.range : Set G) ∩ C) := hC.inter_left hcl
  have h2 : IsDiscrete (j.range : Set G) := ⟨hd⟩
  have h3 : ((j.range : Set G) ∩ C).Finite := h1.finite (h2.mono inter_subset_left)
  refine (h3.preimage (f := j) hj.injOn).subset fun k hk => ?_
  exact ⟨⟨k, rfl⟩, hk⟩

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
/-- A discrete subgroup of a group with a countable base is countable. -/
theorem countable_of_discrete [SecondCountableTopology G] {H : Subgroup G}
    (hd : DiscreteTopology H) : Countable H :=
  countable_of_Lindelof_of_discrete

end QuaternionicCayleyMERigidity.Lib.Taut.Couplings
