/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Couplings.Split
public import QuaternionicCayleyMERigidity.Taut.Couplings.Image
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Groups that are measure equivalent to a lattice

Two lattices in a unimodular group `G` are measure equivalent: the coupling is `G` itself, where one
acts from the left and the other from the right (`exists_strictCoupling_of_lattices`). So a group
that is measure equivalent to one lattice is measure equivalent to every other, and in particular to
a lattice `Γ` all of whose self-couplings have equivariant maps to `G`. By the files `Split` and
`Image` it is a lattice in `G` up to a finite normal subgroup (`rigidity_of_couplingsTaut`). This is
Theorem 2.1 of U. Bader, A. Furman and R. Sauer, arXiv:1006.5193, for countable groups.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace QuaternionicCayleyMERigidity.Lib.Taut.Couplings

universe u

/-- In a unimodular group the inverse of a set of finite measure has finite measure. -/
theorem measure_inv_ne_top {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set G} (hD : μ D ≠ ∞) :
    μ D⁻¹ ≠ ∞ := by
  haveI : IsFiniteMeasureOnCompacts μ.inv := ⟨fun C hC => by
    rw [Measure.inv_apply]
    exact hC.inv.measure_lt_top⟩
  have h1 := Measure.isMulLeftInvariant_eq_smul μ.inv μ
  rw [← Measure.inv_apply, h1, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top hD

/-- Two lattices `A` and `B` in `G` have the coupling `G`, where `(a, b)` acts by
`g ↦ a * g * b⁻¹`. -/
theorem exists_strictCoupling_of_lattices {A B G : Type*} [Group A] [Countable A] [Group B]
    [Countable B] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {ι : A →* G} {j : B →* G}
    (hι : Function.Injective ι) (hj : Function.Injective j) (hA : IsLattice μ ι.range)
    (hB : IsLattice μ j.range) :
    ∃ (_ : MulAction (A × B) G) (Y X : Set G), StrictCoupling A B μ Y X := by
  obtain ⟨D, hDm, hDfin, hD⟩ := exists_domain_of_isLattice hι hA
  obtain ⟨X, hXm, hXfin, hX⟩ := exists_domain_of_isLattice hj hB
  letI act : MulAction (A × B) G :=
    { smul := fun k g => ι k.1 * g * (j k.2)⁻¹
      one_smul := fun g => by
        change ι 1 * g * (j 1)⁻¹ = g
        rw [map_one, map_one, inv_one, mul_one, one_mul]
      mul_smul := fun k k' g => by
        change ι (k.1 * k'.1) * g * (j (k.2 * k'.2))⁻¹ =
          ι k.1 * (ι k'.1 * g * (j k'.2)⁻¹) * (j k.2)⁻¹
        rw [map_mul, map_mul]
        group }
  have hmp : ∀ k : A × B, MeasurePreserving (fun g : G => k • g) μ μ := fun k =>
    (measurePreserving_mul_right μ (j k.2)⁻¹).comp (measurePreserving_mul_left μ (ι k.1))
  refine ⟨act, D⁻¹, X, fun k => (hmp k).measurable, fun k => (hmp k).map_eq, fun h0 => ?_,
    hDm.inv, measure_inv_ne_top hDfin, fun g => ?_, hXm, hXfin, fun g => ?_⟩
  · have h1 : μ univ ≠ 0 := (isOpen_univ.measure_pos μ univ_nonempty).ne'
    exact h1 (Measure.measure_univ_eq_zero.2 h0)
  · have e : ∀ a : A, (ι a * g * (j 1)⁻¹)⁻¹ = g⁻¹ * (ι a)⁻¹ := fun a => by
      rw [map_one, inv_one, mul_one, mul_inv_rev]
    obtain ⟨a, ha, hu⟩ := hD g⁻¹
    refine ⟨a, ?_, fun a' ha' => hu a' ?_⟩
    · change (ι a * g * (j 1)⁻¹)⁻¹ ∈ D
      rw [e]
      exact ha
    · have h1 : (ι a' * g * (j 1)⁻¹)⁻¹ ∈ D := ha'
      rwa [e] at h1
  · have e : ∀ b : B, ι 1 * g * (j b)⁻¹ = g * (j b)⁻¹ := fun b => by rw [map_one, one_mul]
    obtain ⟨b, hb, hu⟩ := hX g
    refine ⟨b, ?_, fun b' hb' => hu b' ?_⟩
    · change ι 1 * g * (j b)⁻¹ ∈ X
      rw [e]
      exact hb
    · have h1 : ι 1 * g * (j b')⁻¹ ∈ X := hb'
      rwa [e] at h1

/-- **Rigidity**, if all self-couplings of `Γ` have equivariant maps to `G`. -/
theorem rigidity_of_couplingsTaut {Γ G Λ : Type u} [Group Γ] [Countable Γ] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {ι : Γ →* G} (hι : Function.Injective ι) (hΓ : IsLattice μ ι.range) (hICC : StronglyICC ι)
    (hT : CouplingsTaut ι) [Group Λ] [Countable Λ] {Γ' : Subgroup G} (hΓ' : IsLattice μ Γ')
    (hME : MeasureEquivalent Λ Γ') : ∃ ρ : Λ →* G, Finite ρ.ker ∧ IsLattice μ ρ.range := by
  haveI : Countable Γ' := countable_of_discrete hΓ'.discrete
  obtain ⟨_, Y₁, X₁, h₁⟩ := exists_strictCoupling_of_lattices hι Γ'.subtype_injective hΓ
    (by rwa [Subgroup.range_subtype])
  obtain ⟨Ω₂, _, _, _, m₂, hm₂⟩ := hME
  obtain ⟨S₂, hS₂, -, Y₂, X₂, h₂⟩ := exists_strict hm₂
  haveI : StandardBorelSpace S₂ := MeasurableSet.standardBorel hS₂
  obtain ⟨Ω₃, _, _, _, m₃, _, hm₃, -, -, -⟩ := h₁.comp h₂
  obtain ⟨S₃, hS₃, -, Y₃, X₃, h₃⟩ := exists_strict hm₃
  haveI : StandardBorelSpace S₃ := MeasurableSet.standardBorel hS₃
  obtain ⟨ρ, Ψ, hΨ, he⟩ := exists_hom hICC hT h₃
  exact ⟨ρ, isLattice_range hι hΓ h₃ hΨ he⟩

end QuaternionicCayleyMERigidity.Lib.Taut.Couplings
