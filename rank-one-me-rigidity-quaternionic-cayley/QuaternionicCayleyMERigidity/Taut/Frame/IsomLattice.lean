/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Couplings.Statement
public import QuaternionicCayleyMERigidity.Taut.Frame.Defs
public import QuaternionicCayleyMERigidity.Taut.Frame.IsomGroup
public import QuaternionicCayleyMERigidity.Taut.Lattice.Statement
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# A cocompact group of isometries is a lattice in the isometry group

Let `Γ` act on a proper metric space `X` by isometries, freely, properly discontinuously and
cocompactly. Then `Γ` is embedded in the isometry group of `X` as a lattice (`isLattice_range`), in
the sense of `Couplings.IsLattice`.

If a self-coupling of `Γ` is given by isometries `Θ ω` of `X`, then `ω ↦ (Θ ω)⁻¹` is an equivariant
measurable map to the isometry group (`exists_isTautening`). This connects the theorems on hyperbolic
space with those on all groups that are measure equivalent to a lattice.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.IsomGroup

section Hom

variable (Γ X : Type*) [Group Γ] [MetricSpace X] [MulAction Γ X] [IsIsometricSMul Γ X]

/-- A group that acts by isometries is mapped to the isometry group. -/
def isomHom : Γ →* (X ≃ᵢ X) where
  toFun γ := IsometryEquiv.constSMul γ
  map_one' := IsometryEquiv.ext fun x => one_smul Γ x
  map_mul' g h := IsometryEquiv.ext fun x => mul_smul g h x

variable {Γ X}

theorem isomHom_apply (γ : Γ) (x : X) : isomHom Γ X γ x = γ • x := rfl

theorem isomHom_injective [Nonempty X] (h : IsUniformAction Γ X) :
    Function.Injective (isomHom Γ X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine (injective_iff_map_eq_one _).2 fun γ hγ => h.free γ x₀ ?_
  have h1 : isomHom Γ X γ x₀ = (1 : X ≃ᵢ X) x₀ := by rw [hγ]
  exact h1

/-- A cocompact group of isometries is a lattice in the isometry group. -/
theorem isLattice_range [ProperSpace X] [Nonempty X] (h : IsUniformAction Γ X)
    (μ : Measure (X ≃ᵢ X)) [μ.IsHaarMeasure] : Couplings.IsLattice μ (isomHom Γ X).range := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  constructor
  · have hfin : {γ : Γ | ∃ y ∈ ({x₀} : Set X), γ • y ∈ closedBall x₀ 1}.Finite :=
      h.finite_inter _ _ isCompact_singleton (isCompact_closedBall x₀ 1)
    have h1 : {g : X ≃ᵢ X | dist (g x₀) x₀ ≤ 1} ∈ 𝓝 ((1 : (isomHom Γ X).range) : X ≃ᵢ X) :=
      setOf_dist_le_mem_nhds x₀
    rw [discreteTopology_iff_isOpen_singleton_one]
    refine isOpen_singleton_of_finite_mem_nhds (1 : (isomHom Γ X).range)
      (continuous_subtype_val.continuousAt.preimage_mem_nhds h1) ?_
    refine Set.Finite.of_finite_image ((hfin.image (isomHom Γ X)).subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨⟨_, γ, rfl⟩, hγ, rfl⟩
    exact ⟨γ, ⟨x₀, rfl, mem_closedBall.2 hγ⟩, rfl⟩
  · obtain ⟨C, hC, hcov⟩ := h.cocompact
    obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall x₀
    refine ⟨{g | dist (g x₀) x₀ ≤ R}, (isCompact_setOf_dist_le x₀ R).measurableSet,
      (isCompact_setOf_dist_le x₀ R).measure_lt_top.ne, fun g => ?_⟩
    obtain ⟨γ, hγ⟩ := hcov (g⁻¹ x₀)
    refine ⟨(isomHom Γ X γ)⁻¹, (isomHom Γ X).range.inv_mem ⟨γ, rfl⟩, ?_⟩
    have h1 : dist (isomHom Γ X γ (g⁻¹ x₀)) x₀ ≤ R := mem_closedBall.1 (hR hγ)
    have h2 : dist (g ((isomHom Γ X γ)⁻¹ x₀)) x₀ = dist (isomHom Γ X γ (g⁻¹ x₀)) x₀ := by
      calc dist (g ((isomHom Γ X γ)⁻¹ x₀)) x₀
          = dist (g ((isomHom Γ X γ)⁻¹ x₀)) (g (g⁻¹ x₀)) := by rw [IsometryEquiv.apply_inv_self]
        _ = dist ((isomHom Γ X γ)⁻¹ x₀) (g⁻¹ x₀) := g.dist_eq _ _
        _ = dist (isomHom Γ X γ ((isomHom Γ X γ)⁻¹ x₀)) (isomHom Γ X γ (g⁻¹ x₀)) :=
          ((isomHom Γ X γ).dist_eq _ _).symm
        _ = dist (isomHom Γ X γ (g⁻¹ x₀)) x₀ := by rw [IsometryEquiv.apply_inv_self, dist_comm]
    change dist (g ((isomHom Γ X γ)⁻¹ x₀)) x₀ ≤ R
    rw [h2]
    exact h1

end Hom

section Map

/-- A family of isometries is measurable if its values at each point are. -/
theorem measurable_of_forall_apply {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {Ω : Type*} [MeasurableSpace Ω] {Θ : Ω → X ≃ᵢ X}
    (h : ∀ x, Measurable fun ω => Θ ω x) : Measurable Θ := by
  refine (isClosedEmbedding_values (X := X)).measurableEmbedding.measurable_comp_iff.1 ?_
  exact measurable_pi_iff.2 fun k => h (denseSeq X k)

/-- If a self-coupling of `Γ` is given by isometries of `X`, then it has an equivariant map to the
isometry group of `X`. -/
theorem exists_isTautening {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [MulAction Γ X] [IsIsometricSMul Γ X] {Ω : Type*}
    [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω] {m : Measure Ω}
    (h : IsGivenByIsometries Γ Γ X m) :
    ∃ Φ : Ω → X ≃ᵢ X, Couplings.IsTautening (isomHom Γ X) m Φ := by
  obtain ⟨Θ, hΘ, he⟩ := h
  refine ⟨fun ω => (Θ ω)⁻¹, (measurable_of_forall_apply hΘ).inv, fun a b => ?_⟩
  filter_upwards [he a b] with ω hω
  have h1 : Θ ((a, b) • ω) * isomHom Γ X a = isomHom Γ X b * Θ ω :=
    IsometryEquiv.ext fun y => hω y
  have h2 : Θ ((a, b) • ω) = isomHom Γ X b * Θ ω * (isomHom Γ X a)⁻¹ :=
    eq_mul_inv_of_mul_eq h1
  change (Θ ((a, b) • ω))⁻¹ = isomHom Γ X a * (Θ ω)⁻¹ * (isomHom Γ X b)⁻¹
  rw [h2, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

end Map

end QuaternionicCayleyMERigidity.Lib.Taut.IsomGroup
