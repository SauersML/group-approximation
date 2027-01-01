/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Model.Space
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false

/-!
# Torsion-free cocompact lattices: the statements

This file only defines structures and propositions and proves none of them. Where a comment states a
fact, that fact is not proved in this file.

`IsUniformLattice Γ` says that `Γ` is a torsion-free cocompact lattice in the group of the
hyperbolic form over `K`.

First part. `IsUniformAction Γ H` lists what is used of such a lattice: it acts on `H` freely,
properly discontinuously and cocompactly. The consequences are a Borel fundamental domain with
compact closure, a smooth function with compact support whose translates sum to 1, and a finite set
of generators. Each is a proposition here, stated for any space `H`; smoothness is expressed in one
global chart, an open embedding `φ : H → E` in a finite-dimensional space. For `Hyp K n` this is
`Hyp.val`.

Second part. `ExistsUniformLattice K n` says that there is such a lattice. The example meant is
arithmetic: the group of the form `√2 |x₀|² - |x₁|² - ... - |x_n|²` over the integers of `ℚ(√2)`,
or over the complex numbers or quaternions with such coefficients, and in it the matrices congruent
to 1 modulo 3. That such groups are cocompact is due to A. Borel and Harish-Chandra, and to
G. D. Mostow and T. Tamagawa; that the congruence subgroup has no torsion goes back to
H. Minkowski. `Godement` is the compactness statement in the generality in which it is to be proved
for this example.
-/

@[expose] public section

open scoped Matrix ContDiff
open MeasureTheory Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut

section Action

variable (Γ H : Type*) [Group Γ] [TopologicalSpace H] [MulAction Γ H]

/-- What is used of a torsion-free cocompact lattice `Γ` acting on `H`. -/
structure IsUniformAction : Prop where
  continuous_smul : ∀ g : Γ, Continuous fun y : H => g • y
  free : ∀ (g : Γ) (y : H), g • y = y → g = 1
  finite_inter : ∀ K L : Set H, IsCompact K → IsCompact L → {g : Γ | ∃ y ∈ K, g • y ∈ L}.Finite
  cocompact : ∃ K : Set H, IsCompact K ∧ ∀ y : H, ∃ g : Γ, g • y ∈ K

/-- There is a Borel set with compact closure that meets every orbit exactly once. It is a
fundamental domain for every measure on `H`, by `MeasureTheory.IsFundamentalDomain.mk'`, and has
finite measure if the measure is finite on compact sets. -/
def HasCompactFundamentalDomain [MeasurableSpace H] : Prop :=
  ∃ F : Set H, MeasurableSet F ∧ IsCompact (closure F) ∧ ∀ y : H, ∃! g : Γ, g • y ∈ F

variable {H} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In the chart `φ` every element of `Γ` acts by a smooth map. -/
def SmoothInChart (φ : H → E) : Prop :=
  ∀ g : Γ, ∃ a : E → E, ContDiffOn ℝ ∞ a (Set.range φ) ∧ ∀ y, a (φ y) = φ (g • y)

/-- In the chart `φ` every element of `Γ` acts by a smooth map with positive Jacobian. -/
def OrientedInChart (φ : H → E) : Prop :=
  ∀ g : Γ, ∃ a : E → E, ContDiffOn ℝ ∞ a (Set.range φ) ∧ (∀ y, a (φ y) = φ (g • y)) ∧
    ∀ y, 0 < LinearMap.det (fderiv ℝ a (φ y) : E →ₗ[ℝ] E)

/-- There is a smooth function `χ ≥ 0` with compact support inside the chart and
`∑ g, χ (g y) = 1` for all `y`. -/
def HasSmoothCutoff (φ : H → E) : Prop :=
  ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Set.range φ ∧
    (∀ x, 0 ≤ χ x) ∧ (∀ y : H, {g : Γ | χ (φ (g • y)) ≠ 0}.Finite) ∧
    ∀ y : H, ∑ᶠ g : Γ, χ (φ (g • y)) = 1

end Action

section Consequences

variable (Γ H E : Type*) [Group Γ] [TopologicalSpace H] [T2Space H] [LocallyCompactSpace H]
  [MulAction Γ H] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A free, properly discontinuous and cocompact action has a Borel fundamental domain with compact
closure. -/
def FundamentalDomainOfUniform [MeasurableSpace H] [BorelSpace H] : Prop :=
  IsUniformAction Γ H → HasCompactFundamentalDomain Γ H

/-- If such an action is smooth in a chart, it has a smooth cut-off function. -/
def CutoffOfUniform [FiniteDimensional ℝ E] : Prop :=
  ∀ φ : H → E, IsUniformAction Γ H → IsOpenEmbedding φ → SmoothInChart Γ φ → HasSmoothCutoff Γ φ

/-- If the space is connected, the group is finitely generated. -/
def FinitelyGeneratedOfUniform [ConnectedSpace H] : Prop :=
  IsUniformAction Γ H → Group.FG Γ

/-- A real linear map that commutes with a complex structure `J` has determinant at least 0. The
derivative of a fractional map over the complex numbers commutes with one; over the quaternions it
is `v ↦ m v q`, a product of two maps each of which commutes with one. So all these maps preserve
the orientation. -/
def DetOfCommuteComplexStructure [FiniteDimensional ℝ E] : Prop :=
  ∀ J A : E →ₗ[ℝ] E, J ∘ₗ J = -LinearMap.id → A ∘ₗ J = J ∘ₗ A → 0 ≤ LinearMap.det A

end Consequences

section Lattice

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-- A torsion-free cocompact lattice in the group of the hyperbolic form. -/
structure IsUniformLattice (Γ : Subgroup (hypGroup K n)) : Prop where
  discrete : DiscreteTopology Γ
  torsionFree : ∀ g ∈ Γ, IsOfFinOrder g → g = 1
  cocompact : ∃ C : Set (Hyp K n), IsCompact C ∧ ∀ y, ∃ g ∈ Γ, g • y ∈ C

variable (K n)

/-- A torsion-free cocompact lattice acts on hyperbolic space freely, properly discontinuously and
cocompactly. -/
def UniformActionOfLattice : Prop :=
  ∀ Γ : Subgroup (hypGroup K n), IsUniformLattice Γ → IsUniformAction Γ (Hyp K n)

/-- The group of the hyperbolic form acts by smooth maps of the ball. -/
def SmoothAction : Prop := SmoothInChart (hypGroup K n) (Hyp.val : Hyp K n → V K n)

/-- The group of the hyperbolic form preserves the orientation. This is true over the complex
numbers and the quaternions, not over the real numbers. -/
def OrientedAction : Prop := OrientedInChart (hypGroup K n) (Hyp.val : Hyp K n → V K n)

/-- There is a torsion-free cocompact lattice. For the quaternions the group is `Sp(n,1)`. -/
def ExistsUniformLattice : Prop := ∃ Γ : Subgroup (hypGroup K n), IsUniformLattice Γ

end Lattice

/-- Compactness for the unitary group of an anisotropic form over an order. `R` is a
finite-dimensional real algebra with involution, `O` a discrete subring that spans `R` and is
preserved by the involution, `S` a matrix over `O` whose form `x* S x` has no zero on the vectors
over `O` except 0, and `τ` a linear functional for which the real bilinear form `τ (x* S y)` is
nondegenerate. Then every `g` with `g* S g = S` can be moved into a fixed bounded set by a matrix
over `O` with the same property that is congruent to `1` modulo a given number `N`. -/
def Godement (R ι : Type*) [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] [StarRing R]
    [ContinuousStar R] [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (O : Subring R) (S : Matrix ι ι R) (τ : R →ₗ[ℝ] ℝ) (N : ℕ), N ≠ 0 →
    DiscreteTopology O → Submodule.span ℝ (O : Set R) = ⊤ → (∀ a ∈ O, star a ∈ O) →
    (∀ i j, S i j ∈ O) →
    (∀ x : ι → R, (∀ i, x i ∈ O) → star x ⬝ᵥ S *ᵥ x = 0 → x = 0) →
    (∀ y : ι → R, (∀ x : ι → R, τ (star x ⬝ᵥ S *ᵥ y) = 0) → y = 0) →
    ∃ ρ : ℝ, ∀ g : Matrix ι ι R, gᴴ * S * g = S →
      ∃ γ γ' : Matrix ι ι R, (∀ i j, γ i j ∈ O) ∧ (∀ i j, γ' i j ∈ O) ∧ γ * γ' = 1 ∧ γ' * γ = 1 ∧
        γᴴ * S * γ = S ∧ (∀ i j, ∃ a ∈ O, γ i j = (1 : Matrix ι ι R) i j + N • a) ∧
        ∀ i j, ‖(g * γ) i j‖ ≤ ρ

end QuaternionicCayleyMERigidity.Lib.Taut
