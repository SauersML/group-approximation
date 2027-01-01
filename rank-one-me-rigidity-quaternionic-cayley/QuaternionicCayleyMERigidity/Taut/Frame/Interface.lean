/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Deform.Statement
public import QuaternionicCayleyMERigidity.Taut.Frame.Chart
public import QuaternionicCayleyMERigidity.Taut.Frame.Sides
public import QuaternionicCayleyMERigidity.Taut.Frame.Statement
public import QuaternionicCayleyMERigidity.Taut.Model.Visual

/-!
# The statements on hyperbolic space from which Theorem 1 is put together

ONE CHART for all calculus: `chart : V K n ≃ₜ Hyp K n`, `y ↦ y / √(1 + |y|²)`, defined on all of
`V K n`. So the area formula and Stokes' formula are used on a whole Euclidean space.

ONE FRAME: `frame y` is the derivative at `y` of `z ↦ (boost (chart y))⁻¹ • chart z`, read in the ball.

ONE ACTION: `Γ × Γ` acts on `Ω`. `side true` is the first factor, `side false` the second. `X i` is a
fundamental domain (`IsSideDomain`) for the kernel of `side i`.

Each statement is proved in the last file of its part:

* `HypSpaceExists`: Model/Hyp.lean, the space with its Busemann functions and visual measures;
* `HypBarycentreExists`: Bary/Hyp.lean, the barycentre;
* `HypActionStatement`: Lattice/Hyp.lean, the lattice acts by isometries, preserving the orientation;
* `BoundaryStatement`: Boundary/Hyp.lean, Lemma 1, the boundary maps;
* `DegreeStatement`: from Quotient/Hyp.lean, Lemma 4, the degree;
* `IntegrableStatement`: Simplex/Hyp.lean, Lemma 5, maps with integrable minors.

Frame/Assembly.lean puts them together.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut

open Deform

universe u v

variable (K : Type u) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  [MeasurableSpace K] [BorelSpace K] (n : ℕ)

variable {K n} in
/-- `𝓗` is the space `Hyp K n`, read in the chart. -/
structure IsHypSpace (𝓗 : Space (V K n) (Bdry K n)) : Prop where
  dist_eq : ∀ y z, 𝓗.dist y z = dist (chart y : Hyp K n) (chart z)
  frame_eq : ∀ y, (𝓗.L y : V K n →L[ℝ] V K n) = frame y
  β_eq : ∀ b y, 𝓗.β b y = buse b (chart y)
  ν_eq : ∀ y, 𝓗.ν y = visual (chart y)
  h_eq : 𝓗.h = entropy K n

/-- Hyperbolic space has all the properties listed in `Deform.Space`. -/
def HypSpaceExists : Prop :=
  2 ≤ n → ∃ 𝓗 : Space (V K n) (Bdry K n), IsHypSpace 𝓗

open scoped ChartAction in
variable {K n} in
/-- Barycentres are carried to barycentres. -/
def BarEquivariant {𝓗 : Space (V K n) (Bdry K n)} (𝓑 : Barycentre 𝓗) : Prop :=
  ∀ (g : hypGroup K n) (μ : Measure (Bdry K n)) [IsProbabilityMeasure μ] [NullSingletonClass μ],
    𝓑.bar (μ.map fun b => g • b) = g • 𝓑.bar μ

/-- There is a barycentre with the properties listed in `Deform.Barycentre`. -/
def HypBarycentreExists : Prop :=
  2 ≤ n → 4 ≤ n * Module.finrank ℝ K → ∀ 𝓗 : Space (V K n) (Bdry K n), IsHypSpace 𝓗 →
    ∃ 𝓑 : Barycentre 𝓗, BarEquivariant 𝓑

open scoped ChartAction in
/-- A lattice that preserves the orientation acts on the space and its boundary as needed. -/
def HypActionStatement : Prop :=
  ∀ (𝓗 : Space (V K n) (Bdry K n)) (𝓑 : Barycentre 𝓗), IsHypSpace 𝓗 → BarEquivariant 𝓑 →
    ∀ Γ : Subgroup (hypGroup K n), OrientedInChart Γ (Hyp.val : Hyp K n → V K n) →
      IsometricAction 𝓗 𝓑 Γ

section Coupling

variable {K n}

open scoped ChartAction in
/-- `D` is a fundamental domain for `Γ` in the chart, inside a compact set. -/
structure IsChartDomain (Γ : Subgroup (hypGroup K n)) (D : Set (V K n)) : Prop where
  measurableSet : MeasurableSet D
  isCompact_closure : IsCompact (closure D)
  existsUnique : ∀ y, ∃! g : Γ, g • y ∈ D

end Coupling

/-- Lemma 1: an ergodic coupling has an equivariant measurable family of boundary maps, without
atoms, in both directions. -/
def BoundaryStatement : Prop :=
  2 ≤ n → ∀ Γ : Subgroup (hypGroup K n), IsUniformLattice Γ →
  ∀ (Ω : Type v) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω),
    IsCoupling Γ Γ m → IsErgodic Γ Γ m → ∀ i : Bool,
    ∃ Φ : Ω × Bdry K n → Bdry K n, Measurable Φ ∧
      (∀ γ : Γ × Γ, ∀ᵐ ω ∂m, ∀ᵐ b ∂visual0 K n,
        Φ (γ • ω, side i γ • b) = side (!i) γ • Φ (ω, b)) ∧
      ∀ᵐ ω ∂m, ∀ c, visual0 K n {b | Φ (ω, b) = c} = 0

open scoped ChartAction in
/-- Lemma 4: an equivariant family of maps whose minors of order `N - 1` and `N` are integrable has
a degree. `N` is the real dimension. -/
def DegreeStatement : Prop :=
  2 ≤ n → ∀ 𝓗 : Space (V K n) (Bdry K n), IsHypSpace 𝓗 →
  ∀ Γ : Subgroup (hypGroup K n), IsUniformLattice Γ →
    OrientedInChart Γ (Hyp.val : Hyp K n → V K n) →
  ∀ (Ω : Type v) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω),
    IsCoupling Γ Γ m → IsErgodic Γ Γ m →
  ∀ (X : Bool → Set Ω) (D : Set (V K n)), (∀ i, IsSideDomain (Γ := Γ) m i (X i)) →
    IsChartDomain Γ D →
  ∀ (i j : Bool) (Q : Ω → V K n → V K n), (Measurable fun p : Ω × V K n => Q p.1 p.2) →
    (∀ᵐ ω ∂m, LocallyLipschitz (Q ω)) → Equivariant (Γ := Γ) m i j Q →
    (∀ k, k = Module.finrank ℝ (V K n) - 1 ∨ k = Module.finrank ℝ (V K n) →
      Integrable (fun p : Ω × V K n => minorNorm k (frameDeriv 𝓗.L (Q p.1) p.2))
        ((m.prod 𝓗.vol).restrict (X i ×ˢ D))) →
    ∃ d : ℤ, HasDegree ((m.prod 𝓗.vol).restrict (X i ×ˢ D)) ((m.prod 𝓗.vol).restrict (X j ×ˢ D))
      (Invariant (Γ := Γ) m j) (fun p => (frameDeriv 𝓗.L (Q p.1) p.2).det) Q d

open scoped ChartAction in
/-- Lemma 5: an integrable coupling has an equivariant family of smooth maps with integrable minors,
in both directions. The domain `X` is one for which the cocycle is integrable; the domains of the two
sides are chosen independently of each other. -/
def IntegrableStatement : Prop :=
  2 ≤ n → ∀ 𝓗 : Space (V K n) (Bdry K n), IsHypSpace 𝓗 →
  ∀ Γ : Subgroup (hypGroup K n), IsUniformLattice Γ →
  ∀ (Ω : Type v) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω),
    IsCoupling Γ Γ m → IsIntegrable Γ Γ m →
  ∀ (i : Bool) (D : Set (V K n)), IsChartDomain Γ D →
    ∃ X : Set Ω, IsSideDomain (Γ := Γ) m i X ∧ ∃ S : Ω → V K n → V K n,
      (Measurable fun p : Ω × V K n => S p.1 p.2) ∧
      (∀ ω, ContDiff ℝ 1 (S ω)) ∧ Equivariant (Γ := Γ) m i (!i) S ∧
      ∀ j ≤ Module.finrank ℝ (V K n),
        Integrable (fun p : Ω × V K n => minorNorm j (frameDeriv 𝓗.L (S p.1) p.2))
          ((m.prod 𝓗.vol).restrict (X ×ˢ D))

end QuaternionicCayleyMERigidity.Lib.Taut
