/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sign.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Basic.Sign.Basic

set_option autoImplicit false

/-!
# The area formula with multiplicity and with signs: definitions and statements

Let `Q` be a locally Lipschitz map from an open set `U` of `ℝ^N` to `ℝ^N`. This file defines the
number of solutions `y ∈ U` of `Q y = z`, without and with the sign of the Jacobian, and states:

* `CriticalValuesNull`: for almost every `z`, the map is differentiable with an invertible
  derivative at every solution of `Q y = z`;
* `AreaFormula`: `∫_U |Jac Q| f(Q) = ∫ count f` for every `f ≥ 0`;
* `SignedAreaFormula`: `∫_U Jac Q f(Q) = ∫ signedCount f`, if the left side converges absolutely;
* the same for a family of maps `Q ω`: `CountMeasurable`, `SignedCountMeasurable`,
  `FamilyAEMeasurable`, `FamilyAreaFormula`, `FamilySignedAreaFormula`. The first one asks that
  `Q ω y` is measurable in `ω` for every `y ∈ U`. The other four ask that it is measurable in the
  pair `(ω, y)`, on all of `Ω × E`.

The space is any finite-dimensional real normed space `E` with a Haar measure `μ`. No dimension is
excluded. The area formula for one map, without signs, is due to H. Federer (*Geometric measure
theory*, 3.2.3). The theorem of Rademacher and the formula for injective maps are in Mathlib.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Area

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The number of the solutions `y ∈ U` of `Q y = z`; it may be `∞`. -/
noncomputable def count (Q : E → E) (U : Set E) (z : E) : ℕ∞ :=
  (U ∩ Q ⁻¹' {z}).encard

/-- The number of the solutions `y ∈ U` of `Q y = z`, each counted with the sign of the Jacobian of
`Q` at `y`. Solutions with Jacobian `0` do not count. It is set to `0` if infinitely many solutions
have a Jacobian that is not `0`. -/
noncomputable def signedCount (Q : E → E) (U : Set E) (z : E) : ℤ :=
  ∑ᶠ y ∈ U ∩ Q ⁻¹' {z}, (SignType.sign (fderiv ℝ Q y).det : ℤ)

end Definitions

section OneMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] (μ : Measure E)

/-- Almost no `z` is the image of a point at which `Q` is not differentiable or has Jacobian
`0`. -/
def CriticalValuesNull : Prop :=
  ∀ ⦃U : Set E⦄ ⦃Q : E → E⦄, IsOpen U → LocallyLipschitzOn U Q →
    ∀ᵐ z ∂μ, ∀ y ∈ U, Q y = z → DifferentiableAt ℝ Q y ∧ (fderiv ℝ Q y).det ≠ 0

/-- The area formula. Both sides may be infinite. With `f = 1` it says that the number of solutions
has the integral `∫_U |Jac Q|`; if this is finite, almost every `z` has finitely many solutions. -/
def AreaFormula : Prop :=
  ∀ ⦃U : Set E⦄ ⦃Q : E → E⦄, IsOpen U → LocallyLipschitzOn U Q →
    ∀ ⦃f : E → ℝ≥0∞⦄, AEMeasurable f μ →
      ∫⁻ y in U, ENNReal.ofReal |(fderiv ℝ Q y).det| * f (Q y) ∂μ = ∫⁻ z, count Q U z * f z ∂μ

/-- The area formula with signs, for functions with values in a real normed space. -/
def SignedAreaFormula (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : Prop :=
  ∀ ⦃U : Set E⦄ ⦃Q : E → E⦄, IsOpen U → LocallyLipschitzOn U Q →
    ∀ ⦃f : E → F⦄, AEStronglyMeasurable f μ →
      IntegrableOn (fun y => (fderiv ℝ Q y).det • f (Q y)) U μ →
        Integrable (fun z => (signedCount Q U z : ℝ) • f z) μ ∧
        ∫ y in U, (fderiv ℝ Q y).det • f (Q y) ∂μ = ∫ z, (signedCount Q U z : ℝ) • f z ∂μ

end OneMap

section Family

/-- The number of solutions is a measurable function of the parameter and the value. Continuity is
enough, and the parameter space is any measurable space. -/
def CountMeasurable (Ω E : Type*) [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] : Prop :=
  ∀ ⦃U : Set E⦄ ⦃Q : Ω → E → E⦄, IsOpen U → (∀ y ∈ U, Measurable fun ω => Q ω y) →
    (∀ ω, ContinuousOn (Q ω) U) → Measurable fun p : Ω × E => count (Q p.1) U p.2

/-- The number with signs is a measurable function of the parameter and the value. Again continuity
is enough. The parameter space is a standard Borel space. -/
def SignedCountMeasurable (Ω E : Type*) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] : Prop :=
  ∀ ⦃U : Set E⦄ ⦃Q : Ω → E → E⦄, IsOpen U → Measurable (fun p : Ω × E => Q p.1 p.2) →
    (∀ ω, ContinuousOn (Q ω) U) → Measurable fun p : Ω × E => signedCount (Q p.1) U p.2

variable {Ω E : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] (μ : Measure E)

/-- If `Q ω` is locally Lipschitz only for almost every `ω`, then the numbers of solutions and the
Jacobian are measurable almost everywhere. -/
def FamilyAEMeasurable : Prop :=
  ∀ ⦃U : Set E⦄ ⦃Q : Ω → E → E⦄, IsOpen U → Measurable (fun p : Ω × E => Q p.1 p.2) →
    (∀ᵐ ω ∂P, LocallyLipschitzOn U (Q ω)) →
      AEMeasurable (fun p : Ω × E => count (Q p.1) U p.2) (P.prod μ) ∧
      AEMeasurable (fun p : Ω × E => signedCount (Q p.1) U p.2) (P.prod μ) ∧
      AEMeasurable (fun p : Ω × E => (fderiv ℝ (Q p.1) p.2).det) (P.prod (μ.restrict U))

/-- The area formula for a family of maps; `f` may depend on the parameter. -/
def FamilyAreaFormula : Prop :=
  ∀ ⦃U : Set E⦄ ⦃Q : Ω → E → E⦄, IsOpen U → Measurable (fun p : Ω × E => Q p.1 p.2) →
    (∀ᵐ ω ∂P, LocallyLipschitzOn U (Q ω)) →
      ∀ ⦃f : Ω × E → ℝ≥0∞⦄, AEMeasurable f (P.prod μ) →
        ∫⁻ p, ENNReal.ofReal |(fderiv ℝ (Q p.1) p.2).det| * f (p.1, Q p.1 p.2)
            ∂P.prod (μ.restrict U) =
          ∫⁻ p, count (Q p.1) U p.2 * f p ∂P.prod μ

/-- The area formula with signs for a family of maps; `f` may depend on the parameter. -/
def FamilySignedAreaFormula (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : Prop :=
  ∀ ⦃U : Set E⦄ ⦃Q : Ω → E → E⦄, IsOpen U → Measurable (fun p : Ω × E => Q p.1 p.2) →
    (∀ᵐ ω ∂P, LocallyLipschitzOn U (Q ω)) →
      ∀ ⦃f : Ω × E → F⦄, AEStronglyMeasurable f (P.prod μ) →
        Integrable (fun p : Ω × E => (fderiv ℝ (Q p.1) p.2).det • f (p.1, Q p.1 p.2))
          (P.prod (μ.restrict U)) →
        Integrable (fun p : Ω × E => (signedCount (Q p.1) U p.2 : ℝ) • f p) (P.prod μ) ∧
        ∫ p, (fderiv ℝ (Q p.1) p.2).det • f (p.1, Q p.1 p.2) ∂P.prod (μ.restrict U) =
          ∫ p, (signedCount (Q p.1) U p.2 : ℝ) • f p ∂P.prod μ

end Family

end QuaternionicCayleyMERigidity.Lib.Taut.Area
