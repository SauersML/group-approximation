/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Stokes' formula for pullbacks under locally Lipschitz maps: definitions and statements

`E` is a real normed space of finite dimension `N` with a Haar measure `μ`. A form of degree `N - 1`
on `E` is written as a vector field: the field `ξ` stands for the form
`(v₂, ..., v_N) ↦ vol (ξ, v₂, ..., v_N)`. In this dictionary

* the exterior derivative of the form is `divergence ξ • vol`,
* the pullback under a map `Q` is the field `pull Q ξ x = adj (DQ x) (ξ (Q x))`, where `adj` is the
  adjugate (the transpose of the matrix of cofactors), because
  `vol (w, A v₂, ..., A v_N) = vol (adj A w, v₂, ..., v_N)`,
* the product of `dχ` with the form is `dχ (ξ) • vol`.

The three statements are proved in `QuaternionicCayleyMERigidity.Lib.Taut.Stokes.Jacobian`,
`QuaternionicCayleyMERigidity.Lib.Taut.Stokes.Weak` and `QuaternionicCayleyMERigidity.Lib.Taut.Stokes.Constancy`.
The statements are written for the proof that the degree of a measurable family of locally Lipschitz
maps is one integer. All of this is classical. That the integral of a Jacobian determinant depends
only on the boundary values is in C. B. Morrey, *Multiple integrals in the calculus of variations*,
Springer, 1966. That a function with weak derivative zero on a connected open set is constant is in
L. Schwartz, *Théorie des distributions*, Hermann, 1950.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Stokes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The adjugate of a linear map, taken from the matrix in a fixed basis. It does not depend on the
basis: `comp_adj` and `det_add_smulRight` in `QuaternionicCayleyMERigidity.Lib.Taut.Stokes.Algebra` say
`A ∘ adj A = det A • id` and `det (A + φ ⊗ w) = det A + φ (adj A w)`; the second one determines
`adj A`. -/
def adj (A : E →L[ℝ] E) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (Module.finBasis ℝ E) (Module.finBasis ℝ E)
      (LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E) (A : E →ₗ[ℝ] E)).adjugate)

/-- The divergence of a vector field: the trace of its derivative. -/
def divergence (ξ : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ ξ x : E →ₗ[ℝ] E)

/-- The pullback under `Q` of the form of degree `N - 1` that belongs to the vector field `ξ`. -/
def pull (Q ξ : E → E) (x : E) : E :=
  adj (fderiv ℝ Q x) (ξ (Q x))

variable [MeasurableSpace E]

/-- **The integral of the Jacobian determinant does not see changes inside.** Two Lipschitz maps
that are equal outside a compact set `K` have the same integral of the determinant over `K`. -/
def JacobianIntegralEq (μ : Measure E) : Prop :=
  ∀ (Q Q' : E → E) (K : Set E), (∃ C, LipschitzWith C Q) → (∃ C, LipschitzWith C Q') →
    IsCompact K → EqOn Q Q' Kᶜ →
      ∫ x in K, (fderiv ℝ Q x).det ∂μ = ∫ x in K, (fderiv ℝ Q' x).det ∂μ

/-- **Stokes' formula with a cut-off function**, that is, `d (Q^* ξ) = Q^* (dξ)` in the weak sense:
`∫ χ Q^* (dξ) = - ∫ dχ ∧ Q^* ξ`. Here `Q` is locally Lipschitz on the open set `U` with values in
the open set `V`, `ξ` is continuously differentiable on `V`, and `χ` has compact support in `U`.
Both integrals converge absolutely. No bound for `ξ` or its derivative is needed. -/
def WeakStokes (μ : Measure E) : Prop :=
  ∀ (U V : Set E) (Q ξ : E → E) (χ : E → ℝ), IsOpen U → IsOpen V → LocallyLipschitzOn U Q →
    MapsTo Q U V → ContDiffOn ℝ 1 ξ V → ContDiff ℝ 1 χ → HasCompactSupport χ → tsupport χ ⊆ U →
      Integrable (fun x ↦ χ x * ((fderiv ℝ Q x).det * divergence ξ (Q x))) μ ∧
      Integrable (fun x ↦ fderiv ℝ χ x (pull Q ξ x)) μ ∧
      ∫ x, χ x * ((fderiv ℝ Q x).det * divergence ξ (Q x)) ∂μ =
        -∫ x, fderiv ℝ χ x (pull Q ξ x) ∂μ

/-- **A function whose integral against every divergence is `0` is constant**, and countably many
smooth fields with compact support in the connected open set `U`, chosen once for all functions `D`,
are enough to test this. -/
def ConstancyTest (μ : Measure E) : Prop :=
  ∀ U : Set E, IsOpen U → IsPreconnected U →
    ∃ S : Set (E → E), S.Countable ∧
      (∀ ξ ∈ S, ContDiff ℝ ∞ ξ ∧ HasCompactSupport ξ ∧ tsupport ξ ⊆ U) ∧
      ∀ D : E → ℝ, LocallyIntegrableOn D U μ → (∀ ξ ∈ S, ∫ x, D x * divergence ξ x ∂μ = 0) →
        ∃ c, ∀ᵐ x ∂μ.restrict U, D x = c

end QuaternionicCayleyMERigidity.Lib.Taut.Stokes
