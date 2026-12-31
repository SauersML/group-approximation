/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Quaternion
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Module.Determinant

/-!
# The definitions of `Challenge.lean`

The block between the two markers is the same as in `Challenge.lean`.
-/

@[expose] public section

-- BEGIN SHARED BLOCK

set_option autoImplicit false

open MeasureTheory
open scoped Quaternion

namespace CayleyPlaneDeterminant

/-- The octonions `𝕆`: pairs of quaternions, with the Euclidean norm of `ℝ⁸`. -/
abbrev Octonion : Type := WithLp 2 (ℍ[ℝ] × ℍ[ℝ])

/-- The conjugate `(a, b)* = (a*, -b)`. -/
noncomputable def conj (x : Octonion) : Octonion := WithLp.toLp 2 (star x.fst, -x.snd)

/-- The product `(a, b)(c, d) = (a c - d b*, a* d + c b)`. -/
noncomputable def mul (x y : Octonion) : Octonion :=
  WithLp.toLp 2 (x.fst * y.fst - y.snd * star x.snd, star x.fst * y.snd + y.fst * x.snd)

/-- The inverse `x* / |x|²`. -/
noncomputable def inv (x : Octonion) : Octonion := (‖x‖ ^ 2)⁻¹ • conj x

/-- The tangent space `𝕆²` of the Cayley hyperbolic plane, with the Euclidean norm of `ℝ¹⁶`. -/
abbrev Tangent : Type := WithLp 2 (Octonion × Octonion)

open Classical in
/-- The Cayley line of `v = (a, b)`: the multiples `𝕆 · (1, a⁻¹ b)` if `a ≠ 0`, and `𝕆 · (0, 1)` if
`a = 0`. -/
noncomputable def cayleyLine (v : Tangent) : Submodule ℝ Tangent :=
  Submodule.span ℝ
    (if v.fst = 0 then {x | ∃ c : Octonion, x = WithLp.toLp 2 (0, c)}
      else {x | ∃ c : Octonion, x = WithLp.toLp 2 (c, mul c (mul (inv v.fst) v.snd))})

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `H`: the average of the orthogonal projections to the real lines `ℝ w`. -/
noncomputable def lineAverage (μ : Measure Ω) (w : Ω → Tangent) : Tangent →L[ℝ] Tangent :=
  ∫ θ, (Submodule.span ℝ {w θ}).starProjection ∂μ

/-- `Ĥ`: the average of the orthogonal projections to the Cayley lines of the `w`. -/
noncomputable def cayleyAverage (μ : Measure Ω) (w : Ω → Tangent) : Tangent →L[ℝ] Tangent :=
  ∫ θ, (cayleyLine (w θ)).starProjection ∂μ

-- END SHARED BLOCK

end CayleyPlaneDeterminant
