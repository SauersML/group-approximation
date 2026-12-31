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
# The determinant inequality (15) for the Cayley hyperbolic plane

Yuping Ruan, *The Cayley hyperbolic space and volume entropy rigidity*, arXiv:2203.14418v1
(28 March 2022), Section 4.2. For a probability measure `μ` let `H` be the average of the orthogonal
projections to the real lines through unit tangent vectors `w`, and `Ĥ` the average of the
orthogonal projections to their Cayley lines (page 10). Inequality (15) on page 12 is

> det((Ĥ − H)/(d − 1)) ≥ det(H).

For the complex and quaternionic hyperbolic spaces, `d = 2, 4`, this is due to G. Besson,
G. Courtois and S. Gallot, as the paper explains there. For the Cayley hyperbolic space, `d = 8`, it
says (pages 12 and 13):

> Namely, it is not obvious that det((Ĥ − H)/(d − 1)) = det((Ĥ − H)/7) ≥ det H (d = dim_R O = 8)
> because we cannot write Ĥ − H as the sum of 7 conjugates of H.

> Recall that it is not clear whether (15) holds in the Cayley hyperbolic setting.

The theorem below says that (15) holds there.

## Vocabulary

Mathlib has the quaternions, orthogonal projections, Bochner integrals and determinants. The
octonions are pairs of quaternions with the product of J. Baez, *The octonions*, Bull. Amer. Math.
Soc. 39 (2002), 145-205, Section 2.2, formula (2). The tangent space is `𝕆²` with its Euclidean norm,
and the Cayley line of a vector is the one of the paper, Section 2.

## Scope, mismatches and limitations

* The tangent spaces of the Cayley hyperbolic plane are identified with `𝕆²` as in the paper; the
  plane itself, its metric and its Busemann functions are not formalized. In the paper `w` is the
  gradient of a Busemann function at a fixed point, a function on the boundary, and `μ` lies in the
  Lebesgue class. Here `μ` is any probability measure and `w` any measurable family of unit vectors.
* The paper proves the full inequality (11), for which (15) would have been one step, in another
  way. Only (15) is the subject here.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and `formalization.yaml` for how it was
  made.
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

/-- **Inequality (15) for the Cayley hyperbolic plane**: `det((Ĥ - H)/(d - 1)) ≥ det(H)` with
`d = 8`, for every probability measure and every measurable family `w` of unit vectors. -/
theorem det_lineAverage_le (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → Tangent)
    (hw : AEStronglyMeasurable w μ) (hunit : ∀ᵐ θ ∂μ, ‖w θ‖ = 1) :
    (lineAverage μ w).det ≤
      ((1 / (8 - 1) : ℝ) • (cayleyAverage μ w - lineAverage μ w)).det := by
  sorry

end CayleyPlaneDeterminant
