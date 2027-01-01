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

set_option autoImplicit false

/-!
# The projections to the Cayley lines: definitions and statement

The octonions are pairs of quaternions with the product of J. Baez, *The octonions*, Bull. Amer.
Math. Soc. 39 (2002), 145-205, Section 2.2, formula (2). The tangent space of the Cayley hyperbolic
plane is `𝕆²`. For a family of unit vectors `w` and a probability measure let `H` be the average of
the orthogonal projections to the real lines `ℝ w`, and `Ĥ` the average of the orthogonal
projections to the Cayley lines of the `w`. The statement is `det H ≤ det ((Ĥ - H) / 7)`. It is
inequality (15) of Y. Ruan, *The Cayley hyperbolic space and volume entropy rigidity*,
arXiv:2203.14418, for the Cayley hyperbolic plane; for the complex and quaternionic hyperbolic
spaces the inequality is due to G. Besson, G. Courtois and S. Gallot.

The proof writes `(Ĥ - H) / 7` as the image of `H` under a positive linear map that preserves the
trace and the identity. Such a map does not lower the determinant, by a theorem of S. Nayak,
J. Funct. Anal. 274 (2018), 2978-3002, arXiv:1704.05421, Corollary 4.16.
-/

@[expose] public section

open MeasureTheory
open scoped Quaternion

namespace QuaternionicCayleyMERigidity.Lib.Taut.Cayley.Octo

/-- The octonions: pairs of quaternions, with the Euclidean norm of `ℝ⁸`. -/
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

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The average of the orthogonal projections to the real lines `ℝ w`. -/
noncomputable def lineAverage (μ : Measure Ω) (w : Ω → Tangent) : Tangent →L[ℝ] Tangent :=
  ∫ θ, (Submodule.span ℝ {w θ}).starProjection ∂μ

/-- The average of the orthogonal projections to the Cayley lines of the `w`. -/
noncomputable def cayleyAverage (μ : Measure Ω) (w : Ω → Tangent) : Tangent →L[ℝ] Tangent :=
  ∫ θ, (cayleyLine (w θ)).starProjection ∂μ

/-- `det H ≤ det ((Ĥ - H) / 7)` for every probability measure and every measurable family of unit
vectors. -/
def CayleyLines : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → Tangent),
    AEStronglyMeasurable w μ → (∀ᵐ θ ∂μ, ‖w θ‖ = 1) →
    (lineAverage μ w).det ≤ ((1 / 7 : ℝ) • (cayleyAverage μ w - lineAverage μ w)).det

end QuaternionicCayleyMERigidity.Lib.Taut.Cayley.Octo
