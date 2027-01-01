/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Minors.Statement
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

/-!
# A map with small minors: the statement

Let `Γ` be a discrete cocompact group of motions of a hyperbolic space `H` over the real numbers,
the complex numbers, the quaternions or the octonions. From a family of points `ζ γ` of `H`,
`γ ∈ Γ`, one gets a smooth map `S ζ : H → H` that depends equivariantly on the family and whose
minors of order at most `N` are bounded, for `y` in a smaller ball `‖y‖ ≤ r`, by a constant times 1
plus the sum of the distances of finitely many of the points (`CentreMap`). The constant and the
finite set depend on `r`.

`S ζ y` is a centre of mass of the points `ζ γ`: the point `x` where

  `∑ γ, φ (γ⁻¹ y) ^ p * (l ^ 2 + l)`,  `l = log cosh d(x, ζ γ)`,

is smallest. Here `φ` is a smooth function with compact support and `p` is larger than the order of
the minors. No triangulation of the quotient is used.

This is applied to a coupling `Ω` of `Γ` with itself. If `z : Ω → H` is equivariant for the second
factor and its displacement under the first factor is integrable, then `S ω y` for the family
`ζ γ = z (γ⁻¹ ω)` is a map with `S ((g, h) ω) (g y) = h (S ω y)` whose minors are integrable.

`H` is the unit ball of a real inner product space `V`. What is used of the scalars is a `Pairing`:
the function `|⟨x, z⟩|²` of two vectors, which is homogeneous of degree two in `x`. Over the
octonions no bilinear product is written down for it, and none is needed. `Motions` is what is used
of the group.
-/

@[expose] public section

open Metric Set
open scoped RealInnerProductSpace ContDiff

namespace QuaternionicCayleyMERigidity.Lib.Taut.Simplex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (V) in
/-- The square of the absolute value of the product of two vectors, for a hyperbolic space over the
real numbers, the complex numbers, the quaternions or the octonions. The lower bound holds because
the inner product of `V` is the real part of the product, the upper bound is the inequality of
Cauchy and Schwarz. -/
structure Pairing where
  /-- the function `|⟨x, z⟩|²` -/
  absSq : V → V → ℝ
  contDiff_absSq : ContDiff ℝ ∞ fun q : V × V => absSq q.1 q.2
  absSq_smul : ∀ (t : ℝ) (x z : V), absSq (t • x) z = t ^ 2 * absSq x z
  inner_sq_le : ∀ x z : V, ⟪x, z⟫ ^ 2 ≤ absSq x z
  absSq_le : ∀ x z : V, absSq x z ≤ ‖x‖ ^ 2 * ‖z‖ ^ 2

namespace Pairing

/-- `cosh² d(x, z) = |1 - ⟨x, z⟩|² / ((1 - |x|²) (1 - |z|²))`, where the numerator is
`1 - 2 ⟪x, z⟫ + |⟨x, z⟩|²`. -/
noncomputable def coshSq (P : Pairing V) (x z : V) : ℝ :=
  (1 - 2 * ⟪x, z⟫ + P.absSq x z) / ((1 - ‖x‖ ^ 2) * (1 - ‖z‖ ^ 2))

/-- `log cosh d(x, z)`. It differs from `d(x, z)` by at most `log 2`. -/
noncomputable def logCosh (P : Pairing V) (x z : V) : ℝ :=
  Real.log (P.coshSq x z) / 2

end Pairing

/-- A group `G` acting on the unit ball, transitively, by smooth maps that preserve the distance.
Outside of the ball nothing is said about `act`. -/
structure Motions (P : Pairing V) (G : Type*) [Group G] where
  /-- the action -/
  act : G → V → V
  mapsTo : ∀ g, MapsTo (act g) (ball 0 1) (ball 0 1)
  one_act : ∀ x ∈ ball (0 : V) 1, act 1 x = x
  mul_act : ∀ g h, ∀ x ∈ ball (0 : V) 1, act (g * h) x = act g (act h x)
  smooth : ∀ g, ContDiffOn ℝ ∞ (act g) (ball 0 1)
  coshSq_act : ∀ g, ∀ x ∈ ball (0 : V) 1, ∀ z ∈ ball (0 : V) 1,
    P.coshSq (act g x) (act g z) = P.coshSq x z
  transitive : ∀ x ∈ ball (0 : V) 1, ∃ g, act g x = 0

variable {P : Pairing V} {G Γ : Type*} [Group G] [Group Γ]

/-- `Γ` acts on the ball properly and with compact quotient. -/
structure IsCocompactLattice (A : Motions P G) (i : Γ →* G) : Prop where
  proper : ∀ r < 1, {γ : Γ | ∃ x : V, ‖x‖ ≤ r ∧ ‖A.act (i γ) x‖ ≤ r}.Finite
  cocompact : ∃ r < 1, ∀ x ∈ ball (0 : V) 1, ∃ γ : Γ, ‖A.act (i γ) x‖ ≤ r

/-- The derivative of `Q` at `y` in the frames given by the motions `g` and `k`, which move `y` and
`Q y` to the centre. -/
noncomputable def centredDeriv (A : Motions P G) (Q : V → V) (g k : G) : V →L[ℝ] V :=
  fderiv ℝ (A.act k ∘ Q ∘ A.act g⁻¹) 0

/-- The centre of mass of a family of points `ζ γ` of the ball with weights that depend on a point
`y` of the ball: what is proved about it, for minors of order at most `N`. -/
structure CentreMap (A : Motions P G) (i : Γ →* G) (N : ℕ) where
  /-- the centre of mass -/
  S : (Γ → V) → V → V
  mapsTo : ∀ ζ : Γ → V, (∀ γ, ζ γ ∈ ball (0 : V) 1) → MapsTo (S ζ) (ball 0 1) (ball 0 1)
  smooth : ∀ ζ : Γ → V, (∀ γ, ζ γ ∈ ball (0 : V) 1) → ContDiffOn ℝ ∞ (S ζ) (ball 0 1)
  continuous : ContinuousOn (fun q : (Γ → V) × V => S q.1 q.2)
    ({ζ | ∀ γ, ζ γ ∈ ball (0 : V) 1} ×ˢ ball 0 1)
  equivariant : ∀ ζ : Γ → V, (∀ γ, ζ γ ∈ ball (0 : V) 1) → ∀ (g : Γ) (h : G),
    ∀ y ∈ ball (0 : V) 1,
      S (fun γ => A.act h (ζ (g⁻¹ * γ))) (A.act (i g) y) = A.act h (S ζ y)
  minors : ∀ r < 1, ∃ (E : Finset Γ) (C : ℝ), 0 ≤ C ∧
    ∀ ζ : Γ → V, (∀ γ, ζ γ ∈ ball (0 : V) 1) → ∀ y : V, ‖y‖ ≤ r →
      ∀ g k : G, A.act g y = 0 → A.act k (S ζ y) = 0 → ∀ j, 1 ≤ j → j ≤ N →
        minorNorm j (centredDeriv A (S ζ) g k) ≤
          C * (1 + ∑ γ ∈ E, ∑ γ' ∈ E, P.logCosh (ζ γ) (ζ γ'))

end QuaternionicCayleyMERigidity.Lib.Taut.Simplex
