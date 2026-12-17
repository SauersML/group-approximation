import GroupApproximation.Taut.Minors.Statement
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

set_option autoImplicit false

/-!
# A map with integrable minors: the statements

Let `Γ` be a discrete cocompact group of motions of a hyperbolic space `H` over the real numbers,
the complex numbers or the quaternions, and let `Γ × Γ` act on a measure space `Ω`. From a
measurable map `z : Ω → H`, equivariant for the second factor, whose displacement under the first
factor is integrable, one gets a map `S : Ω × H → H` with `S ((g, h) ω) (g y) = h (S ω y)` that is
smooth in `y` and whose minors of all orders are bounded by an integrable function of `ω`.

`S ω y` is a centre of mass of the points `z (γ⁻¹ ω)`, `γ ∈ Γ`: the point `x` where

  `∑ γ, φ (γ⁻¹ y) ^ p * (l ^ 2 + l)`,  `l = log cosh d(x, z (γ⁻¹ ω))`,

is smallest. Here `φ` is a smooth function with compact support and `p` is at least the largest
order of the minors. No triangulation of the quotient is used.

`H` is the unit ball of a real inner product space `V`. What is used of the scalars is a `Pairing`:
the product of two vectors with values in the scalars `W`. `Motions` is what is used of the group.
-/

open Metric Set MeasureTheory
open Taut (minorNorm)
open scoped RealInnerProductSpace ContDiff

namespace GroupApproximation.Taut.Simplex

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

variable (V W) in
/-- A product on `V` with values in `W`, the real numbers, the complex numbers or the quaternions.
Its real part is the inner product of `V`, and it satisfies the inequality of Cauchy and Schwarz. -/
structure Pairing where
  /-- the product -/
  form : V →L[ℝ] V →L[ℝ] W
  /-- the number 1 -/
  one : W
  norm_one : ‖one‖ = 1
  inner_one : ∀ x z, ⟪one, form x z⟫ = ⟪x, z⟫
  norm_le : ∀ x z, ‖form x z‖ ≤ ‖x‖ * ‖z‖

namespace Pairing

/-- `cosh² d(x, z) = |1 - ⟨x, z⟩|² / ((1 - |x|²) (1 - |z|²))`. -/
noncomputable def coshSq (P : Pairing V W) (x z : V) : ℝ :=
  ‖P.one - P.form x z‖ ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖z‖ ^ 2))

/-- `log cosh d(x, z)`. It differs from `d(x, z)` by at most `log 2`. -/
noncomputable def logCosh (P : Pairing V W) (x z : V) : ℝ :=
  Real.log (P.coshSq x z) / 2

end Pairing

/-- A group `G` acting on the unit ball, transitively, by smooth maps that preserve the distance.
Outside of the ball nothing is said about `act`. -/
structure Motions (P : Pairing V W) (G : Type*) [Group G] where
  /-- the action -/
  act : G → V → V
  mapsTo : ∀ g, MapsTo (act g) (ball 0 1) (ball 0 1)
  one_act : ∀ x ∈ ball (0 : V) 1, act 1 x = x
  mul_act : ∀ g h, ∀ x ∈ ball (0 : V) 1, act (g * h) x = act g (act h x)
  smooth : ∀ g, ContDiffOn ℝ ∞ (act g) (ball 0 1)
  coshSq_act : ∀ g, ∀ x ∈ ball (0 : V) 1, ∀ z ∈ ball (0 : V) 1,
    P.coshSq (act g x) (act g z) = P.coshSq x z
  transitive : ∀ x ∈ ball (0 : V) 1, ∃ g, act g x = 0

variable {P : Pairing V W} {G Γ : Type*} [Group G] [Group Γ]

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

/-- The centre of mass exists. -/
def CentreMapExists (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] : Prop :=
  ∀ (P : Pairing V W) (G Γ : Type) [Group G] [Group Γ] (A : Motions P G) (i : Γ →* G),
    IsCocompactLattice A i → ∀ N : ℕ, Nonempty (CentreMap A i N)

/-- Lemma 5. `X` is a set of finite measure in `Ω`, such as a fundamental domain for the second
factor. The equations hold almost everywhere. The bound `b` serves for all `y` with `‖y‖ ≤ r` and
for all orders from 1 to `N`; a fundamental domain of `Γ` lies in such a ball. -/
def LemmaFive (A : Motions P G) (i : Γ →* G) (N : ℕ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω] [MeasurableSpace V] [BorelSpace V]
    (m : Measure Ω) (X : Set Ω) (z : Ω → V),
    (∀ γ : Γ × Γ, MeasurePreserving (fun ω : Ω => γ • ω) m m) → m X ≠ ⊤ →
    Measurable z → (∀ ω, z ω ∈ ball (0 : V) 1) →
    (∀ h : Γ, ∀ᵐ ω ∂m, z (((1, h) : Γ × Γ) • ω) = A.act (i h) (z ω)) →
    (∀ g : Γ, IntegrableOn (fun ω => P.logCosh (z (((g, 1) : Γ × Γ) • ω)) (z ω)) X m) →
    ∃ S : Ω → V → V,
      (∀ ω, MapsTo (S ω) (ball 0 1) (ball 0 1)) ∧
      (∀ ω, ContDiffOn ℝ ∞ (S ω) (ball 0 1)) ∧
      (Measurable fun q : Ω × ball (0 : V) 1 => S q.1 q.2) ∧
      (∀ g h : Γ, ∀ᵐ ω ∂m, ∀ y ∈ ball (0 : V) 1,
        S (((g, h) : Γ × Γ) • ω) (A.act (i g) y) = A.act (i h) (S ω y)) ∧
      ∀ r < 1, ∃ b : Ω → ℝ, IntegrableOn b X m ∧ ∀ ω, ∀ y : V, ‖y‖ ≤ r →
        ∀ g k : G, A.act g y = 0 → A.act k (S ω y) = 0 → ∀ j, 1 ≤ j → j ≤ N →
          minorNorm j (centredDeriv A (S ω) g k) ≤ b ω

end GroupApproximation.Taut.Simplex
