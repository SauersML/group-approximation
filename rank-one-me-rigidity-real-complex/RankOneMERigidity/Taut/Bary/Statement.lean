/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Taut.Det.Statement
public import RankOneMERigidity.Taut.Minors.Statement
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.GiryMonad

set_option autoImplicit false

/-!
# Barycentres of measures on the boundary, and natural maps: the statements

A hyperbolic space over the real numbers, the complex numbers or the quaternions is the unit ball
of a Euclidean space `V`; its boundary is the unit sphere. The only thing that has to be known about
the numbers is, for each boundary point `ξ`, the orthogonal projection `P_ξ` of `V` onto the line
through `ξ` (`Lines`). The Busemann function of `ξ`, normalized at the centre, is

  `β_ξ(y) = log |ξ - P_ξ y| - log (1 - |y| ^ 2) / 2`.

For `P_ξ y = ⟨y,ξ⟩ ξ` this is `log (|1 - ⟨y,ξ⟩| / (1 - |y| ^ 2) ^ (1/2))`.

A `Motion` is a map of the ball and the sphere that respects these functions. The only property of
the group of motions that is used is that it moves every point to the centre (`Homogeneous`). All
formulas for derivatives are stated at the centre, after such a motion.

Barycentres of measures on the boundary were used by A. Douady and C. J. Earle, Acta Math. 157
(1986), 23-48. The natural maps are due to G. Besson, G. Courtois and S. Gallot, *Entropies et
rigidités des espaces localement symétriques de courbure strictement négative*, Geom. Funct. Anal. 5
(1995), 731-799. `JacobianBound` is their volume inequality; the inequality for
determinants behind it is `Det.JacobianBound`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace RankOneMERigidity.Lib.Taut.Bary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### The space -/

variable (V) in
/-- The boundary of the hyperbolic space: the unit sphere. -/
abbrev Boundary : Type _ := sphere (0 : V) 1

variable (V) in
/-- For each boundary point `ξ` the orthogonal projection onto the line through `ξ`, over the real
numbers, the complex numbers or the quaternions. -/
structure Lines where
  /-- the projection -/
  proj : Boundary V → V →L[ℝ] V
  continuous_proj : Continuous proj
  symm : ∀ ξ v w, ⟪proj ξ v, w⟫ = ⟪v, proj ξ w⟫
  idem : ∀ ξ v, proj ξ (proj ξ v) = proj ξ v
  self : ∀ ξ : Boundary V, proj ξ ξ = ξ

namespace Lines

/-- The Busemann function of `ξ`, equal to 0 at the centre. -/
noncomputable def busemann (L : Lines V) (ξ : Boundary V) (y : V) : ℝ :=
  Real.log ‖(ξ : V) - L.proj ξ y‖ - Real.log (1 - ‖y‖ ^ 2) / 2

/-- A motion of the space: a diffeomorphism of the ball together with a homeomorphism of the
sphere, such that Busemann functions go to Busemann functions, up to constants. -/
structure Motion (L : Lines V) where
  /-- the map of the ball -/
  toFun : V → V
  /-- the inverse map of the ball -/
  invFun : V → V
  /-- the map of the sphere -/
  bd : Boundary V ≃ₜ Boundary V
  mapsTo : MapsTo toFun (ball 0 1) (ball 0 1)
  mapsTo_inv : MapsTo invFun (ball 0 1) (ball 0 1)
  left_inv : LeftInvOn invFun toFun (ball 0 1)
  right_inv : RightInvOn invFun toFun (ball 0 1)
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) toFun (ball 0 1)
  smooth_inv : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) invFun (ball 0 1)
  busemann_sub : ∀ ξ, ∀ x ∈ ball (0 : V) 1, ∀ y ∈ ball (0 : V) 1,
    L.busemann (bd ξ) (toFun y) - L.busemann (bd ξ) (toFun x) = L.busemann ξ y - L.busemann ξ x

/-- Every point can be moved to the centre. -/
def Homogeneous (L : Lines V) : Prop :=
  ∀ y ∈ ball (0 : V) 1, ∃ g : L.Motion, g.toFun y = 0

end Lines

/-! ### Barycentres -/

variable [MeasurableSpace V]

/-- The measure is not zero, and every atom has less than half of the mass. -/
def SmallAtoms (μ : Measure (Boundary V)) : Prop :=
  μ ≠ 0 ∧ ∀ ξ, μ {ξ} < μ univ / 2

/-- The quadratic form `∫ dβ_ξ ⊗ dβ_ξ dμ` at the centre. -/
noncomputable def second (μ : Measure (Boundary V)) : V →L[ℝ] V :=
  ∫ ξ : Boundary V, rankOne ℝ (ξ : V) (ξ : V) ∂μ

namespace Lines

/-- The mean of the Busemann functions. -/
noncomputable def energy (L : Lines V) (μ : Measure (Boundary V)) (y : V) : ℝ :=
  ∫ ξ, L.busemann ξ y ∂μ

/-- `q` is a point of the ball where the mean of the Busemann functions is smallest. -/
def IsBar (L : Lines V) (μ : Measure (Boundary V)) (q : V) : Prop :=
  q ∈ ball (0 : V) 1 ∧ ∀ y ∈ ball (0 : V) 1, L.energy μ q ≤ L.energy μ y

open Classical in
/-- The barycentre of a finite measure with small atoms (and 0 for all other measures). -/
noncomputable def bar (L : Lines V) (μ : Measure (Boundary V)) : V :=
  if h : IsFiniteMeasure μ ∧ SmallAtoms μ ∧ ∃ q, L.IsBar μ q then h.2.2.choose else 0

/-- The mean of the Hessians of the Busemann functions at the centre: for one `ξ` it is
`(1 - ξξᵀ) + (P_ξ - ξξᵀ)`. -/
noncomputable def hess (L : Lines V) (μ : Measure (Boundary V)) : V →L[ℝ] V :=
  ∫ ξ : Boundary V,
    (ContinuousLinearMap.id ℝ V - (2 : ℝ) • rankOne ℝ (ξ : V) (ξ : V) + L.proj ξ) ∂μ

/-- The mean of the Busemann functions tends to infinity at the boundary. -/
def EnergyProper (L : Lines V) : Prop :=
  ∀ μ : Measure (Boundary V), IsFiniteMeasure μ → SmallAtoms μ →
    ∀ C : ℝ, ∃ r < 1, ∀ y ∈ ball (0 : V) 1, r ≤ ‖y‖ → C ≤ L.energy μ y

/-- The mean of the Busemann functions is strictly convex along all geodesics. -/
def EnergyStrictlyConvex (L : Lines V) : Prop :=
  ∀ μ : Measure (Boundary V), IsFiniteMeasure μ → SmallAtoms μ →
    ∀ (g : L.Motion) (v : V), ‖v‖ = 1 →
      StrictConvexOn ℝ univ fun t : ℝ => L.energy μ (g.toFun (Real.tanh t • v))

/-- There is exactly one barycentre, and `bar` is it. -/
def BarUnique (L : Lines V) : Prop :=
  ∀ μ : Measure (Boundary V), IsFiniteMeasure μ → SmallAtoms μ →
    L.IsBar μ (L.bar μ) ∧ ∀ q, L.IsBar μ q → q = L.bar μ

/-- The barycentre is the only critical point of the mean of the Busemann functions. -/
def BarCritical (L : Lines V) : Prop :=
  ∀ μ : Measure (Boundary V), IsFiniteMeasure μ → SmallAtoms μ →
    ∀ q ∈ ball (0 : V) 1, HasFDerivAt (L.energy μ) (0 : V →L[ℝ] ℝ) q ↔ q = L.bar μ

/-- Motions carry barycentres to barycentres. -/
def BarEquivariant (L : Lines V) : Prop :=
  ∀ μ : Measure (Boundary V), IsFiniteMeasure μ → SmallAtoms μ →
    ∀ g : L.Motion, L.bar (μ.map g.bd) = g.toFun (L.bar μ)

/-- The barycentre depends measurably on the measure. -/
def BarMeasurable (L : Lines V) : Prop :=
  Measurable L.bar

end Lines

/-! ### Dependence on parameters -/

section Parameters

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Z]

/-- The image under `Ψ` of the measure with density `f`. -/
noncomputable def weighted (lam : Measure Z) (Ψ : Z → Boundary V) (f : Z → ℝ) :
    Measure (Boundary V) :=
  (lam.withDensity fun z => ENNReal.ofReal (f z)).map Ψ

/-- `f p z` is continuously differentiable in `p ∈ U`, with derivative `f' p z`; both are bounded,
locally uniformly in `p`. -/
structure SmoothFamily {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (lam : Measure Z)
    (U : Set E) (f : E → Z → W) (f' : E → Z → E →L[ℝ] W) : Prop where
  isOpen : IsOpen U
  measurable : ∀ p ∈ U, AEStronglyMeasurable (f p) lam
  measurable_deriv : ∀ p ∈ U, AEStronglyMeasurable (f' p) lam
  hasFDerivAt : ∀ p ∈ U, ∀ z, HasFDerivAt (fun p => f p z) (f' p z) p
  continuousOn : ∀ z, ContinuousOn (fun p => f' p z) U
  bounded : ∀ p ∈ U, ∃ C : ℝ, ∀ᶠ p' in 𝓝 p, ∀ z, ‖f p' z‖ ≤ C ∧ ‖f' p' z‖ ≤ C

/-- The barycentre of a measure with a smooth density is continuously differentiable in the
parameter. The last line is the derivative, after a motion `g` that moves the barycentre to the
centre. -/
def Lines.BarSmooth (L : Lines V) (E Z : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] : Prop :=
  ∀ (lam : Measure Z) (Ψ : Z → Boundary V) (U : Set E) (w : E → Z → ℝ) (w' : E → Z → E →L[ℝ] ℝ),
    IsFiniteMeasure lam → Measurable Ψ → SmoothFamily lam U w w' →
    (∀ p ∈ U, ∀ z, 0 ≤ w p z) → (∀ p ∈ U, SmallAtoms (weighted lam Ψ (w p))) →
    ContDiffOn ℝ 1 (fun p => L.bar (weighted lam Ψ (w p))) U ∧
      ∀ p ∈ U, ∀ g : L.Motion, g.toFun (L.bar (weighted lam Ψ (w p))) = 0 → ∀ (e : E) (u : V),
        ⟪L.hess ((weighted lam Ψ (w p)).map g.bd)
            (fderiv ℝ (fun p => g.toFun (L.bar (weighted lam Ψ (w p)))) p e), u⟫ =
          ∫ z, w' p z e * ⟪(g.bd (Ψ z) : V), u⟫ ∂lam

end Parameters

/-! ### Natural maps -/

namespace Lines

/-- The measure on the boundary seen from the point `y`; `ν` is the one seen from the centre and `h`
the volume entropy. -/
noncomputable def visual (L : Lines V) (ν : Measure (Boundary V)) (h : ℝ) (y : V) :
    Measure (Boundary V) :=
  ν.withDensity fun ξ => ENNReal.ofReal (Real.exp (-h * L.busemann ξ y))

/-- What is used of the measure on the boundary seen from the centre. The last line is the second
half of (0.1). -/
structure IsVisual (L : Lines V) (ν : Measure (Boundary V)) (h : ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  noAtoms : ∀ ξ, ν {ξ} = 0
  pos : 0 < h
  map_eq : ∀ g : L.Motion, ν.map g.bd = L.visual ν h (g.toFun 0)
  mean : ∀ v : V, ∫ ξ : Boundary V, ⟪(ξ : V), v⟫ ∂ν = 0
  moment : ∀ v : V, ∫ ξ : Boundary V, ⟪(ξ : V), v⟫ ^ 2 ∂ν = ‖v‖ ^ 2 / Module.finrank ℝ V

/-- The natural map of a map `Φ` of the boundary: `y` goes to the barycentre of the image of the
measure seen from `y`. -/
noncomputable def natural (L : Lines V) (ν : Measure (Boundary V)) (h : ℝ)
    (Φ : Boundary V → Boundary V) (y : V) : V :=
  L.bar ((L.visual ν h y).map Φ)

/-- `Φ` is measurable, and the image of `ν` has no atoms. -/
structure Admissible (ν : Measure (Boundary V)) (Φ : Boundary V → Boundary V) : Prop where
  measurable : Measurable Φ
  noAtoms : ∀ ξ, ν (Φ ⁻¹' {ξ}) = 0

/-- The barycentre of the measure seen from `y` is `y`. -/
def NaturalId (L : Lines V) : Prop :=
  ∀ (ν : Measure (Boundary V)) (h : ℝ), L.IsVisual ν h →
    ∀ y ∈ ball (0 : V) 1, L.bar (L.visual ν h y) = y

/-- Natural maps are continuously differentiable maps of the ball into itself. -/
def NaturalSmooth (L : Lines V) : Prop :=
  ∀ (ν : Measure (Boundary V)) (h : ℝ) (Φ : Boundary V → Boundary V), L.IsVisual ν h →
    Admissible ν Φ →
    MapsTo (L.natural ν h Φ) (ball 0 1) (ball 0 1) ∧ ContDiffOn ℝ 1 (L.natural ν h Φ) (ball 0 1)

/-- The natural map depends equivariantly on `Φ`. -/
def NaturalEquivariant (L : Lines V) : Prop :=
  ∀ (ν : Measure (Boundary V)) (h : ℝ) (Φ Φ' : Boundary V → Boundary V), L.IsVisual ν h →
    Admissible ν Φ → Measurable Φ' →
    ∀ g k : L.Motion, (∀ᵐ ξ ∂ν, Φ' (g.bd ξ) = k.bd (Φ ξ)) →
      ∀ y ∈ ball (0 : V) 1, L.natural ν h Φ' (g.toFun y) = k.toFun (L.natural ν h Φ y)

/-- The natural maps of a measurable family of boundary maps are measurable in both variables. -/
def NaturalMeasurable (L : Lines V) (Ω : Type*) [MeasurableSpace Ω] : Prop :=
  ∀ (ν : Measure (Boundary V)) (h : ℝ) (Φ : Ω → Boundary V → Boundary V), L.IsVisual ν h →
    Measurable (fun p : Ω × Boundary V => Φ p.1 p.2) →
    Measurable fun p : Ω × ball (0 : V) 1 => L.natural ν h (Φ p.1) p.2

/-- The derivative of the natural map at `y`, in the frames given by the motions `g`, `k`, which
move `y` and its image to the centre. -/
noncomputable def naturalDeriv (L : Lines V) (ν : Measure (Boundary V)) (h : ℝ)
    (Φ : Boundary V → Boundary V) (g k : L.Motion) : V →L[ℝ] V :=
  fderiv ℝ (k.toFun ∘ L.natural ν h Φ ∘ g.invFun) 0

/-- The formula (2.1) for the derivative of the natural map. -/
def NaturalDerivative (L : Lines V) : Prop :=
  ∀ (ν : Measure (Boundary V)) (h : ℝ) (Φ : Boundary V → Boundary V), L.IsVisual ν h →
    Admissible ν Φ → ∀ y ∈ ball (0 : V) 1, ∀ g k : L.Motion, g.toFun y = 0 →
    k.toFun (L.natural ν h Φ y) = 0 → ∀ v u : V,
      ⟪L.hess (ν.map (k.bd ∘ Φ ∘ g.bd.symm)) (L.naturalDeriv ν h Φ g k v), u⟫ =
        h * ∫ ξ : Boundary V, ⟪(ξ : V), v⟫ * ⟪(k.bd (Φ (g.bd.symm ξ)) : V), u⟫ ∂ν

/-- The lines are lines over an algebra of dimension `δ`: the projections `P_ξ` depend linearly on
`ξξᵀ`. In an orthonormal basis `b`, `(δ - 1) T(ξξᵀ) = P_ξ - ξξᵀ`, with a linear map `T` that keeps
positivity, the trace and the identity. -/
structure IsLinear (L : Lines V) (δ : ℝ) {n : Type} [Fintype n] [DecidableEq n]
    (b : OrthonormalBasis n ℝ V) (T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ) : Prop where
  bistochastic : Det.Bistochastic T
  one_le : 1 ≤ δ
  add_two_le : δ + 2 ≤ Fintype.card n
  map_rankOne : ∀ ξ : Boundary V,
    (δ - 1) • T (LinearMap.toMatrix b.toBasis b.toBasis (rankOne ℝ (ξ : V) (ξ : V))) =
      LinearMap.toMatrix b.toBasis b.toBasis (L.proj ξ) -
        LinearMap.toMatrix b.toBasis b.toBasis (rankOne ℝ (ξ : V) (ξ : V))

/-- Lemma 3. The natural map does not increase volume, and where it preserves volume, its derivative
is an isometry. -/
def JacobianBound (L : Lines V) (h : ℝ) : Prop :=
  ∀ (ν : Measure (Boundary V)) (Φ : Boundary V → Boundary V), L.IsVisual ν h →
    Admissible ν Φ → ∀ y ∈ ball (0 : V) 1, ∀ g k : L.Motion,
    g.toFun y = 0 → k.toFun (L.natural ν h Φ y) = 0 →
      |(L.naturalDeriv ν h Φ g k).det| ≤ 1 ∧
        (|(L.naturalDeriv ν h Φ g k).det| = 1 → ∀ v, ‖L.naturalDeriv ν h Φ g k v‖ = ‖v‖)

/-- The minors of order at least 3 of the derivative of a natural map are bounded by a constant that
depends only on `h` and the order. -/
def MinorBound (L : Lines V) : Prop :=
  ∀ (ν : Measure (Boundary V)) (h : ℝ) (Φ : Boundary V → Boundary V), L.IsVisual ν h →
    Admissible ν Φ → ∀ y ∈ ball (0 : V) 1, ∀ g k : L.Motion,
    g.toFun y = 0 → k.toFun (L.natural ν h Φ y) = 0 → ∀ j : ℕ, 3 ≤ j →
      minorNorm j (L.naturalDeriv ν h Φ g k) ≤ h ^ j * 2 ^ (j - 1)

end Lines

end RankOneMERigidity.Lib.Taut.Bary
