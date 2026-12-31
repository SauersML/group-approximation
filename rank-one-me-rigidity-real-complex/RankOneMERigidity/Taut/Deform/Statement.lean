/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Taut.Minors.Statement
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Module.Determinant

/-!
# The deformation, and the end of the proof of Theorem 1: definitions and interface

Hyperbolic space over `ℝ`, `ℂ` or the quaternions is read in one chart, all of a Euclidean space
`E`. This file lists what the last part of the proof uses of the space, of the barycentre and of the
action of a lattice. Nothing here is assumed of the literature: every field is proved for the explicit
model, those of `Space` in `Model/DeformSpace.lean`, those of `Barycentre` in `Bary/Hyp.lean`, and
those of `IsometricAction` in `Lattice/Hyp.lean`. The mathematics of this part: the natural maps are
due to G. Besson, G. Courtois and S. Gallot, their use for cocycles to A. Savini.

The parameter of the deformation is an angle `s`, with `t = sin² s`. So the weights `cos² s` and
`sin² s` are nonnegative for every real `s`, and there are no end points to treat separately.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace RankOneMERigidity.Lib.Taut.Deform

/-- Linear maps of `E` to itself. -/
abbrev Lin (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Type _ := E →L[ℝ] E

/-- Hyperbolic space in one chart, with an orthonormal frame `L y` of the tangent space at each
point `y`, the gradients `u b y` of the Busemann functions `β b` in this frame, and the visual
measures `ν y` on the boundary `B`. -/
structure Space (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (B : Type*) [MeasurableSpace B] where
  /-- the distance -/
  dist : E → E → ℝ
  /-- the frame: `‖L y v‖` is the length of the tangent vector `v` at `y` -/
  L : E → E ≃L[ℝ] E
  /-- the Busemann functions -/
  β : B → E → ℝ
  /-- their gradients, in the frame -/
  u : B → E → E
  /-- the visual measures -/
  ν : E → Measure B
  /-- the volume entropy -/
  h : ℝ
  h_pos : 0 < h
  prob : ∀ y, IsProbabilityMeasure (ν y)
  noAtoms : ∀ y, NullSingletonClass (ν y)
  ac : ∀ y z, ν y ≪ ν z
  L_cont : Continuous fun y => (L y : Lin E)
  L_det : ∀ y, 0 < (L y : Lin E).det
  norm_u : ∀ b y, ‖u b y‖ = 1
  u_cont : ∀ b, Continuous (u b)
  u_meas : ∀ y, Measurable fun b => u b y
  deriv_β : ∀ b y, HasFDerivAt (β b) ((innerSL ℝ (u b y)).comp (L y : Lin E)) y
  /-- the second half of (0.1) -/
  second_moment : ∀ y v, ∫ b, ⟪u b y, v⟫ ^ 2 ∂ν y = ‖v‖ ^ 2 / Module.finrank ℝ E
  /-- the distance is the largest difference of a Busemann function ... -/
  β_le : ∀ b y z, β b y - β b z ≤ dist y z
  /-- ... and it is nearly reached on a set of positive measure -/
  le_β : ∀ y z, ∀ ε > 0, ν y {b | dist y z - ε < β b y - β b z} ≠ 0
  /-- two points are joined by a path whose speed is at most their distance -/
  path : ∀ y z, ∃ c c' : ℝ → E, c 0 = y ∧ c 1 = z ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt c (c' t) t ∧ ‖L (c t) (c' t)‖ ≤ dist y z
  proper : ∀ y r, IsCompact {z | dist y z ≤ r}
  dist_cont : ∀ y, Continuous (dist y)
  dist_self : ∀ y, dist y y = 0
  eq_of_dist : ∀ y z, dist y z = 0 → y = z

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of `Q` at `y`, read in the orthonormal frames at `y` and `Q y`. -/
noncomputable def frameDeriv (L : E → E ≃L[ℝ] E)
    (Q : E → E) (y : E) : Lin E :=
  ((L (Q y) : Lin E).comp (fderiv ℝ Q y)).comp ((L y).symm : Lin E)

variable [MeasurableSpace E] {B : Type*} [MeasurableSpace B]

/-- The volume of the space, in the chart. -/
noncomputable def Space.vol [FiniteDimensional ℝ E] [BorelSpace E] (𝓗 : Space E B) :
    Measure E :=
  volume.withDensity fun y => ENNReal.ofReal (𝓗.L y : Lin E).det

/-- The measures of the deformation: `(1-t) ν_y + t Ψ_* ν_z` with `t = sin² s`, `p = (s, y, z)`. -/
noncomputable def mix (𝓗 : Space E B) (Ψ : B → B)
    (p : ℝ × E × E) : Measure B :=
  ENNReal.ofReal (Real.cos p.1 ^ 2) • 𝓗.ν p.2.1 +
    ENNReal.ofReal (Real.sin p.1 ^ 2) • (𝓗.ν p.2.2).map Ψ

/-- What is used of the barycentre. `H μ q` and `K μ q` are the integrals of `dβ_b ⊗ dβ_b` and
of the Hessians of `β_b` at `q`, in the frame at `q`. -/
structure Barycentre (𝓗 : Space E B) where
  /-- the barycentre -/
  bar : Measure B → E
  measurable_bar : Measurable fun μ : {μ : Measure B // IsProbabilityMeasure μ} => bar μ
  bar_ν : ∀ y, bar (𝓗.ν y) = y
  /-- the integral of `dβ_b ⊗ dβ_b` -/
  H : Measure B → E → Lin E
  /-- the integral of the Hessians -/
  K : Measure B → E → Lin E
  H_apply : ∀ (μ : Measure B) [IsProbabilityMeasure μ] q v w,
    ⟪H μ q v, w⟫ = ∫ b, ⟪𝓗.u b q, v⟫ * ⟪𝓗.u b q, w⟫ ∂μ
  /-- `H` is positive with trace 1, without atoms its largest eigenvalue is smaller than 1, and
  `K ≥ I - H` by the first half of (0.1) -/
  pair : ∀ (μ : Measure B) [IsProbabilityMeasure μ] [NullSingletonClass μ] q, BarycentrePair (H μ q) (K μ q)
  /-- the trace of the Hessian of a Busemann function is the volume entropy -/
  K_trace : ∀ (μ : Measure B) [IsProbabilityMeasure μ] q,
    LinearMap.trace ℝ _ (K μ q : E →ₗ[ℝ] E) = 𝓗.h
  /-- smooth dependence of the barycentre of the mixed measures -/
  smooth : ∀ Ψ : B → B, Measurable Ψ → (∀ y, NullSingletonClass ((𝓗.ν y).map Ψ)) →
    ContDiff ℝ 1 fun p => bar (mix 𝓗 Ψ p)
  /-- the natural map `y ↦ bar (Ψ_* ν_y)` is infinitely differentiable -/
  smooth_top : ∀ Ψ : B → B, Measurable Ψ → (∀ y, NullSingletonClass ((𝓗.ν y).map Ψ)) →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => bar ((𝓗.ν y).map Ψ)
  /-- (2.1) for the mixed measures, for a change of the two points -/
  deriv : ∀ Ψ : B → B, Measurable Ψ → (∀ y, NullSingletonClass ((𝓗.ν y).map Ψ)) →
    ∀ (p : ℝ × E × E) (v v' w : E),
    ⟪K (mix 𝓗 Ψ p) (bar (mix 𝓗 Ψ p)) (𝓗.L (bar (mix 𝓗 Ψ p))
      (fderiv ℝ (fun p => bar (mix 𝓗 Ψ p)) p (0, v, v'))), w⟫ =
    Real.cos p.1 ^ 2 * (𝓗.h * ∫ b, ⟪𝓗.u b (bar (mix 𝓗 Ψ p)), w⟫ *
      ⟪𝓗.u b p.2.1, 𝓗.L p.2.1 v⟫ ∂𝓗.ν p.2.1) +
    Real.sin p.1 ^ 2 * (𝓗.h * ∫ b, ⟪𝓗.u (Ψ b) (bar (mix 𝓗 Ψ p)), w⟫ *
      ⟪𝓗.u b p.2.2, 𝓗.L p.2.2 v'⟫ ∂𝓗.ν p.2.2)
  /-- Lemma 3 for the natural map `y ↦ bar (Ψ_* ν_y)` -/
  jac : ∀ Ψ : B → B, Measurable Ψ → (∀ y, NullSingletonClass ((𝓗.ν y).map Ψ)) → ∀ y,
    |(frameDeriv 𝓗.L (fun y => bar ((𝓗.ν y).map Ψ)) y).det| ≤ 1 ∧
      (|(frameDeriv 𝓗.L (fun y => bar ((𝓗.ν y).map Ψ)) y).det| = 1 →
        ∀ v, ‖frameDeriv 𝓗.L (fun y => bar ((𝓗.ν y).map Ψ)) y v‖ = ‖v‖)

/-- What is used of an action by isometries that preserve the orientation, on the space and its
boundary. -/
structure IsometricAction [FiniteDimensional ℝ E] [BorelSpace E] (𝓗 : Space E B)
    (𝓑 : Barycentre 𝓗) (Γ : Type*) [Group Γ] [MulAction Γ E] [MulAction Γ B] :
    Prop where
  differentiable : ∀ g : Γ, Differentiable ℝ fun y : E => g • y
  det_eq_one : ∀ (g : Γ) y, (frameDeriv 𝓗.L (fun y => g • y) y).det = 1
  measurable_boundary : ∀ g : Γ, Measurable fun b : B => g • b
  ν_smul : ∀ (g : Γ) y, 𝓗.ν (g • y) = (𝓗.ν y).map fun b => g • b
  measurePreserving : ∀ g : Γ, MeasurePreserving (fun y : E => g • y) 𝓗.vol 𝓗.vol
  bar_smul : ∀ (g : Γ) (μ : Measure B) [IsProbabilityMeasure μ] [NullSingletonClass μ],
    𝓑.bar (μ.map fun b => g • b) = g • 𝓑.bar μ

/-- A map `Q` of `(Ω × V, ρ₁)` to `(Ω × V, ρ₂)` over `Ω`, with signed Jacobian `J`, has degree `d`:
the formula of Lemma 4, for all bounded measurable functions in the class `Inv`. That `J` is
integrable is not part of the definition: whoever uses it needs that separately. -/
def HasDegree {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V] (ρ₁ ρ₂ : Measure (Ω × V))
    (Inv : (Ω × V → ℝ) → Prop) (J : Ω × V → ℝ) (Q : Ω → V → V) (d : ℤ) : Prop :=
  ∀ q : Ω × V → ℝ, Measurable q → (∃ C, ∀ p, |q p| ≤ C) → Inv q →
    ∫ p, J p * q (p.1, Q p.1 p.2) ∂ρ₁ = d * ∫ p, q p ∂ρ₂

/-- The two projections of `Γ × Γ`: the side `true` is the first factor. -/
def side {Γ : Type*} [Group Γ] : Bool → Γ × Γ →* Γ
  | true => MonoidHom.fst Γ Γ
  | false => MonoidHom.snd Γ Γ

/-- `Q` is equivariant from side `i` to side `j`; for `i = true`, `j = false` this is (3.1). -/
def Equivariant {Γ Ω V W : Type*} [Group Γ] [MulAction (Γ × Γ) Ω] [MulAction Γ V] [MulAction Γ W]
    [MeasurableSpace Ω] (m : Measure Ω) (i j : Bool) (Q : Ω → V → W) : Prop :=
  ∀ γ : Γ × Γ, ∀ᵐ ω ∂m, ∀ y, Q (γ • ω) (side i γ • y) = side j γ • Q ω y

/-- A function on `Ω × V` is invariant for the action on side `j`. -/
def Invariant {Γ Ω V : Type*} [Group Γ] [MulAction (Γ × Γ) Ω] [MulAction Γ V]
    [MeasurableSpace Ω] (m : Measure Ω) (j : Bool) (q : Ω × V → ℝ) : Prop :=
  ∀ γ : Γ × Γ, ∀ᵐ ω ∂m, ∀ y, q (γ • ω, side j γ • y) = q (ω, y)

end RankOneMERigidity.Lib.Taut.Deform
