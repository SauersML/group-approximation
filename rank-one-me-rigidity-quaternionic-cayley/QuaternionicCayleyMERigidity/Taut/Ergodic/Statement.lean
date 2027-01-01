/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Boundary.Statement
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.Metrizable.Basic

/-!
# Ergodicity and amenability at the boundary: the statements

Three facts about a lattice that acts on the boundary `B` of a hyperbolic space, in the form in
which the construction of boundary maps of a coupling uses them.

* `ErgodicityStatement`: the coupling times two copies of the boundary is still ergodic.  This is
  the consequence of the theorem of R. Howe and C. C. Moore (J. Funct. Anal. 32 (1979), 72-96) that
  is needed.  Only the older argument of F. Mautner (Ann. of Math. 65 (1957), 416-431) is used.
* `AmenabilityStatement`: the action on the boundary is amenable in the sense of R. J. Zimmer
  (J. Funct. Anal. 27 (1978), 350-372).
* `NoInvariantProbabilityStatement`: a lattice has no invariant probability measure on the
  boundary.

The conclusions are the definitions of `Taut.Boundary.Statement`: `Boundary.ErgodicOnPairs`,
`Boundary.HasEquivariantFamily` and `Boundary.NoInvariantProbability`.

No hyperbolic space occurs here.  What is used of the geometry is collected in two structures:
`NorthSouth`, one element of the big group with two fixed points on `B` and the elements that it
contracts, and `Rays`, the rays from a base point to the points of `B`.
-/

set_option autoImplicit false

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut.Ergodic

/-- Two groups act on `(Ω, m)`.  The space is *ergodic* for both together: an invariant measurable
set is null or has a null complement. -/
def JointlyErgodic (Γ₁ Γ₂ : Type*) {Ω : Type*} [Group Γ₁] [Group Γ₂] [MeasurableSpace Ω]
    [MulAction Γ₁ Ω] [MulAction Γ₂ Ω] (m : Measure Ω) : Prop :=
  ∀ s : Set Ω, MeasurableSet s → (∀ (g : Γ₁) (h : Γ₂) (ω : Ω), g • h • ω ∈ s ↔ ω ∈ s) →
    m s = 0 ∨ m sᶜ = 0

/-! ## What is used of the geometry -/

/-- An element `a` of `G` with two fixed points `p ≠ q` on `B`.  Every other point `b ≠ p` is the
image of `q` under an element `u` that fixes `p` and is contracted by `a`, that is,
`a⁻ⁿ u aⁿ → 1`; and the same with `p` and `q` exchanged and `a⁻¹` in place of `a`.

In a group of isometries of a hyperbolic space `a` is a translation along a geodesic from `q` to
`p`, and the `u` are the unipotent elements that fix `p`. -/
structure NorthSouth (G B : Type*) [Group G] [TopologicalSpace G] [MulAction G B] where
  /-- the translation -/
  a : G
  /-- the attracting fixed point -/
  p : B
  /-- the repelling fixed point -/
  q : B
  ne : p ≠ q
  smul_p : a • p = p
  smul_q : a • q = q
  exists_fix_p : ∀ b : B, b ≠ p → ∃ u : G, u • p = p ∧ u • q = b ∧
    Tendsto (fun n : ℕ ↦ (a ^ n)⁻¹ * u * a ^ n) atTop (𝓝 1)
  exists_fix_q : ∀ b : B, b ≠ q → ∃ u : G, u • q = q ∧ u • p = b ∧
    Tendsto (fun n : ℕ ↦ a ^ n * u * (a ^ n)⁻¹) atTop (𝓝 1)

/-- A ray `t ↦ ray b t` in `H` for every point `b` of the boundary, continuous in both variables.
An element `g` maps the ray to `b` to a ray that becomes the ray to `g b`, after a shift of the
time.  In a hyperbolic space these are the geodesic rays from one base point. -/
structure Rays (Γ H B : Type*) [Group Γ] [PseudoMetricSpace H] [TopologicalSpace B]
    [MulAction Γ H] [MulAction Γ B] where
  /-- the point at time `t` on the ray to `b` -/
  ray : B → ℝ → H
  continuous_ray : Continuous fun x : B × ℝ ↦ ray x.1 x.2
  asymptotic : ∀ (g : Γ) (b : B), ∃ s : ℝ,
    Tendsto (fun t : ℝ ↦ dist (g • ray b t) (ray (g • b) (t + s))) atTop (𝓝 0)

/-! ## The three statements -/

/-- **Ergodicity.**  `Γ₁` acts on `G` by left multiplication through a homomorphism, with a
fundamental domain `D` of finite Haar measure.  `Γ₁` and `Γ₂` act on `(Ω, m)`, they commute and
preserve the measure, together they are ergodic, and `Γ₂` has a fundamental domain `Y` of finite
measure.  `G` is transitive on `B` and has an element as in `NorthSouth`; `ν` is a measure on `B`
without atoms whose null sets are invariant under `G`.  Then `Ω × B × B` is ergodic. -/
def ErgodicityStatement : Prop :=
  ∀ (G B Ω Γ₁ Γ₂ : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    [MulAction G B] [ContinuousSMul G B] [MulAction.IsPretransitive G B]
    [Group Γ₁] [Countable Γ₁] [Group Γ₂] [Countable Γ₂]
    [MulAction Γ₁ G] [IsScalarTower Γ₁ G G] [MulAction Γ₁ B] [IsScalarTower Γ₁ G B]
    [MeasurableSpace Ω] [MulAction Γ₁ Ω] [MulAction Γ₂ Ω] [SMulCommClass Γ₁ Γ₂ Ω]
    [MeasurableConstSMul Γ₁ Ω] [MeasurableConstSMul Γ₂ Ω]
    (μ : Measure G) [μ.IsHaarMeasure] (D : Set G) (m : Measure Ω) [SigmaFinite m]
    [SMulInvariantMeasure Γ₁ Ω m] [SMulInvariantMeasure Γ₂ Ω m] (Y : Set Ω)
    (ν : Measure B) [SigmaFinite ν] [NullSingletonClass ν] (_ : NorthSouth G B),
    IsFundamentalDomain Γ₁ D μ → μ D ≠ ∞ →
    IsFundamentalDomain Γ₂ Y m → m Y ≠ ∞ →
    (∀ g : G, MeasureTheory.QuasiMeasurePreserving (fun b : B ↦ g • b) ν ν) →
    JointlyErgodic Γ₁ Γ₂ m → Boundary.ErgodicOnPairs Γ₁ Γ₂ m ν

/-- **Amenability.**  `Γ₁` acts properly and cocompactly by isometries on a proper metric space `H`
and has rays from a point of `H` to the points of `B`.  Then for every pair of commuting actions of
`Γ₁` and `Γ₂` on `(Ω, m)`, where `Γ₂` has a fundamental domain, and for every compact metrizable
space `Z` on which `Γ₂` acts, there is an equivariant measurable map from `Ω × B` to the
probability measures on `Z`. -/
def AmenabilityStatement : Prop :=
  ∀ (H B Z Ω Γ₁ Γ₂ : Type*)
    [Group Γ₁] [Countable Γ₁] [Group Γ₂] [Countable Γ₂]
    [MetricSpace H] [ProperSpace H] [MulAction Γ₁ H] [IsIsometricSMul Γ₁ H]
    [ProperlyDiscontinuousSMul Γ₁ H]
    [TopologicalSpace B] [PolishSpace B] [MeasurableSpace B] [BorelSpace B] [MulAction Γ₁ B]
    [ContinuousConstSMul Γ₁ B]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z] [Nonempty Z]
    [MeasurableSpace Z] [BorelSpace Z] [MulAction Γ₂ Z] [ContinuousConstSMul Γ₂ Z]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction Γ₁ Ω] [MulAction Γ₂ Ω]
    [SMulCommClass Γ₁ Γ₂ Ω] [MeasurableConstSMul Γ₁ Ω] [MeasurableConstSMul Γ₂ Ω]
    (K : Set H) (m : Measure Ω) [SigmaFinite m] [SMulInvariantMeasure Γ₁ Ω m]
    [SMulInvariantMeasure Γ₂ Ω m] (Y : Set Ω) (ν : Measure B) [SigmaFinite ν] (_ : Rays Γ₁ H B),
    IsCompact K → (∀ y : H, ∃ g : Γ₁, g • y ∈ K) →
    IsFundamentalDomain Γ₂ Y m →
    (∀ g : Γ₁, MeasureTheory.QuasiMeasurePreserving (fun b : B ↦ g • b) ν ν) →
    Boundary.HasEquivariantFamily (C := Z) Γ₁ Γ₂ m ν

/-- **No invariant probability measure.**  Let `G` be transitive on the infinite space `B`, with an
element as in `NorthSouth`, and let `Γ₁` act on `G` by left multiplication with a fundamental
domain of finite Haar measure.  Then no probability measure on `B` is invariant under `Γ₁`. -/
def NoInvariantProbabilityStatement : Prop :=
  ∀ (G B Γ₁ : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace B] [TopologicalSpace.MetrizableSpace B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B] [Infinite B] [MulAction G B] [ContinuousSMul G B]
    [MulAction.IsPretransitive G B]
    [Group Γ₁] [Countable Γ₁]
    [MulAction Γ₁ G] [IsScalarTower Γ₁ G G] [MulAction Γ₁ B] [IsScalarTower Γ₁ G B]
    (μ : Measure G) [μ.IsHaarMeasure] (D : Set G) (_ : NorthSouth G B),
    IsFundamentalDomain Γ₁ D μ → μ D ≠ ∞ → Boundary.NoInvariantProbability Γ₁ B

end QuaternionicCayleyMERigidity.Lib.Taut.Ergodic
