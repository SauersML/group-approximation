/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Boundary maps of couplings: definitions and statement

Two countable groups `Γ₁`, `Γ₂` act on `(Ω, m)`, the actions commute and preserve `m`.  `Γ₁` also
acts on a probability space `(B, ν)`, and `Γ₂` on a Polish space `C`.  For a coupling of two
lattices in the isometry group of a hyperbolic space, `B` and `C` are both the sphere at infinity
and `ν` is the visual measure of a point; `ν` is only quasi-invariant.

The theorem (`exists_boundaryMap`, in `Main.lean`) says that there is a measurable map
`Φ : Ω × B → C` with `Φ (g • h • ω, g • b) = h • Φ (ω, b)` almost everywhere, and that for almost
every `ω` the image of `ν` under `Φ (ω, ·)` has no atoms.  Its hypotheses are `ErgodicOnPairs`,
`HasEquivariantFamily`, `NoInvariantProbability`, `HasCentre`, `HasGauge`, a fundamental domain of
finite measure for `Γ₁`, `m ≠ 0`, and that `ν` is quasi-invariant under `Γ₁`.

The result is standard for lattices in simple groups of rank one; the method goes back to
G. A. Margulis, H. Furstenberg and R. J. Zimmer (*Ergodic theory and semisimple groups*, 1984).
For couplings of lattices in the real hyperbolic case the map is (3.1) in U. Bader, A. Furman and
R. Sauer, arXiv:1006.5193, who refer to M. Burger and S. Mozes (1996), Corollary 3.2, and N. Monod
and Y. Shalom (2004), Proposition 3.3.
No geometry is used here: the space `H` enters only through a centre of measures (`HasCentre`), and
the sphere only through a function like `|1 - ⟨x, y⟩|` (`HasGauge`).  This function takes the place
of the barycentre of four points and the proper action on `H` in the usual argument.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Boundary

variable {Ω B C : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace C]

/-- The probability measures on `C` all of whose atoms have mass less than `1/2`. -/
def LightAtoms (C : Type*) [MeasurableSpace C] : Set (Measure C) :=
  {μ | IsProbabilityMeasure μ ∧ ∀ c, μ {c} < 2⁻¹}

/-- `Γ₁ × Γ₂` is ergodic on `Ω × B × B`, where `(g, h)` maps `(ω, b, b')` to
`(g • h • ω, g • b, g • b')`: an invariant measurable set is null or has a null complement.
With `X = Γ₂ \ Ω` this is ergodicity of `Γ₁` on `X × B × B`. -/
def ErgodicOnPairs (Γ₁ Γ₂ : Type*) [Group Γ₁] [Group Γ₂] [MulAction Γ₁ Ω] [MulAction Γ₂ Ω]
    [MulAction Γ₁ B] (m : Measure Ω) (ν : Measure B) : Prop :=
  ∀ s : Set (Ω × B × B), MeasurableSet s →
    (∀ (g : Γ₁) (h : Γ₂) (ω : Ω) (b b' : B),
      (g • h • ω, g • b, g • b') ∈ s ↔ (ω, b, b') ∈ s) →
    m.prod (ν.prod ν) s = 0 ∨ m.prod (ν.prod ν) sᶜ = 0

/-- There is a measurable family of probability measures on `C`, indexed by `Ω × B`, that is
equivariant almost everywhere.  This is what amenability of the action of `Γ₁` on `(B, ν)` gives
when `C` is compact. -/
def HasEquivariantFamily (Γ₁ Γ₂ : Type*) [Group Γ₁] [Group Γ₂] [MulAction Γ₁ Ω] [MulAction Γ₂ Ω]
    [MulAction Γ₁ B] [MulAction Γ₂ C] (m : Measure Ω) (ν : Measure B) : Prop :=
  ∃ p : Kernel (Ω × B) C, IsMarkovKernel p ∧
    ∀ (g : Γ₁) (h : Γ₂), ∀ᵐ x ∂m.prod ν, p (g • h • x.1, g • x.2) = (p x).map (h • ·)

/-- No probability measure on `C` is invariant under `Γ₂`. -/
def NoInvariantProbability (Γ₂ C : Type*) [Group Γ₂] [MeasurableSpace C] [MulAction Γ₂ C] : Prop :=
  ∀ μ : Measure C, IsProbabilityMeasure μ → ¬ ∀ h : Γ₂, μ.map (h • ·) = μ

/-- `Γ₂` acts on `C` as on the boundary of the metric space `H`, seen from the side of measures.

* `cen` assigns to every probability measure on `C` without atoms of mass `≥ 1/2` a point of `H`,
  measurably and equivariantly.  Example: the barycentre.  The values at other measures play no
  role.
* `vis` assigns to every point of `H` a probability measure on `C`, measurably and equivariantly.
  Example: the visual measures. -/
def HasCentre (Γ₂ C H : Type*) [Group Γ₂] [MeasurableSpace C] [MulAction Γ₂ C]
    [MeasurableSpace H] [MulAction Γ₂ H] : Prop :=
  ∃ (cen : Measure C → H) (vis : Kernel H C), IsMarkovKernel vis ∧
    (Measurable fun μ : LightAtoms C => cen μ) ∧
    (∀ (h : Γ₂), ∀ μ ∈ LightAtoms C, cen (μ.map (h • ·)) = h • cen μ) ∧
    ∀ (h : Γ₂) (z : H), vis (h • z) = (vis z).map (h • ·)

/-- There is a continuous function `κ ≥ 0` on `C × C` that vanishes exactly on the diagonal and
that every `h` in `Γ₂` multiplies by factors depending on one variable each.  Example: on the unit
sphere, `κ x y = |1 - ⟨x, y⟩|`.  Such a function gives an invariant cross-ratio
`κ x x' * κ y y' / (κ x y * κ x' y')`. -/
def HasGauge (Γ₂ C : Type*) [Group Γ₂] [TopologicalSpace C] [MulAction Γ₂ C] : Prop :=
  ∃ κ : C → C → ℝ, Continuous (fun x : C × C => κ x.1 x.2) ∧ (∀ x y, 0 ≤ κ x y) ∧
    (∀ x y, κ x y = 0 ↔ x = y) ∧
    ∀ h : Γ₂, ∃ j : C → ℝ, (∀ x, 0 < j x) ∧ ∀ x y, κ (h • x) (h • y) = j x * j y * κ x y

/-- **The conclusion.**  There is a measurable `Φ : Ω × B → C` with
`Φ (g • h • ω, g • b) = h • Φ (ω, b)` for almost all `(ω, b)`, and for almost every `ω` the image
of `ν` under `b ↦ Φ (ω, b)` has no atoms. -/
def HasBoundaryMap (Γ₁ Γ₂ : Type*) [Group Γ₁] [Group Γ₂] [MulAction Γ₁ Ω] [MulAction Γ₂ Ω]
    [MulAction Γ₁ B] [MulAction Γ₂ C] (m : Measure Ω) (ν : Measure B) : Prop :=
  ∃ Φ : Ω × B → C, Measurable Φ ∧
    (∀ (g : Γ₁) (h : Γ₂), ∀ᵐ x ∂m.prod ν, Φ (g • h • x.1, g • x.2) = h • Φ x) ∧
    ∀ᵐ ω ∂m, ∀ c, ν {b | Φ (ω, b) = c} = 0

/-
The theorem, proved in `Main.lean`:

theorem exists_boundaryMap {Γ₁ Γ₂ Ω B C H : Type*} [Group Γ₁] [Group Γ₂] [Countable Γ₁]
    [Countable Γ₂] [MeasurableSpace Ω] [MulAction Γ₁ Ω] [MulAction Γ₂ Ω] [SMulCommClass Γ₁ Γ₂ Ω]
    [MeasurableConstSMul Γ₁ Ω] [MeasurableConstSMul Γ₂ Ω]
    [MeasurableSpace B] [MulAction Γ₁ B] [MeasurableConstSMul Γ₁ B]
    [TopologicalSpace C] [PolishSpace C] [MeasurableSpace C] [BorelSpace C]
    [MulAction Γ₂ C] [MeasurableConstSMul Γ₂ C]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [MulAction Γ₂ H] [IsIsometricSMul Γ₂ H]
    {m : Measure Ω} [SFinite m] [SMulInvariantMeasure Γ₁ Ω m] [SMulInvariantMeasure Γ₂ Ω m]
    {ν : Measure B} [IsProbabilityMeasure ν] (hν : ∀ g : Γ₁, ν.map (g • ·) ≪ ν)
    (hm : m ≠ 0) {D : Set Ω} (hD : IsFundamentalDomain Γ₁ D m) (hDfin : m D ≠ ∞)
    (herg : ErgodicOnPairs Γ₁ Γ₂ m ν)
    (hfam : HasEquivariantFamily (C := C) Γ₁ Γ₂ m ν)
    (hinv : NoInvariantProbability Γ₂ C)
    (hcen : HasCentre Γ₂ C H)
    (hκ : HasGauge Γ₂ C) :
    HasBoundaryMap (C := C) Γ₁ Γ₂ m ν
-/

end QuaternionicCayleyMERigidity.Lib.Taut.Boundary
