/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Algebra.HyperbolicGroup
public import QuaternionicCayleyMERigidity.Kazhdan.Kazhdan
public import QuaternionicCayleyMERigidity.Taut.Deform.Theorem
public import QuaternionicCayleyMERigidity.Taut.Frame.AllGroups
public import QuaternionicCayleyMERigidity.Taut.Frame.Coupling
public import QuaternionicCayleyMERigidity.Taut.Frame.PlaneOrientation
public import QuaternionicCayleyMERigidity.Taut.Frame.Sides
public import QuaternionicCayleyMERigidity.Taut.Frame.Two
public import QuaternionicCayleyMERigidity.Taut.Lattice.Action
public import QuaternionicCayleyMERigidity.Taut.Plane.Action

/-!
# Rigidity of couplings of cocompact lattices of the Cayley hyperbolic plane: statements and assembly

`cayleyPlane` is the Cayley hyperbolic plane in one chart, all of the Euclidean space `Tangent` of
dimension 16. `IsPlaneLattice Γ` says that the group `Γ` acts on it by isometries, freely, properly and
with compact quotient; `Γ` is any group with such an action. The isometry group of the plane is not
built in this file; it is `CayleyIsom` in `PlaneAllGroups`. That it is `F₄(-20)` is not in Lean. The
proofs need that `Γ` preserves the orientation. Every isometry of the plane does (`det_fderiv_pos`).

* `PlaneTheoremOne`: every integrable ergodic coupling of `Γ` with itself is given by isometries.
* `PlaneTheoremTwo`: the same without integrability, if `Γ` has Kazhdan's property (T). Every such `Γ`
  has it, by a theorem of B. Kostant. Here it is a hypothesis; it is proved in
  `Taut/Kazhdan/PlaneMain`.

Between the pieces there are four statements, each about the plane alone: `PlaneBoundaryStatement`,
`PlaneDegreeStatement`, `PlaneIntegrableStatement` and `PlaneHyperbolicStatement`. The first three
give `PlaneTheoremOne` (`planeTheoremOne_of_pieces`), and all four, with the theorem on hyperbolic
groups with property (T), give `PlaneTheoremTwo` (`planeTheoremTwo_of_pieces`). None of the four is
proved in this file.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane

open Deform Cayley.Octo

universe u v

variable [MeasurableSpace Tangent] [BorelSpace Tangent]

/-- `Γ` acts on the Cayley hyperbolic plane by isometries, freely, properly and with compact quotient;
that is, `Γ` is a torsion-free cocompact lattice of the plane. -/
structure IsPlaneLattice (Γ : Type*) [Group Γ] [MulAction Γ Tangent] : Prop where
  dist_eq : ∀ (g : Γ) (y z : Tangent), cayleyPlane.dist (g • y) (g • z) = cayleyPlane.dist y z
  uniform : IsUniformAction Γ Tangent

/-- A lattice of the plane preserves the orientation, as every isometry of the plane does. -/
theorem IsPlaneLattice.orientation {Γ : Type*} [Group Γ] [MulAction Γ Tangent]
    (hΓ : IsPlaneLattice Γ) (g : Γ) (y : Tangent) :
    0 < (fderiv ℝ (fun y : Tangent => g • y) y).det :=
  det_fderiv_pos (hΓ.dist_eq g) y

/-- `D` is a fundamental domain for `Γ` inside a compact set. -/
structure IsPlaneDomain (Γ : Type*) [Group Γ] [MulAction Γ Tangent] (D : Set Tangent) : Prop where
  measurableSet : MeasurableSet D
  isCompact_closure : IsCompact (closure D)
  existsUnique : ∀ y, ∃! g : Γ, g • y ∈ D

/-- The coupling is given by isometries of the plane: there is a measurable family `Θ ω` of
isometries of the plane onto itself with `Θ ((g, h) ω) = h ∘ Θ ω ∘ g⁻¹` for almost every `ω`. -/
def IsGivenByPlaneIsometries (Γ : Type*) [Group Γ] [MulAction Γ Tangent] {Ω : Type*}
    [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω) : Prop :=
  ∃ Θ : Ω → Tangent → Tangent, (∀ y, Measurable fun ω => Θ ω y) ∧
    (∀ ω, Function.Bijective (Θ ω) ∧
      ∀ y z, cayleyPlane.dist (Θ ω y) (Θ ω z) = cayleyPlane.dist y z) ∧
    ∀ g h : Γ, ∀ᵐ ω ∂m, ∀ y, Θ ((g, h) • ω) (g • y) = h • Θ ω y

/-- **Theorem 1 for the Cayley hyperbolic plane.** Every integrable ergodic coupling with itself of a
torsion-free cocompact lattice is given by isometries of the plane. -/
def PlaneTheoremOne : Prop :=
  ∀ (Γ : Type u) [Group Γ] [MulAction Γ Tangent], IsPlaneLattice Γ →
  ∀ (Ω : Type v) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω),
    IsCoupling Γ Γ m → IsErgodic Γ Γ m → IsIntegrable Γ Γ m → IsGivenByPlaneIsometries Γ m

/-- **Theorem 2 for the Cayley hyperbolic plane.** Every ergodic coupling with itself of a torsion-free
cocompact lattice with property (T) is given by isometries of the plane. -/
def PlaneTheoremTwo : Prop :=
  ∀ (Γ : Type u) [Group Γ] [MulAction Γ Tangent], IsPlaneLattice Γ → HasKazhdanPropertyT.{u, u} Γ →
  ∀ (Ω : Type v) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω),
    IsCoupling Γ Γ m → IsErgodic Γ Γ m → IsGivenByPlaneIsometries Γ m

/-! ### The statements between the pieces -/

/-- Lemma 1 for the plane: an ergodic coupling has an equivariant measurable family of boundary maps,
without atoms, in both directions. The boundary is the unit sphere of `Tangent`. -/
def PlaneBoundaryStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [MulAction Γ Tangent] (hΓ : IsPlaneLattice Γ),
  ∀ (Ω : Type v) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω),
    IsCoupling Γ Γ m → IsErgodic Γ Γ m → ∀ i : Bool,
    letI := Model.boundaryAction (M := cayleyModel) hΓ.dist_eq
    ∃ Φ : Ω × Bary.Boundary Tangent → Bary.Boundary Tangent, Measurable Φ ∧
      (∀ γ : Γ × Γ, ∀ᵐ ω ∂m, ∀ᵐ b ∂cayleyPlane.ν 0,
        Φ (γ • ω, side i γ • b) = side (!i) γ • Φ (ω, b)) ∧
      ∀ᵐ ω ∂m, ∀ c, cayleyPlane.ν 0 {b | Φ (ω, b) = c} = 0

/-- Lemma 4 for the plane: an equivariant family of maps whose minors of order 15 and 16 are integrable
has a degree. -/
def PlaneDegreeStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [MulAction Γ Tangent], IsPlaneLattice Γ →
  ∀ (Ω : Type v) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω),
    IsCoupling Γ Γ m → IsErgodic Γ Γ m →
  ∀ (X : Bool → Set Ω) (D : Set Tangent), (∀ i, IsSideDomain (Γ := Γ) m i (X i)) →
    IsPlaneDomain Γ D →
  ∀ (i j : Bool) (Q : Ω → Tangent → Tangent), (Measurable fun p : Ω × Tangent => Q p.1 p.2) →
    (∀ᵐ ω ∂m, LocallyLipschitz (Q ω)) → Equivariant (Γ := Γ) m i j Q →
    (∀ k, k = Module.finrank ℝ Tangent - 1 ∨ k = Module.finrank ℝ Tangent →
      Integrable (fun p : Ω × Tangent => minorNorm k (frameDeriv cayleyPlane.L (Q p.1) p.2))
        ((m.prod cayleyPlane.vol).restrict (X i ×ˢ D))) →
    ∃ d : ℤ, HasDegree ((m.prod cayleyPlane.vol).restrict (X i ×ˢ D))
      ((m.prod cayleyPlane.vol).restrict (X j ×ˢ D)) (Invariant (Γ := Γ) m j)
      (fun p => (frameDeriv cayleyPlane.L (Q p.1) p.2).det) Q d

/-- Lemma 5 for the plane: an integrable coupling has an equivariant family of smooth maps with
integrable minors, in both directions. -/
def PlaneIntegrableStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [MulAction Γ Tangent], IsPlaneLattice Γ →
  ∀ (Ω : Type v) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω),
    IsCoupling Γ Γ m → IsIntegrable Γ Γ m →
  ∀ (i : Bool) (D : Set Tangent), IsPlaneDomain Γ D →
    ∃ X : Set Ω, IsSideDomain (Γ := Γ) m i X ∧ ∃ S : Ω → Tangent → Tangent,
      (Measurable fun p : Ω × Tangent => S p.1 p.2) ∧
      (∀ ω, ContDiff ℝ 1 (S ω)) ∧ Equivariant (Γ := Γ) m i (!i) S ∧
      ∀ j ≤ Module.finrank ℝ Tangent,
        Integrable (fun p : Ω × Tangent => minorNorm j (frameDeriv cayleyPlane.L (S p.1) p.2))
          ((m.prod cayleyPlane.vol).restrict (X ×ˢ D))

/-- A torsion-free cocompact lattice of the plane is a hyperbolic group. -/
def PlaneHyperbolicStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [MulAction Γ Tangent], IsPlaneLattice Γ → Hyperbolic.IsHyperbolicGroup Γ

/-! ### The assembly -/

/-- A torsion-free cocompact lattice has a fundamental domain inside a compact set. -/
theorem IsPlaneLattice.exists_isPlaneDomain {Γ : Type*} [Group Γ] [MulAction Γ Tangent]
    (hΓ : IsPlaneLattice Γ) : ∃ D : Set Tangent, IsPlaneDomain Γ D := by
  haveI : ProperSpace Tangent := FiniteDimensional.proper ℝ Tangent
  obtain ⟨F, hF, hFc, hFu⟩ := fundamentalDomainOfUniform Γ Tangent hΓ.uniform
  exact ⟨F, hF, hFc, hFu⟩

/-- The volume of a set inside a compact set is finite. -/
theorem vol_cayleyPlane_ne_top {D : Set Tangent} (hD : IsCompact (closure D)) :
    cayleyPlane.vol D ≠ ∞ := by
  have h1 : Continuous fun y => (cayleyPlane.L y : Tangent →L[ℝ] Tangent).det :=
    ContinuousLinearMap.continuous_det.comp cayleyPlane.L_cont
  haveI : IsLocallyFiniteMeasure cayleyPlane.vol := IsLocallyFiniteMeasure.withDensity_ofReal h1
  exact ((measure_mono subset_closure).trans_lt hD.measure_lt_top).ne

/-- **Theorem 1 for the plane from the statements on the plane.** -/
theorem planeTheoremOne_of_pieces (hboundary : PlaneBoundaryStatement.{u, v})
    (hdegree : PlaneDegreeStatement.{u, v}) (hintegrable : PlaneIntegrableStatement.{u, v}) :
    PlaneTheoremOne.{u, v} := by
  intro Γ _ _ hΓ Ω _ _ _ m hc he hi
  letI := Model.boundaryAction (M := cayleyModel) hΓ.dist_eq
  haveI : ProperSpace Tangent := FiniteDimensional.proper ℝ Tangent
  haveI : Countable Γ := countable_of_isUniformAction hΓ.uniform
  haveI : SigmaFinite m := hc.sigmaFinite
  obtain ⟨D, hD⟩ := hΓ.exists_isPlaneDomain
  choose Φ hΦm hΦe hΦa using hboundary Γ hΓ Ω m hc he
  choose X hX S hSm hSc hSe hSi using fun i => hintegrable Γ hΓ Ω m hc hi i D hD
  have hN : 4 ≤ Module.finrank ℝ Tangent := by
    rw [finrank_tangent]
    norm_num
  obtain ⟨Θ, hΘm, hΘ, hΘe⟩ := exists_equivariant_isometries cayleyBarycentre hN
    (cayley_isometricAction hΓ.dist_eq hΓ.orientation) hc.ne_zero hc.measurePreserving (X := X)
    (fun i => (hX i).measurableSet) (fun i => (hX i).measure_ne_top)
    (fun i => (hX i).existsUnique.mono fun ω hω => hω.exists) hD.measurableSet
    (vol_cayleyPlane_ne_top hD.isCompact_closure) (ae_of_all _ fun y => (hD.existsUnique y).exists)
    hΦm hΦe hΦa hSm hSc hSe hSi
    (fun i j Q hQ hQc hQe hQi => hdegree Γ hΓ Ω m hc he X D hX hD i j Q hQ
      (ae_of_all _ fun ω => (hQc ω).locallyLipschitz) hQe hQi)
  exact ⟨Θ, hΘm, hΘ, fun g h => hΘe (g, h)⟩

/-- **Theorem 2 for the plane from Theorem 1**, the statement on hyperbolic groups with property (T) and
the hyperbolicity of the lattice. -/
theorem planeTheoremTwo_of_pieces (h1 : PlaneTheoremOne.{u, v})
    (hh : PlaneHyperbolicStatement.{u}) (hk : KazhdanStatement.{u, v}) : PlaneTheoremTwo.{u, v} :=
  fun Γ _ _ hΓ hT Ω _ _ _ m hc he => h1 Γ hΓ Ω m hc he (hk Γ hT (hh Γ hΓ) Ω m hc he)

end QuaternionicCayleyMERigidity.Lib.Taut.Plane
