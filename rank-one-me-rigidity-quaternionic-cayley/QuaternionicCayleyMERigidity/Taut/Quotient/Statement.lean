/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The degree of a measurable equivariant family of maps: definitions and statement

A countable group `G` acts on a measure space `(Ω, m)`, on a space `(H₁, μ₁)` (the source) and on a
space `(H₂, μ₂)` (the target), always preserving the measure. A family of maps `Q ω : H₁ → H₂` is
equivariant if `Q (g ω) (g y) = g (Q ω y)`. An integral over a quotient of `Ω × H₁` or `Ω × H₂` is an
integral over a fundamental domain `F₁` or `F₂`; it does not depend on the choice.

For a coupling `Ω` of two lattices `Γ₁` and `Γ₂` in the isometry group of a hyperbolic space `H` the
group is `G = Γ₁ × Γ₂`, and it acts on `H` through its first or through its second factor
(`Through`). So one theorem covers the maps from the first side to the second, from the second
to the first, and from one side to itself.

The theorem is `EquivariantFamily.exists_degree` in `QuaternionicCayleyMERigidity.Lib.Taut.Quotient.Degree`:
if the Jacobian `J` and the minors `M` of the family are integrable over the quotient, and
`G` is ergodic on `Ω`, then there is one integer `d` such that for almost every `ω` almost every
point of `H₂` has `d` preimages under `Q ω`, counted with signs; and the integral of
`J · q(ω, Q ω y)` over the first quotient is `d` times the integral of `q` over the second one.

No geometry is used here. It enters in three places: the area formula (`AreaFormula`), Stokes'
theorem for the forms pulled back by a single map `Q ω` (the field `stokes`), and the fact that a
function whose integral against every exact form is zero is constant (the field `const`).
The idea to look at natural maps of couplings and at the integrability of their minors is due to
A. Savini, after G. Besson, G. Courtois, S. Gallot, and S. Kim and I. Kim.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Quotient

/-- The space `H` with the action of `G` through a homomorphism `φ : G →* Γ`, if `Γ` acts on `H`. -/
def Through {G Γ : Type*} [Group G] [Group Γ] (_ : G →* Γ) (H : Type*) : Type _ := H

section Maps

variable {H₁ H₂ : Type*} [MeasurableSpace H₁] [MeasurableSpace H₂]

/-- The area formula with signs for one map `Q` with Jacobian `J`. In the application `D z` is the
number of the points `y` with `Q y = z`, counted with the sign of `J y`. The first field says that sets
of measure zero in the target do not matter where `J` is not zero. -/
structure AreaFormula (μ₁ : Measure H₁) (μ₂ : Measure H₂) (Q : H₁ → H₂) (J : H₁ → ℝ)
    (D : H₂ → ℤ) : Prop where
  null : ∀ S : Set H₂, MeasurableSet S → μ₂ S = 0 → ∫⁻ y in Q ⁻¹' S, ‖J y‖ₑ ∂μ₁ = 0
  signed : ∀ g : H₂ → ℝ, Measurable g → Integrable (fun y => J y * g (Q y)) μ₁ →
    Integrable (fun z => (D z : ℝ) * g z) μ₂ ∧
      ∫ y, J y * g (Q y) ∂μ₁ = ∫ z, (D z : ℝ) * g z ∂μ₂

/-- Test functions on the target. For a manifold `K j` is a sequence of compact sets that cover it,
and `tests` are the functions `φ` for which `φ · vol` is the exterior derivative of a smooth form with
compact support. The last field says that these functions recognise the constants. -/
structure TestSystem (μ : Measure H₂) where
  /-- sets of finite measure that cover the space -/
  K : ℕ → Set H₂
  measurableSet_K : ∀ j, MeasurableSet (K j)
  measure_K_ne_top : ∀ j, μ (K j) ≠ ∞
  iUnion_K : ⋃ j, K j = univ
  /-- the test functions -/
  tests : Set (H₂ → ℝ)
  measurable_of_mem : ∀ φ ∈ tests, Measurable φ
  bounded_of_mem : ∀ φ ∈ tests, ∃ C : ℝ, ∀ z, |φ z| ≤ C
  support_of_mem : ∀ φ ∈ tests, ∃ j, ∀ z, z ∉ K j → φ z = 0
  const : ∀ D : H₂ → ℝ, (∀ j, IntegrableOn D (K j) μ) → (∀ φ ∈ tests, ∫ z, D z * φ z ∂μ = 0) →
    ∃ c : ℝ, ∀ᵐ z ∂μ, D z = c

end Maps

section Families

variable (G : Type*) {Ω H₁ H₂ : Type*} [Group G]
  [MeasurableSpace Ω] [MeasurableSpace H₁] [MeasurableSpace H₂]
  [MulAction G Ω] [MulAction G H₁] [MulAction G H₂]

/-- `Ω` is covered by sets `A i` such that, for almost every `ω` and for every `z`, only a bounded
number of elements of `G` move `(ω, z)` into `A i × K j`. For a coupling of two lattices one takes
for `A i` the translates of a fundamental domain in `Ω` of the factor that acts trivially on the
target; then the number is at most the number of the `h` with `h K j ∩ K j ≠ ∅`. -/
def BoundedMultiplicity (m : Measure Ω) (K : ℕ → Set H₂) : Prop :=
  ∃ A : ℕ → Set Ω, (∀ i, MeasurableSet (A i)) ∧ (∀ᵐ ω ∂m, ∃ i, ω ∈ A i) ∧
    ∀ i j, ∃ C : ℕ, ∀ᵐ ω ∂m, ∀ z : H₂, {g : G | g • ω ∈ A i ∧ g • z ∈ K j}.encard ≤ C

/-- An equivariant family of maps `Q ω : H₁ → H₂` with Jacobian `J ω` and with a bound `M ω` for the
minors of one order less, both integrable over a fundamental domain `F₁` in `Ω × H₁`. The number of
preimages of `z` under `Q ω`, counted with signs, is `D ω z`.

The field `stokes` is a statement about single maps. In a hyperbolic space it is Stokes' theorem
for the form `θ = (Q ω)^* ξ` with `dξ = φ · vol`, where `θ` and `dθ` are integrable over the whole
space: then the integral of `dθ` is zero. -/
structure EquivariantFamily (m : Measure Ω) (μ₁ : Measure H₁) (μ₂ : Measure H₂)
    (F₁ : Set (Ω × H₁)) (T : TestSystem μ₂) (Q : Ω → H₁ → H₂) (J M : Ω → H₁ → ℝ)
    (D : Ω → H₂ → ℤ) : Prop where
  measurable_map : Measurable (uncurry Q)
  measurable_jac : Measurable (uncurry J)
  measurable_minor : Measurable (uncurry M)
  map_smul : ∀ g : G, ∀ᵐ x ∂m.prod μ₁, Q (g • x.1) (g • x.2) = g • Q x.1 x.2
  jac_smul : ∀ g : G, ∀ᵐ x ∂m.prod μ₁, J (g • x.1) (g • x.2) = J x.1 x.2
  minor_smul : ∀ g : G, ∀ᵐ x ∂m.prod μ₁, M (g • x.1) (g • x.2) = M x.1 x.2
  integrable_jac : IntegrableOn (uncurry J) F₁ (m.prod μ₁)
  integrable_minor : IntegrableOn (uncurry M) F₁ (m.prod μ₁)
  area : ∀ᵐ ω ∂m, AreaFormula μ₁ μ₂ (Q ω) (J ω) (D ω)
  stokes : ∀ᵐ ω ∂m, (∀ j, IntegrableOn (J ω) (Q ω ⁻¹' T.K j) μ₁) →
    (∀ j, IntegrableOn (M ω) (Q ω ⁻¹' T.K j) μ₁) →
      ∀ φ ∈ T.tests, ∫ y, J ω y * φ (Q ω y) ∂μ₁ = 0

/-- **The conclusion.** One integer `d` is the number of preimages, counted with signs, for almost
all maps of the family and almost all points, and it compares the integrals over the two
quotients. -/
def IsDegree (m : Measure Ω) (μ₁ : Measure H₁) (μ₂ : Measure H₂) (F₁ : Set (Ω × H₁))
    (F₂ : Set (Ω × H₂)) (Q : Ω → H₁ → H₂) (J : Ω → H₁ → ℝ) (D : Ω → H₂ → ℤ)
    (d : ℤ) : Prop :=
  (∀ᵐ ω ∂m, ∀ᵐ z ∂μ₂, D ω z = d) ∧
    ∀ q : Ω × H₂ → ℝ, Measurable q → (∃ C : ℝ, ∀ x, |q x| ≤ C) →
      (∀ g : G, ∀ᵐ x ∂m.prod μ₂, q (g • x) = q x) →
        ∫ x in F₁, J x.1 x.2 * q (x.1, Q x.1 x.2) ∂m.prod μ₁ = d * ∫ x in F₂, q x ∂m.prod μ₂

end Families

/-
The theorem, proved in `Degree.lean`:

theorem EquivariantFamily.exists_degree {G Ω H₁ H₂ : Type*} [Group G] [Countable G]
    [MeasurableSpace Ω] [MeasurableSpace H₁] [MeasurableSpace H₂]
    [MulAction G Ω] [MulAction G H₁] [MulAction G H₂]
    [MeasurableConstSMul G Ω] [MeasurableConstSMul G H₁] [MeasurableConstSMul G H₂]
    {m : Measure Ω} {μ₁ : Measure H₁} {μ₂ : Measure H₂} [SFinite m] [SFinite μ₁] [SFinite μ₂]
    [ErgodicSMul G Ω m] [SMulInvariantMeasure G H₁ μ₁] [SMulInvariantMeasure G H₂ μ₂]
    {F₁ : Set (Ω × H₁)} {F₂ : Set (Ω × H₂)} (hF₁ : IsFundamentalDomain G F₁ (m.prod μ₁))
    (hF₂ : IsFundamentalDomain G F₂ (m.prod μ₂)) (hF₂' : m.prod μ₂ F₂ ≠ ∞)
    {T : TestSystem μ₂} {Q : Ω → H₁ → H₂} {J M : Ω → H₁ → ℝ} {D : Ω → H₂ → ℤ}
    (h : EquivariantFamily G m μ₁ μ₂ F₁ T Q J M D) (hK : BoundedMultiplicity G m T.K) :
    ∃ d : ℤ, IsDegree G m μ₁ μ₂ F₁ F₂ Q J D d
-/

end QuaternionicCayleyMERigidity.Lib.Taut.Quotient
