/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Couplings of a cocompact lattice in a hyperbolic space are given by isometries

U. Bader, A. Furman and R. Sauer, *Integrable measure equivalence and rigidity of hyperbolic
lattices*, arXiv:1006.5193v2 (12 December 2012), Invent. Math. 194 (2013), 313–379. Page 10, on the
isometry groups `SU(n,1)` of the complex hyperbolic spaces ("the former family") and on `Sp(n,1)` and
`F₄₍₋₂₀₎` ("the latter groups"), verbatim:

> The question of measure equivalence rigidity (or L^p-measure equivalence rigidity) for the former
> family remains open, but the latter groups are rigid with regard to L²-measure equivalence.

Page 2, on the groups `Sp(n,1)` and `F₄₍₋₂₀₎`, verbatim:

> it is possible that this L²-integrability assumption can be relaxed or removed altogether.

They report that R. J. Zimmer (Ann. of Math. 112 (1980), Section 6) asked whether rigidity for orbit
equivalence extends to lattices in groups of rank one other than `PSL₂(ℝ)`.

The rigidity in question is called *tautness* there (Definitions 1.3 and 1.7): every coupling of the
group with itself, or every integrable one, has an equivariant measurable map to the isometry group.
The theorems below prove this for the ergodic couplings of a torsion-free cocompact lattice with
itself:

* `complex_integrable`: for `SU(n,1)`, `n ≥ 2`, if the coupling is integrable (the case `p = 1`);
* `quaternionic_integrable`: for `Sp(n,1)`, `n ≥ 2`, if the coupling is integrable;
* `quaternionic_of_propertyT`: for `Sp(n,1)`, `n ≥ 2`, without integrability, if the lattice has
  Kazhdan's property (T);
* `real_integrable`: for `SO(n,1)`, `n ≥ 4`, if the coupling is integrable. This is contained in
  Theorem B of the paper of Bader, Furman and Sauer and is stated here because the proof is the same
  for all three kinds of scalars.

A. Savini announced the complex case in arXiv:2003.05237 (2020) and withdrew that paper in 2022.

## Vocabulary

Couplings are due to M. Gromov; `IsCoupling` is Definition 1.1 of the paper for countable groups,
`IsIntegrable` is Definition 1.6 for `p = 1`, and `IsGivenByIsometries` is the equation of
Definition 1.3. Hyperbolic space is the open unit ball in the space of columns over the real
numbers, the complex numbers or the quaternions, with its usual distance (`hypDist`). Property (T) is
defined as in B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Section 1.1. Measures,
matrices, quaternions and discrete topologies are Mathlib's.

## Scope, mismatches and limitations

* The lattices are cocompact and have no torsion, and they are subgroups of the matrix groups
  `O(n,1)`, `U(n,1)` and `Sp(n,1)`. The paper speaks of the isometry group, and of all its lattices.
* The couplings are ergodic. Definition 1.3 also asks that the map to the isometry group is unique up
  to null sets; uniqueness is not stated here.
* Property (T) is a visible hypothesis of `quaternionic_of_propertyT`. By a theorem of B. Kostant all
  lattices in `Sp(n,1)`, `n ≥ 2`, have it. This is not proved here.
* Over the real numbers the lattice preserves the orientation and the dimension is at least 4. Bader,
  Furman and Sauer need neither condition; they have dimension 3 as well.
* `Sp(1,1)` is left out: its space is the real hyperbolic space of dimension 4 on another scale. The
  group `F₄₍₋₂₀₎` of the Cayley plane is not treated.
* Which other groups have a coupling with such a lattice is not stated here.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and `formalization.yaml` for how it was
  made.
-/

@[expose] public section


set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Matrix Quaternion

namespace HyperbolicLatticeCouplings

universe u

/-! ### Hyperbolic space and its group

`K` is `ℝ`, `ℂ` or `ℍ` in the theorems. Scalars act on columns from the right, matrices from the
left. -/

section Space

/-- Columns of length `n` over `K`, with the Euclidean norm. -/
abbrev Vec (K : Type*) [NormedDivisionRing K] (n : ℕ) : Type _ := EuclideanSpace K (Fin n)

/-- Hyperbolic space of dimension `n` over `K`, as a set: the open unit ball. -/
abbrev hypSpace (K : Type*) [NormedDivisionRing K] (n : ℕ) : Set (Vec K n) := Metric.ball 0 1

variable {K : Type*} [NormedDivisionRing K] {n : ℕ}

/-- The column `(1, x)` of length `n + 1`. A point `x` of the ball stands for the line through it. -/
def column (x : Vec K n) : Fin (n + 1) → K := Fin.cons (α := fun _ => K) 1 fun i => x i

variable [StarRing K]

/-- The hyperbolic form `X₀* Y₀ - X₁* Y₁ - ... - Xₙ* Yₙ`, where `*` is the conjugation of `K`. -/
def form (X Y : Fin (n + 1) → K) : K :=
  star (X 0) * Y 0 - ∑ i : Fin n, star (X i.succ) * Y i.succ

/-- The hyperbolic distance of two points `x`, `y` of the ball. Its hyperbolic cosine is
`|1 - ∑ xᵢ* yᵢ| / (√(1 - |x|²) √(1 - |y|²))`; the numerator is the form of `(1, x)` and `(1, y)`. -/
noncomputable def hypDist (x y : Vec K n) : ℝ :=
  Real.arcosh (‖form (column x) (column y)‖ / (√(1 - ‖x‖ ^ 2) * √(1 - ‖y‖ ^ 2)))

variable (K n) in
/-- The group `O(n,1)`, `U(n,1)` or `Sp(n,1)`: the invertible matrices over `K` with `n + 1` rows that
preserve the hyperbolic form. -/
def hypGroup : Subgroup (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ where
  carrier := {g | ∀ X Y : Fin (n + 1) → K, form (g.1 *ᵥ X) (g.1 *ᵥ Y) = form X Y}
  one_mem' := by
    change ∀ X Y : Fin (n + 1) → K,
      form ((1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ).1 *ᵥ X)
        ((1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ).1 *ᵥ Y) = form X Y
    intro X Y
    rw [Units.val_one, Matrix.one_mulVec, Matrix.one_mulVec]
  mul_mem' := by
    intro g h hg hh
    have hg' : ∀ X Y : Fin (n + 1) → K, form (g.1 *ᵥ X) (g.1 *ᵥ Y) = form X Y := hg
    have hh' : ∀ X Y : Fin (n + 1) → K, form (h.1 *ᵥ X) (h.1 *ᵥ Y) = form X Y := hh
    change ∀ X Y : Fin (n + 1) → K, form ((g * h).1 *ᵥ X) ((g * h).1 *ᵥ Y) = form X Y
    intro X Y
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg', hh']
  inv_mem' := by
    intro g hg
    have hg' : ∀ X Y : Fin (n + 1) → K, form (g.1 *ᵥ X) (g.1 *ᵥ Y) = form X Y := hg
    change ∀ X Y : Fin (n + 1) → K, form (g⁻¹.1 *ᵥ X) (g⁻¹.1 *ᵥ Y) = form X Y
    intro X Y
    rw [← hg' (g⁻¹.1 *ᵥ X) (g⁻¹.1 *ᵥ Y), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Units.mul_inv, Matrix.one_mulVec, Matrix.one_mulVec]

/-- The action of the group on the ball: `act g x` is the point `y` for which `(1, y)` spans the same
line as `g (1, x)`. The entries of `g (1, x)` below the top one are divided by the top one. -/
noncomputable def act (g : hypGroup K n) (x : Vec K n) : Vec K n :=
  WithLp.toLp 2 fun i : Fin n => (g.1.1 *ᵥ column x) i.succ * ((g.1.1 *ᵥ column x) 0)⁻¹

/-- `T` maps hyperbolic space isometrically onto itself. Its values outside the ball don't matter. -/
def IsHypIsometry (T : Vec K n → Vec K n) : Prop :=
  Set.BijOn T (hypSpace K n) (hypSpace K n) ∧
    ∀ x ∈ hypSpace K n, ∀ y ∈ hypSpace K n, hypDist (T x) (T y) = hypDist x y

/-- `Γ` is a torsion-free cocompact lattice: it is discrete, has no element of finite order except
`1`, and the translates of some compact subset of hyperbolic space cover the space. -/
structure IsUniformLattice (Γ : Subgroup (hypGroup K n)) : Prop where
  discrete : DiscreteTopology Γ
  torsionFree : ∀ g ∈ Γ, IsOfFinOrder g → g = 1
  cocompact : ∃ C : Set (Vec K n), IsCompact C ∧ C ⊆ hypSpace K n ∧
    ∀ y ∈ hypSpace K n, ∃ g ∈ Γ, act g y ∈ C

/-- For the real numbers: the elements of `Γ` preserve the orientation of hyperbolic space, that is,
they act on the ball with positive Jacobian. -/
def PreservesOrientation (Γ : Subgroup (hypGroup ℝ n)) : Prop :=
  ∀ g ∈ Γ, ∀ x ∈ hypSpace ℝ n, 0 < (fderiv ℝ (act g) x).det

end Space

/-! ### Couplings -/

section Couplings

variable (A B : Type*) [Group A] [Group B] {Ω : Type*} [MeasurableSpace Ω] [MulAction (A × B) Ω]

/-- `Y` is a fundamental domain of finite measure for the group `A`: almost every point is moved into
`Y` by exactly one element of `A`. -/
structure IsLeftDomain (m : Measure Ω) (Y : Set Ω) : Prop where
  measurableSet : MeasurableSet Y
  measure_ne_top : m Y ≠ ∞
  existsUnique : ∀ᵐ ω ∂m, ∃! a : A, (a, (1 : B)) • ω ∈ Y

/-- `X` is a fundamental domain of finite measure for the group `B`: almost every point is moved into
`X` by exactly one element of `B`. -/
structure IsRightDomain (m : Measure Ω) (X : Set Ω) : Prop where
  measurableSet : MeasurableSet X
  measure_ne_top : m X ≠ ∞
  existsUnique : ∀ᵐ ω ∂m, ∃! b : B, ((1 : A), b) • ω ∈ X

/-- `(Ω, m)` is a *coupling* of `A` and `B`: the two groups act on it, commuting with each other and
preserving the measure `m`, which is not zero, and each has a fundamental domain of finite measure. -/
structure IsCoupling (m : Measure Ω) : Prop where
  measurePreserving : ∀ g : A × B, MeasurePreserving (fun ω : Ω => g • ω) m m
  ne_zero : m ≠ 0
  left : ∃ Y : Set Ω, IsLeftDomain A B m Y
  right : ∃ X : Set Ω, IsRightDomain A B m X

/-- The coupling is *ergodic*: every invariant measurable set or its complement has measure zero. -/
def IsErgodic (m : Measure Ω) : Prop :=
  ∀ E : Set Ω, MeasurableSet E → (∀ (g : A × B) (ω : Ω), g • ω ∈ E ↔ ω ∈ E) → m E = 0 ∨ m Eᶜ = 0

/-- The word length of `g`: the least length of a list of elements of `S` with product `g`. -/
noncomputable def wordLength {G : Type*} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {k : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod = g ∧ l.length = k}

/-- The finite set `S` generates the group and contains the inverses of its elements. -/
def IsSymmetricGenerating {G : Type*} [Group G] (S : Finset G) : Prop :=
  (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤

/-- The cocycle `A × X → B` is integrable for some fundamental domain `X` of `B`. For `a` in `A` and
almost every `ω` in `X` there is exactly one element `c a ω` of `B` that brings `a ω` back into `X`; its
word length is an integrable function on `X`, for every `a`. -/
def IsRightIntegrable (m : Measure Ω) : Prop :=
  ∃ (S : Finset B) (X : Set Ω) (c : A → Ω → B), IsSymmetricGenerating S ∧ IsRightDomain A B m X ∧
    ∀ a : A, (∀ᵐ ω ∂m.restrict X, (a, c a ω) • ω ∈ X) ∧
      ∫⁻ ω in X, (wordLength S (c a ω) : ℝ≥0∞) ∂m ≠ ∞

/-- The same with the two groups exchanged: the cocycle `B × Y → A` is integrable for some fundamental
domain `Y` of `A`. -/
def IsLeftIntegrable (m : Measure Ω) : Prop :=
  ∃ (S : Finset A) (Y : Set Ω) (c : B → Ω → A), IsSymmetricGenerating S ∧ IsLeftDomain A B m Y ∧
    ∀ b : B, (∀ᵐ ω ∂m.restrict Y, (c b ω, b) • ω ∈ Y) ∧
      ∫⁻ ω in Y, (wordLength S (c b ω) : ℝ≥0∞) ∂m ≠ ∞

/-- The coupling is *integrable*: both cocycles are, each for a suitable fundamental domain. -/
def IsIntegrable (m : Measure Ω) : Prop := IsRightIntegrable A B m ∧ IsLeftIntegrable A B m

end Couplings

/-- The coupling `(Ω, m)` of `Γ` with itself is *given by isometries*: there is a measurable family of
isometries `Φ ω` of hyperbolic space with `Φ ((g, h) ω) = g ∘ Φ ω ∘ h⁻¹` for all `g`, `h` in `Γ` and
almost every `ω`. Measurable means that `ω ↦ Φ ω y` is a Borel function for every point `y`. -/
def IsGivenByIsometries {K : Type*} [NormedDivisionRing K] [StarRing K] {n : ℕ}
    (Γ : Subgroup (hypGroup K n)) {Ω : Type*} [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω]
    (m : Measure Ω) : Prop :=
  ∃ Φ : Ω → Vec K n → Vec K n,
    (∀ ω, IsHypIsometry (Φ ω)) ∧
    (∀ y ∈ hypSpace K n, ∀ U : Set (Vec K n), IsOpen U → MeasurableSet {ω | Φ ω y ∈ U}) ∧
    ∀ g h : Γ, ∀ᵐ ω ∂m, ∀ y ∈ hypSpace K n, Φ ((g, h) • ω) (act h.1 y) = act g.1 (Φ ω y)

/-! ### Property (T) -/

/-- A Kazhdan pair `(Q, ε)` for a discrete group `G`: `ε > 0`, and every unitary representation of `G`
on a complex Hilbert space that has a unit vector moved by less than `ε` by each element of the finite
set `Q` has a nonzero invariant vector. -/
def IsKazhdanPair (G : Type) [Group G] (Q : Finset G) (ε : ℝ) : Prop :=
  0 < ε ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E],
      ∀ ρ : G →* (E ≃ₗᵢ[ℂ] E), ∀ x : E, ‖x‖ = 1 → (∀ q ∈ Q, ‖ρ q x - x‖ < ε) →
        ∃ y : E, y ≠ 0 ∧ ∀ g : G, ρ g y = y

/-- Kazhdan's property (T) for a discrete group: there is a Kazhdan pair. -/
def HasPropertyT (G : Type) [Group G] : Prop := ∃ (Q : Finset G) (ε : ℝ), IsKazhdanPair G Q ε


/-- **Complex hyperbolic spaces.** Let `n ≥ 2` and let `Γ` be a torsion-free cocompact lattice in
`U(n,1)`. Every integrable ergodic coupling of `Γ` with itself is given by isometries. -/
def complex_integrable_statement : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (Γ : Subgroup (hypGroup ℂ n))
    (hΓ : IsUniformLattice Γ) {Ω : Type u} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MulAction (Γ × Γ) Ω] (m : Measure Ω) (hm : IsCoupling Γ Γ m) (he : IsErgodic Γ Γ m)
    (hi : IsIntegrable Γ Γ m),
    IsGivenByIsometries Γ m

/-- **Quaternionic hyperbolic spaces.** Let `n ≥ 2` and let `Γ` be a torsion-free cocompact lattice in
`Sp(n,1)`. Every integrable ergodic coupling of `Γ` with itself is given by isometries. -/
def quaternionic_integrable_statement : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (Γ : Subgroup (hypGroup ℍ n))
    (hΓ : IsUniformLattice Γ) {Ω : Type u} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MulAction (Γ × Γ) Ω] (m : Measure Ω) (hm : IsCoupling Γ Γ m) (he : IsErgodic Γ Γ m)
    (hi : IsIntegrable Γ Γ m),
    IsGivenByIsometries Γ m

/-- **Quaternionic hyperbolic spaces, without integrability.** Let `n ≥ 2` and let `Γ` be a torsion-free
cocompact lattice in `Sp(n,1)` that has Kazhdan's property (T). Every ergodic coupling of `Γ` with
itself is given by isometries. -/
def quaternionic_of_propertyT_statement : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (Γ : Subgroup (hypGroup ℍ n))
    (hΓ : IsUniformLattice Γ) (hT : HasPropertyT Γ) {Ω : Type u} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω) (hm : IsCoupling Γ Γ m)
    (he : IsErgodic Γ Γ m),
    IsGivenByIsometries Γ m

/-- **Real hyperbolic spaces** (contained in Theorem B of Bader, Furman and Sauer). Let `n ≥ 4` and let
`Γ` be a torsion-free cocompact lattice in `O(n,1)` that preserves the orientation. Every integrable
ergodic coupling of `Γ` with itself is given by isometries. -/
def real_integrable_statement : Prop :=
  ∀ {n : ℕ} (hn : 4 ≤ n) (Γ : Subgroup (hypGroup ℝ n))
    (hΓ : IsUniformLattice Γ) (ho : PreservesOrientation Γ) {Ω : Type u} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω) (hm : IsCoupling Γ Γ m)
    (he : IsErgodic Γ Γ m) (hi : IsIntegrable Γ Γ m),
    IsGivenByIsometries Γ m

end HyperbolicLatticeCouplings
