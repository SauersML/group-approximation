/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Measure equivalence rigidity in real and complex hyperbolic spaces, without integrability

U. Bader, A. Furman and R. Sauer, *Integrable measure equivalence and rigidity of hyperbolic
lattices*, arXiv:1006.5193, Invent. Math. 194 (2013), 313-379, proved rigidity of lattices in the
isometry groups of real hyperbolic spaces under an integrability assumption on the coupling, and
left the complex hyperbolic spaces open (page 10). R. J. Zimmer (Ann. of Math. 112 (1980),
Section 6) had asked whether rigidity for orbit equivalence extends to lattices in groups of rank
one.

The statements: in the isometry group of real hyperbolic space of even dimension at least 6, and of
complex hyperbolic space of complex dimension at least 3, every countable group that is measure
equivalent to a lattice is a lattice, up to a finite kernel; and these groups are taut. Nothing is
assumed on integrability. Lattices need not be cocompact or torsion-free.

Hyperbolic space is the open unit ball with the distance `hypDist`; `isomGroup` is the group of
all its isometries, so it contains the orientation reversing and the antiholomorphic ones.
-/

@[expose] public section

-- BEGIN SHARED BLOCK

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Quaternion

namespace RankOneMERigidity

/-! ### Hyperbolic space and its groups

`K` is `ℂ` or `ℍ` in the theorems. Scalars act on columns from the right, matrices from the left. -/

section Space

/-- Columns of length `n` over `K`, with the Euclidean norm. -/
abbrev Vec (K : Type*) [NormedDivisionRing K] (n : ℕ) : Type _ := EuclideanSpace K (Fin n)

/-- Hyperbolic space of dimension `n` over `K`, as a set: the open unit ball. -/
noncomputable abbrev hypSpace (K : Type*) [NormedDivisionRing K] (n : ℕ) : Set (Vec K n) := Metric.ball 0 1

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
/-- The isometry group of hyperbolic space: all maps of the ball onto itself, one to one, that keep the
hyperbolic distance. -/
def isomGroup : Subgroup (Equiv.Perm (hypSpace K n)) where
  carrier := {T | ∀ x y : hypSpace K n, hypDist (T x).1 (T y).1 = hypDist x.1 y.1}
  one_mem' := by
    change ∀ x y : hypSpace K n, hypDist x.1 y.1 = hypDist x.1 y.1
    exact fun _ _ => rfl
  mul_mem' := by
    intro S T hS hT
    have hS' : ∀ x y : hypSpace K n, hypDist (S x).1 (S y).1 = hypDist x.1 y.1 := hS
    have hT' : ∀ x y : hypSpace K n, hypDist (T x).1 (T y).1 = hypDist x.1 y.1 := hT
    change ∀ x y : hypSpace K n, hypDist (S (T x)).1 (S (T y)).1 = hypDist x.1 y.1
    exact fun x y => (hS' (T x) (T y)).trans (hT' x y)
  inv_mem' := by
    intro T hT
    have hT' : ∀ x y : hypSpace K n, hypDist (T x).1 (T y).1 = hypDist x.1 y.1 := hT
    change ∀ x y : hypSpace K n, hypDist (T.symm x).1 (T.symm y).1 = hypDist x.1 y.1
    intro x y
    rw [← hT' (T.symm x) (T.symm y), Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The topology of pointwise convergence on the isometry group. -/
instance isomTopology : TopologicalSpace (isomGroup K n) :=
  TopologicalSpace.induced (fun T (x : hypSpace K n) => (T.1 x).1) inferInstance

/-- The Borel sets of the isometry group. -/
instance isomMeasurableSpace : MeasurableSpace (isomGroup K n) := borel (isomGroup K n)

end Space

/-- `Γ` is a lattice in the group `G` with Haar measure `μ`: it is discrete, and some set of finite
measure meets every coset `g Γ`. -/
structure IsLattice {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G)
    (Γ : Subgroup G) : Prop where
  discrete : DiscreteTopology Γ
  covolume : ∃ F : Set G, MeasurableSet F ∧ μ F ≠ ∞ ∧ ∀ g : G, ∃ γ ∈ Γ, g * γ ∈ F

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

end Couplings

/-- `A` and `B` are *measure equivalent*: there is a coupling of the two groups on a standard Borel
space. -/
def MeasureEquivalent (A B : Type) [Group A] [Group B] : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : MulAction (A × B) Ω)
    (m : Measure Ω), IsCoupling A B m

/-! ### Couplings of the isometry group with itself -/

section Haar

variable {G : Type} [Group G] [MeasurableSpace G]

/-- `(Ω, m)` is a coupling of the group `G` with itself, for the Haar measure `μ`: an action of
`G × G` that preserves `m`, such that `Ω` is isomorphic to `G × Y` for the first factor and to
`G × X` for the second, where `X` and `Y` are finite measure spaces on which nothing happens. The
isomorphisms are maps that have inverses up to null sets. -/
structure IsHaarCoupling (μ : Measure G) {Ω : Type} [MeasurableSpace Ω] [MulAction (G × G) Ω]
    (m : Measure Ω) : Prop where
  measurable_smul : Measurable fun p : (G × G) × Ω => p.1 • p.2
  invariant : ∀ g : G × G, m.map (fun ω => g • ω) = m
  ne_zero : m ≠ 0
  left : ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (_ : IsFiniteMeasure ν)
    (i : G × Y → Ω) (i' : Ω → G × Y), MeasurePreserving i (μ.prod ν) m ∧ Measurable i' ∧
      (∀ᵐ p ∂μ.prod ν, i' (i p) = p) ∧ (∀ᵐ ω ∂m, i (i' ω) = ω) ∧
      ∀ g : G, ∀ᵐ p ∂μ.prod ν, i (g * p.1, p.2) = (g, (1 : G)) • i p
  right : ∃ (X : Type) (_ : MeasurableSpace X) (ν : Measure X) (_ : IsFiniteMeasure ν)
    (j : G × X → Ω) (j' : Ω → G × X), MeasurePreserving j (μ.prod ν) m ∧ Measurable j' ∧
      (∀ᵐ p ∂μ.prod ν, j' (j p) = p) ∧ (∀ᵐ ω ∂m, j (j' ω) = ω) ∧
      ∀ g : G, ∀ᵐ p ∂μ.prod ν, j (g * p.1, p.2) = ((1 : G), g) • j p

/-- `Φ` is a measurable map to `G` with `Φ ((g, h) ω) = g Φ(ω) h⁻¹` almost everywhere. -/
structure IsTautening {Ω : Type} [MeasurableSpace Ω] [MulAction (G × G) Ω] (m : Measure Ω)
    (Φ : Ω → G) : Prop where
  measurable : Measurable Φ
  equivariant : ∀ g h : G, ∀ᵐ ω ∂m, Φ ((g, h) • ω) = g * Φ ω * h⁻¹

/-- `G` is *taut*: every coupling of `G` with itself on a standard Borel space has exactly one
equivariant map to `G`, up to null sets. -/
def IsTaut (μ : Measure G) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (G × G) Ω] (m : Measure Ω),
    IsHaarCoupling μ m → (∃ Φ : Ω → G, IsTautening m Φ) ∧
      ∀ Φ Ψ : Ω → G, IsTautening m Φ → IsTautening m Ψ → Φ =ᵐ[m] Ψ

end Haar

/-- Every countable group that is measure equivalent to a lattice in the isometry group of real
hyperbolic space of even dimension `n ≥ 6` has a homomorphism to that group with finite kernel
whose image is a lattice. No integrability is assumed. -/
def MeasureEquivalentRealLattice : Prop :=
  ∀ {n : ℕ}, 6 ≤ n → Even n → ∀ (μ : Measure (isomGroup ℝ n)) [μ.IsHaarMeasure]
    (Γ : Subgroup (isomGroup ℝ n)), IsLattice μ Γ → ∀ (Λ : Type) [Group Λ] [Countable Λ],
    MeasureEquivalent Λ Γ → ∃ ρ : Λ →* isomGroup ℝ n, Finite ρ.ker ∧ IsLattice μ ρ.range

/-- The same for complex hyperbolic space of complex dimension `n ≥ 3`. -/
def MeasureEquivalentComplexLattice : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ (μ : Measure (isomGroup ℂ n)) [μ.IsHaarMeasure]
    (Γ : Subgroup (isomGroup ℂ n)), IsLattice μ Γ → ∀ (Λ : Type) [Group Λ] [Countable Λ],
    MeasureEquivalent Λ Γ → ∃ ρ : Λ →* isomGroup ℂ n, Finite ρ.ker ∧ IsLattice μ ρ.range

/-- The isometry group of real hyperbolic space of even dimension `n ≥ 6` is taut. -/
def IsTautRealIsomGroup : Prop :=
  ∀ {n : ℕ}, 6 ≤ n → Even n → ∀ (μ : Measure (isomGroup ℝ n)) [μ.IsHaarMeasure], IsTaut μ

/-- The isometry group of complex hyperbolic space of complex dimension `n ≥ 3` is taut. -/
def IsTautComplexIsomGroup : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ (μ : Measure (isomGroup ℂ n)) [μ.IsHaarMeasure], IsTaut μ

end RankOneMERigidity

-- END SHARED BLOCK

namespace RankOneMERigidity

/-- Measure equivalence rigidity for lattices, real hyperbolic space of even dimension at least 6. -/
theorem measureEquivalent_real_lattice : MeasureEquivalentRealLattice := by
  sorry

/-- Measure equivalence rigidity for lattices, complex hyperbolic space of dimension at least 3. -/
theorem measureEquivalent_complex_lattice : MeasureEquivalentComplexLattice := by
  sorry

/-- Tautness of the isometry group of real hyperbolic space of even dimension at least 6. -/
theorem isTaut_real_isomGroup : IsTautRealIsomGroup := by
  sorry

/-- Tautness of the isometry group of complex hyperbolic space of dimension at least 3. -/
theorem isTaut_complex_isomGroup : IsTautComplexIsomGroup := by
  sorry

end RankOneMERigidity
