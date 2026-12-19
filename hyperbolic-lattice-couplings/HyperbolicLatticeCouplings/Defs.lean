/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The definitions of the statement

This is the text of `HyperbolicLatticeCouplings/Challenge.lean` up to its theorems.
The file imports nothing but Mathlib, so nothing in the proof can change what the statement means.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `HyperbolicLatticeCouplings/Challenge.lean` and `HyperbolicLatticeCouplings/Defs.lean`)

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Matrix Quaternion

namespace HyperbolicLatticeCouplings

universe u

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

/-- `A` and `B` are *measure equivalent*: there is a coupling of the two groups on a standard Borel
space. -/
def MeasureEquivalent (A B : Type) [Group A] [Group B] : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : MulAction (A × B) Ω)
    (m : Measure Ω), IsCoupling A B m

/-- The coupling `(Ω, m)` of `Γ` with itself is *given by isometries*: there is a measurable family of
isometries `Φ ω` of hyperbolic space with `Φ ((g, h) ω) = g ∘ Φ ω ∘ h⁻¹` for all `g`, `h` in `Γ` and
almost every `ω`. Measurable means that `ω ↦ Φ ω y` is a Borel function for every point `y`. That the
family is unique is not stated. -/
def IsGivenByIsometries {K : Type*} [NormedDivisionRing K] [StarRing K] {n : ℕ}
    (Γ : Subgroup (hypGroup K n)) {Ω : Type*} [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω]
    (m : Measure Ω) : Prop :=
  ∃ Φ : Ω → Vec K n → Vec K n,
    (∀ ω, IsHypIsometry (Φ ω)) ∧
    (∀ y ∈ hypSpace K n, ∀ U : Set (Vec K n), IsOpen U → MeasurableSet {ω | Φ ω y ∈ U}) ∧
    ∀ g h : Γ, ∀ᵐ ω ∂m, ∀ y ∈ hypSpace K n, Φ ((g, h) • ω) (act h.1 y) = act g.1 (Φ ω y)

/-- The bound for the exponent `r` in the theorem on fixed points in `L ^ r`. It is `(37 + 5 √33) / 8`,
about `8.2`, for `n = 2`, and `10` for `n = 3`. It is not claimed that this bound is the best one. -/
noncomputable def rStar (n : ℕ) : ℝ :=
  2 + 2 * ((4 * n - 1) * (n + 1) + (2 * n + 1) * √((n + 1) * (5 * n + 1))) / (n + 2) ^ 2

-- END SHARED BLOCK

end HyperbolicLatticeCouplings
