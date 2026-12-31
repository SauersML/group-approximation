/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Defs

/-!
# The four statements, with the same text as in `RankOneMERigidity/Challenge.lean`
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Quaternion

namespace RankOneMERigidity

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
