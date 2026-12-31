/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Bridge

/-!
# Proof of the statements in `RankOneMERigidity/Challenge.lean`

The proof is complete except for one step, `Lib.Taut.naturalDegreeNeZero` in
`RankOneMERigidity/Reduction/Degree.lean`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Quaternion

namespace RankOneMERigidity

/-- Every countable group that is measure equivalent to a lattice in the isometry group of
real hyperbolic space of even dimension `n ≥ 6` has a homomorphism to that group with finite
kernel whose image is a lattice. No integrability is assumed. -/
theorem measureEquivalent_real_lattice {n : ℕ} (hn : 6 ≤ n) (he : Even n)
    (μ : Measure (isomGroup ℝ n)) [μ.IsHaarMeasure] (Γ : Subgroup (isomGroup ℝ n))
    (hΓ : IsLattice μ Γ) (Λ : Type) [Group Λ] [Countable Λ] (h : MeasureEquivalent Λ Γ) :
    ∃ ρ : Λ →* isomGroup ℝ n, Finite ρ.ker ∧ IsLattice μ ρ.range := by
  exact measureEquivalent_of_evenDim (by omega) (by rw [Module.finrank_self]; omega)
    (by rw [Module.finrank_self, mul_one]; exact he) (Lib.Taut.existsUniformLattice_real n)
    μ Γ hΓ Λ h

/-- Every countable group that is measure equivalent to a lattice in the isometry group of
complex hyperbolic space of complex dimension `n ≥ 3` has a homomorphism to that group with finite
kernel whose image is a lattice. No integrability is assumed. -/
theorem measureEquivalent_complex_lattice {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (isomGroup ℂ n)) [μ.IsHaarMeasure] (Γ : Subgroup (isomGroup ℂ n))
    (hΓ : IsLattice μ Γ) (Λ : Type) [Group Λ] [Countable Λ] (h : MeasureEquivalent Λ Γ) :
    ∃ ρ : Λ →* isomGroup ℂ n, Finite ρ.ker ∧ IsLattice μ ρ.range := by
  exact measureEquivalent_of_evenDim (by omega) (by rw [Complex.finrank_real_complex]; omega)
    (by rw [Complex.finrank_real_complex]; exact even_two.mul_left n) (Lib.Taut.existsUniformLattice_complex n)
    μ Γ hΓ Λ h

/-- The isometry group of real hyperbolic space of even dimension `n ≥ 6` is taut. -/
theorem isTaut_real_isomGroup {n : ℕ} (hn : 6 ≤ n) (he : Even n)
    (μ : Measure (isomGroup ℝ n)) [μ.IsHaarMeasure] :
    IsTaut μ := by
  exact isTaut_of_evenDim (by omega) (by rw [Module.finrank_self]; omega)
    (by rw [Module.finrank_self, mul_one]; exact he) (Lib.Taut.existsUniformLattice_real n)
    μ

/-- The isometry group of complex hyperbolic space of complex dimension `n ≥ 3` is taut. -/
theorem isTaut_complex_isomGroup {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (isomGroup ℂ n)) [μ.IsHaarMeasure] :
    IsTaut μ := by
  exact isTaut_of_evenDim (by omega) (by rw [Complex.finrank_real_complex]; omega)
    (by rw [Complex.finrank_real_complex]; exact even_two.mul_left n) (Lib.Taut.existsUniformLattice_complex n)
    μ

end RankOneMERigidity
