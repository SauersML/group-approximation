/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Frame.MainTwo
public import QuaternionicCayleyMERigidity.Taut.Kazhdan.Main
public import QuaternionicCayleyMERigidity.Taut.Lattice.Example

set_option autoImplicit false

/-!
# Lattices in `Sp(n,1)`, `2 ≤ n`: all couplings and all measure equivalent groups

The theorems of `Frame.MainTwo` have property (T) of the lattice as a hypothesis. It is proved in
`Kazhdan.Main`, and a torsion-free cocompact lattice exists by `existsUniformLattice_quaternion`. So
nothing is left to assume. Let `H` be the quaternionic hyperbolic space of dimension `n`, `2 ≤ n`.

* `isGivenByIsometries`: every ergodic coupling of a torsion-free cocompact lattice in `Sp(n,1)`
  with itself is given by isometries of `H`.
* `measureEquivalent_lattice`: every countable group that is measure equivalent to a lattice in the
  isometry group of `H` has a homomorphism to that group with finite kernel whose image is a
  lattice.
* `isTaut`: the isometry group of `H` is taut.
-/

@[expose] public section

open MeasureTheory
open scoped Quaternion

namespace QuaternionicCayleyMERigidity.Lib.Taut.Quaternionic

universe v

variable {n : ℕ}

/-- Every ergodic coupling of a torsion-free cocompact lattice in `Sp(n,1)`, `2 ≤ n`, with itself is
given by isometries of the quaternionic hyperbolic space. -/
theorem isGivenByIsometries (hn : 2 ≤ n) {Γ : Subgroup (hypGroup ℍ[ℝ] n)}
    (hΓ : IsUniformLattice Γ) {Ω : Type v} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MulAction (Γ × Γ) Ω] (m : Measure Ω) (hm : IsCoupling Γ Γ m) (he : IsErgodic Γ Γ m) :
    IsGivenByIsometries Γ Γ (Hyp ℍ[ℝ] n) m :=
  theoremTwo n hn Γ hΓ (Kazhdan.hasKazhdanPropertyT_of_isUniformLattice hn hΓ) Ω m hm he

/-- **All countable groups that are measure equivalent to a lattice** in the isometry group of the
quaternionic hyperbolic space of dimension `n`, `2 ≤ n`, are lattices in it, up to a finite
kernel. -/
theorem measureEquivalent_lattice (hn : 2 ≤ n) (μ : Measure (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n))
    [μ.IsHaarMeasure] (Λ : Type) [Group Λ] [Countable Λ]
    (Γ : Subgroup (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n)) (hΓ : Couplings.IsLattice μ Γ)
    (h : MeasureEquivalent Λ Γ) :
    ∃ ρ : Λ →* (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n), Finite ρ.ker ∧ Couplings.IsLattice μ ρ.range := by
  obtain ⟨Δ, hΔ⟩ := existsUniformLattice_quaternion n
  exact allGroups hn hΔ (Kazhdan.hasKazhdanPropertyT_of_isUniformLattice hn hΔ) μ Λ Γ hΓ h

/-- **The isometry group of the quaternionic hyperbolic space** of dimension `n`, `2 ≤ n`, **is
taut.** -/
theorem isTaut (hn : 2 ≤ n) (μ : Measure (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n)) [μ.IsHaarMeasure] :
    Couplings.IsTaut μ := by
  obtain ⟨Δ, hΔ⟩ := existsUniformLattice_quaternion n
  exact Taut.isTaut hn hΔ (Kazhdan.hasKazhdanPropertyT_of_isUniformLattice hn hΔ) μ

end QuaternionicCayleyMERigidity.Lib.Taut.Quaternionic
