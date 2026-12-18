import GroupApproximation.Taut.Kazhdan.MeasureEquivalence
import GroupApproximation.Taut.Kazhdan.Main
import GroupApproximation.Taut.Frame.AllGroups
import GroupApproximation.Taut.Lattice.Example

set_option autoImplicit false

/-!
# Property (T) for all lattices of quaternionic hyperbolic space

Let `H` be the quaternionic hyperbolic space of dimension `n`, `2 ≤ n`. In `Kazhdan.Main` property
(T) is proved for the lattices in the matrix group `Sp(n,1)`. Here the group is the isometry group
of `H`. One torsion-free cocompact lattice of `Sp(n,1)` exists, it acts faithfully on `H`, and
property (T) is invariant under measure equivalence. So property (T) follows for

* every lattice in the isometry group of `H`, with torsion or with a quotient that is not compact
  (`hasKazhdanPropertyT_of_isLattice`), and
* every countable group that is measure equivalent to such a lattice
  (`hasKazhdanPropertyT_of_measureEquivalent`).

The statement for the lattices is due to B. Kostant and D. Kazhdan, the invariance under measure
equivalence to A. Furman.
-/

open MeasureTheory
open scoped Quaternion

namespace GroupApproximation.Taut.Quaternionic

variable {n : ℕ}

/-- **Every lattice in the isometry group of the quaternionic hyperbolic space** of dimension `n`,
`2 ≤ n`, **has property (T).** -/
theorem hasKazhdanPropertyT_of_isLattice (hn : 2 ≤ n) (μ : Measure (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n))
    [μ.IsHaarMeasure] {Δ : Subgroup (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n)} (hΔ : Couplings.IsLattice μ Δ) :
    HasKazhdanPropertyT.{0, 0} Δ := by
  obtain ⟨Γ, hΓ⟩ := existsUniformLattice_quaternion n
  haveI : IsIsometricSMul Γ (Hyp ℍ[ℝ] n) := isIsometricSMul_subgroup Γ
  have ha : IsUniformAction Γ (Hyp ℍ[ℝ] n) := uniformActionOfLattice ℍ[ℝ] n Γ hΓ
  haveI : Countable Γ := countable_of_isUniformAction ha
  haveI : μ.IsMulRightInvariant := isMulRightInvariant_hyp ℍ[ℝ] n μ
  exact Kazhdan.hasKazhdanPropertyT_of_isLattice_range (IsomGroup.isomHom_injective ha)
    (IsomGroup.isLattice_range ha μ) (Kazhdan.hasKazhdanPropertyT_of_isUniformLattice hn hΓ) hΔ

/-- **Every countable group that is measure equivalent to a lattice** in the isometry group of the
quaternionic hyperbolic space of dimension `n`, `2 ≤ n`, **has property (T).** -/
theorem hasKazhdanPropertyT_of_measureEquivalent (hn : 2 ≤ n)
    (μ : Measure (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n)) [μ.IsHaarMeasure] (Λ : Type) [Group Λ] [Countable Λ]
    {Δ : Subgroup (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n)} (hΔ : Couplings.IsLattice μ Δ)
    (h : MeasureEquivalent Λ Δ) : HasKazhdanPropertyT.{0, 0} Λ := by
  haveI : Countable Δ := Couplings.countable_of_discrete hΔ.discrete
  exact h.hasKazhdanPropertyT_left (hasKazhdanPropertyT_of_isLattice hn μ hΔ)

end GroupApproximation.Taut.Quaternionic
