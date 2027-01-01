/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Couplings.Haar
public import QuaternionicCayleyMERigidity.Taut.Frame.AllGroups

/-!
# From the couplings of one lattice to the isometry group of hyperbolic space

Let `Γ` be a torsion-free cocompact lattice in the group of the hyperbolic form over `K`, acting on
the hyperbolic space `H = Hyp K n`, `n ≥ 2`, and let `G` be the isometry group of `H`.

* `isTaut_isom`: if every ergodic coupling of `Γ` with itself is given by isometries of `H`, then `G`
  is taut, that is, every coupling of `G` with itself has exactly one equivariant map to `G`, up to
  null sets.
* `isTaut_of_theoremTwo`: this holds for the quaternions if `Γ` has Kazhdan's property (T).
* `rigidity_of_theoremTwo`: then every countable group that is measure equivalent to a lattice in `G`
  has a homomorphism to `G` with finite kernel whose image is a lattice.
* `rigidity_self_of_theoremTwo`: in particular every countable group that is measure equivalent to
  `Γ`.

The last three have `TheoremTwo` as a hypothesis, the theorem on the ergodic couplings of `Γ` with
itself, which is the subject of other files. What leads from it to these statements is Proposition 2.9
and Theorem 2.1 of U. Bader, A. Furman and R. Sauer, *Integrable measure equivalence and rigidity of
hyperbolic lattices*, Invent. Math. 194 (2013), arXiv:1006.5193. Here it is `wholeGroupStatement` and
`rigidityStatement`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped Quaternion

namespace QuaternionicCayleyMERigidity.Lib.Taut.Couplings

universe u

/-- **The isometry group is taut**, if every ergodic coupling of one torsion-free cocompact lattice
with itself is given by isometries. -/
theorem isTaut_isom {K : Type u} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
    [IsHypScalar K] {n : ℕ} {Γ : Subgroup (hypGroup K n)} (hn : 2 ≤ n) (hΓ : IsUniformLattice Γ)
    (he : ∀ (Ω : Type u) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω]
      (m : Measure Ω), IsCoupling Γ Γ m → IsErgodic Γ Γ m → IsGivenByIsometries Γ Γ (Hyp K n) m)
    (μ : Measure (Hyp K n ≃ᵢ Hyp K n)) [μ.IsHaarMeasure] : IsTaut μ := by
  haveI : IsIsometricSMul Γ (Hyp K n) := isIsometricSMul_subgroup Γ
  have ha : IsUniformAction Γ (Hyp K n) := uniformActionOfLattice K n Γ hΓ
  haveI : Countable Γ := countable_of_isUniformAction ha
  haveI : μ.IsMulRightInvariant := isMulRightInvariant_hyp K n μ
  refine wholeGroupStatement Γ (Hyp K n ≃ᵢ Hyp K n) μ (IsomGroup.isomHom Γ (Hyp K n))
    (IsomGroup.isomHom_injective ha) (IsomGroup.isLattice_range ha μ) (stronglyICC_isomHom hn ha) ?_
  intro Ω _ _ _ m hm hme
  exact IsomGroup.exists_isTautening (he Ω m hm hme)

section Quaternionic

variable {n : ℕ} {Γ : Subgroup (hypGroup ℍ[ℝ] n)}

/-- **The isometry group of the quaternionic hyperbolic space is taut.** The lattice `Γ` occurs only
in the hypotheses. -/
theorem isTaut_of_theoremTwo (h2 : TheoremTwo.{0}) (hn : 2 ≤ n) (hΓ : IsUniformLattice Γ)
    (hT : HasKazhdanPropertyT.{0, 0} Γ) (μ : Measure (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n))
    [μ.IsHaarMeasure] : IsTaut μ :=
  isTaut_isom hn hΓ (fun Ω _ _ _ m hm hme => h2 n hn Γ hΓ hT Ω m hm hme) μ

/-- **Rigidity.** Every countable group that is measure equivalent to a lattice in the isometry group
is, up to a finite normal subgroup, itself a lattice in it. -/
theorem rigidity_of_theoremTwo (h2 : TheoremTwo.{0}) (hn : 2 ≤ n) (hΓ : IsUniformLattice Γ)
    (hT : HasKazhdanPropertyT.{0, 0} Γ) (μ : Measure (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n))
    [μ.IsHaarMeasure] (Λ : Type) [Group Λ] [Countable Λ]
    (Γ' : Subgroup (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n)) (hΓ' : IsLattice μ Γ')
    (h : MeasureEquivalent Λ Γ') :
    ∃ ρ : Λ →* (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n), Finite ρ.ker ∧ IsLattice μ ρ.range :=
  allGroups_of_theoremTwo h2 rigidityStatement hn hΓ hT μ Λ Γ' hΓ' h

/-- Every countable group that is measure equivalent to `Γ` is, up to a finite normal subgroup, a
lattice in the isometry group. -/
theorem rigidity_self_of_theoremTwo (h2 : TheoremTwo.{0}) (hn : 2 ≤ n) (hΓ : IsUniformLattice Γ)
    (hT : HasKazhdanPropertyT.{0, 0} Γ) (μ : Measure (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n))
    [μ.IsHaarMeasure] (Λ : Type) [Group Λ] [Countable Λ] (h : MeasureEquivalent Λ Γ) :
    ∃ ρ : Λ →* (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n), Finite ρ.ker ∧ IsLattice μ ρ.range :=
  allGroups_self_of_theoremTwo h2 rigidityStatement hn hΓ hT μ Λ h

end Quaternionic

end QuaternionicCayleyMERigidity.Lib.Taut.Couplings
