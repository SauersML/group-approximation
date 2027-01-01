/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Couplings.Isom
public import QuaternionicCayleyMERigidity.Taut.Frame.Main
public import QuaternionicCayleyMERigidity.Taut.Hyperbolic.Main
public import QuaternionicCayleyMERigidity.Taut.Integrable.Final
public import QuaternionicCayleyMERigidity.Taut.Lattice.Orientation

/-!
# Lattices in `Sp(n,1)` with property (T): all couplings and all measure equivalent groups

Let `Γ` be a torsion-free cocompact lattice in `Sp(n,1)`, `n ≥ 2`, that has Kazhdan's property (T).

* `theoremTwo`: every ergodic coupling of `Γ` with itself is given by isometries of the quaternionic
  hyperbolic space `H`. Nothing is assumed on the integrability of the coupling.
* `allGroups`: every countable group that is measure equivalent to a lattice in the isometry group of
  `H` has a homomorphism to that group with finite kernel whose image is a lattice.
* `allGroups_self`: in particular this holds for every countable group measure equivalent to `Γ`.
* `isTaut`: the isometry group of `H` is taut, that is, each of its couplings with itself has
  exactly one equivariant map to it, up to null sets.

Property (T) of `Γ` is a hypothesis in this file. It always holds, because `Sp(n,1)` has it (B. Kostant)
and lattices inherit it (D. Kazhdan). This is proved in `Taut/Kazhdan/Main`, and `Frame/Quaternionic`
has `theoremTwo`, `allGroups` and `isTaut` with nothing assumed. There they are called
`isGivenByIsometries`, `measureEquivalent_lattice` and `isTaut`. No other theorem of the literature is a
hypothesis.
The way from `theoremTwo` to `allGroups` is Theorem 2.1 of U. Bader, A. Furman and R. Sauer
(arXiv:1006.5193).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped Quaternion

namespace QuaternionicCayleyMERigidity.Lib.Taut

universe v

/-- **Theorem 2.** Every ergodic coupling of a torsion-free cocompact lattice in `Sp(n,1)`, `n ≥ 2`,
that has property (T), with itself is given by isometries of the quaternionic hyperbolic space. -/
theorem theoremTwo : TheoremTwo.{v} :=
  theoremTwo_of_theoremOne theoremOne.{0, v} (fun n => orientedAction_quaternion n)
    (fun n => hyperbolicStatement ℍ[ℝ] n) Integrable.kazhdanStatement.{0, v}

variable {n : ℕ} {Γ : Subgroup (hypGroup ℍ[ℝ] n)}

/-- **All groups that are measure equivalent to a lattice** in the isometry group of the quaternionic
hyperbolic space are lattices in it, up to a finite kernel, if `Sp(n,1)` has a torsion-free cocompact
lattice `Γ` with property (T). The lattice `Γ` occurs only in the hypotheses. -/
theorem allGroups (hn : 2 ≤ n) (hΓ : IsUniformLattice Γ) (hT : HasKazhdanPropertyT.{0, 0} Γ)
    (μ : Measure (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n)) [μ.IsHaarMeasure]
    (Λ : Type) [Group Λ] [Countable Λ] (Γ' : Subgroup (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n))
    (hΓ' : Couplings.IsLattice μ Γ') (h : MeasureEquivalent Λ Γ') :
    ∃ ρ : Λ →* (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n), Finite ρ.ker ∧ Couplings.IsLattice μ ρ.range :=
  Couplings.rigidity_of_theoremTwo theoremTwo hn hΓ hT μ Λ Γ' hΓ' h

/-- **All groups that are measure equivalent to `Γ`** are lattices in the isometry group, up to a
finite kernel. -/
theorem allGroups_self (hn : 2 ≤ n) (hΓ : IsUniformLattice Γ) (hT : HasKazhdanPropertyT.{0, 0} Γ)
    (μ : Measure (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n)) [μ.IsHaarMeasure]
    (Λ : Type) [Group Λ] [Countable Λ] (h : MeasureEquivalent Λ Γ) :
    ∃ ρ : Λ →* (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n), Finite ρ.ker ∧ Couplings.IsLattice μ ρ.range :=
  Couplings.rigidity_self_of_theoremTwo theoremTwo hn hΓ hT μ Λ h

/-- **The isometry group of the quaternionic hyperbolic space is taut**, if `Sp(n,1)` has a
torsion-free cocompact lattice `Γ` with property (T). -/
theorem isTaut (hn : 2 ≤ n) (hΓ : IsUniformLattice Γ) (hT : HasKazhdanPropertyT.{0, 0} Γ)
    (μ : Measure (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n)) [μ.IsHaarMeasure] : Couplings.IsTaut μ :=
  Couplings.isTaut_of_theoremTwo theoremTwo hn hΓ hT μ

end QuaternionicCayleyMERigidity.Lib.Taut
