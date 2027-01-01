/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Bridge

/-!
# The theorems of `QuaternionicCayleyMERigidity/Challenge.lean`
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Quaternion

namespace QuaternionicCayleyMERigidity

open Lib Lib.Taut

theorem measureEquivalent_quaternionic_lattice : MeasureEquivalentQuaternionicLattice := by
  intro n hn μ _ Γ hΓ Λ _ _ hme
  letI : MeasurableSpace ℍ[ℝ] := borel ℍ[ℝ]
  haveI : BorelSpace ℍ[ℝ] := ⟨rfl⟩
  exact measureEquivalent_transfer (isomEquiv ℍ[ℝ] n) continuous_isomEquiv
    continuous_isomEquiv_symm
    (fun ν _ Λ _ _ Γ hΓ h => Quaternionic.measureEquivalent_lattice hn ν Λ Γ hΓ h) μ Γ hΓ Λ hme

theorem measureEquivalent_cayley_lattice : MeasureEquivalentCayleyLattice := by
  intro μ _ Γ hΓ Λ _ _ hme
  exact measureEquivalent_transfer cayleyEquiv continuous_cayleyEquiv continuous_cayleyEquiv_symm
    (fun ν _ Λ _ _ Γ hΓ h => Plane.cayleyIsom_allGroups ν Λ Γ hΓ h) μ Γ hΓ Λ hme

theorem isTaut_quaternionic_isomGroup : IsTautQuaternionicIsomGroup := by
  intro n hn μ _
  letI : MeasurableSpace ℍ[ℝ] := borel ℍ[ℝ]
  haveI : BorelSpace ℍ[ℝ] := ⟨rfl⟩
  exact isTaut_transfer (isomEquiv ℍ[ℝ] n) continuous_isomEquiv continuous_isomEquiv_symm
    (fun ν _ => Quaternionic.isTaut hn ν) μ

theorem isTaut_cayley_isomGroup : IsTautCayleyIsomGroup := by
  intro μ _
  exact isTaut_transfer cayleyEquiv continuous_cayleyEquiv continuous_cayleyEquiv_symm
    (fun ν _ => Plane.cayleyIsom_isTaut ν) μ

end QuaternionicCayleyMERigidity
