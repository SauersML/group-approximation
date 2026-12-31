/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Bridge
public import RankOneMERigidity.Pullback.Final

/-!
# The theorems of `RankOneMERigidity/Challenge.lean`
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Quaternion

namespace RankOneMERigidity

open Lib Lib.Taut

theorem naturalDegreeNeZero_real {n : ℕ} (hn : 6 ≤ n) (he : Even n)
    (h : PullbackDensity.{0, 0} ℝ n) : NaturalDegreeNeZero.{0, 0} ℝ n :=
  naturalDegreeNeZero_of_density h (fun _ h𝓗 _ e => Forms.hasTestPair_real h𝓗 e)
    (by rw [Module.finrank_self]; omega) (by rw [Module.finrank_self, mul_one]; exact he)

theorem naturalDegreeNeZero_complex {n : ℕ} (hn : 3 ≤ n)
    (h : PullbackDensity.{0, 0} ℂ n) : NaturalDegreeNeZero.{0, 0} ℂ n :=
  naturalDegreeNeZero_of_density h (fun _ h𝓗 _ e => Forms.hasTestPair_complex h𝓗 e)
    (by rw [Complex.finrank_real_complex]; omega)
    (by rw [Complex.finrank_real_complex]; exact (Even.mul_left even_two n))

theorem measureEquivalent_real_lattice : MeasureEquivalentRealLattice := by
  intro n hn he μ _ Γ hΓ Λ _ _ hme
  exact measureEquivalent_of_evenDim
    (naturalDegreeNeZero_real hn he (pullbackDensity ℝ n)) (by omega)
    (by rw [Module.finrank_self]; omega) (existsUniformLattice_real n) μ Γ hΓ Λ hme

theorem measureEquivalent_complex_lattice : MeasureEquivalentComplexLattice := by
  intro n hn μ _ Γ hΓ Λ _ _ hme
  exact measureEquivalent_of_evenDim
    (naturalDegreeNeZero_complex hn (pullbackDensity ℂ n)) (by omega)
    (by rw [Complex.finrank_real_complex]; omega) (existsUniformLattice_complex n) μ Γ hΓ Λ hme

theorem isTaut_real_isomGroup : IsTautRealIsomGroup := by
  intro n hn he μ _
  exact isTaut_of_evenDim (naturalDegreeNeZero_real hn he (pullbackDensity ℝ n)) (by omega)
    (by rw [Module.finrank_self]; omega) (existsUniformLattice_real n) μ

theorem isTaut_complex_isomGroup : IsTautComplexIsomGroup := by
  intro n hn μ _
  exact isTaut_of_evenDim (naturalDegreeNeZero_complex hn (pullbackDensity ℂ n)) (by omega)
    (by rw [Complex.finrank_real_complex]; omega) (existsUniformLattice_complex n) μ

end RankOneMERigidity
