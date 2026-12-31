/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Bridge
public import RankOneMERigidity.Statements

/-!
# The statements of `RankOneMERigidity/Challenge.lean`, from the open step

Each theorem has `Lib.Taut.OpenDegreeStep` as a hypothesis, which is not proved
(`RankOneMERigidity/Reduction/Degree.lean`). So nothing here proves the statements themselves.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Quaternion

namespace RankOneMERigidity

theorem measureEquivalent_real_lattice_of (h : Lib.Taut.OpenDegreeStep) :
    MeasureEquivalentRealLattice := by
  intro n hn he μ _ Γ hΓ Λ _ _ hme
  exact measureEquivalent_of_evenDim h (by omega) (by rw [Module.finrank_self]; omega)
    (by rw [Module.finrank_self, mul_one]; exact he) (Lib.Taut.existsUniformLattice_real n)
    μ Γ hΓ Λ hme

theorem isTaut_real_isomGroup_of (h : Lib.Taut.OpenDegreeStep) : IsTautRealIsomGroup := by
  intro n hn he μ _
  exact isTaut_of_evenDim h (by omega) (by rw [Module.finrank_self]; omega)
    (by rw [Module.finrank_self, mul_one]; exact he) (Lib.Taut.existsUniformLattice_real n)
    μ

theorem measureEquivalent_complex_lattice_of (h : Lib.Taut.OpenDegreeStep) :
    MeasureEquivalentComplexLattice := by
  intro n hn μ _ Γ hΓ Λ _ _ hme
  exact measureEquivalent_of_evenDim h (by omega) (by rw [Complex.finrank_real_complex]; omega)
    (by rw [Complex.finrank_real_complex]; exact even_two.mul_left n) (Lib.Taut.existsUniformLattice_complex n)
    μ Γ hΓ Λ hme

theorem isTaut_complex_isomGroup_of (h : Lib.Taut.OpenDegreeStep) : IsTautComplexIsomGroup := by
  intro n hn μ _
  exact isTaut_of_evenDim h (by omega) (by rw [Complex.finrank_real_complex]; omega)
    (by rw [Complex.finrank_real_complex]; exact even_two.mul_left n) (Lib.Taut.existsUniformLattice_complex n)
    μ

end RankOneMERigidity
