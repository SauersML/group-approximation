/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Kazhdan.Data
public import HyperbolicLatticeCouplings.Taut.Kazhdan.Fixed
public import HyperbolicLatticeCouplings.Taut.Kazhdan.Induce

/-!
# Property (T) of the cocompact lattices in `Sp(n,1)`

Every torsion-free cocompact lattice in `Sp(n,1)`, `2 ≤ n`, has Kazhdan's property (T)
(`hasKazhdanPropertyT_of_isUniformLattice`). The group `Sp(n,1)` has it by B. Kostant, and lattices
inherit it by D. Kazhdan. Here the first part comes from an inequality for the second derivatives of
one function (`IsGapData.gap`, `exists_fixed`), and the second part from the representation induced
from the lattice (`hasKazhdanPropertyT_of_exists_fixed`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped Quaternion

namespace HyperbolicLatticeCouplings.Lib.Taut.Kazhdan

/-- **A torsion-free cocompact lattice in `Sp(n,1)`, `2 ≤ n`, has property (T).** -/
theorem hasKazhdanPropertyT_of_isUniformLattice {n : ℕ} (hn : 2 ≤ n)
    {Γ : Subgroup (hypGroup ℍ[ℝ] n)} (hΓ : IsUniformLattice Γ) :
    HasKazhdanPropertyT.{0, 0} Γ := by
  letI : MeasurableSpace (hypGroup ℍ[ℝ] n) := borel _
  haveI : BorelSpace (hypGroup ℍ[ℝ] n) := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (hypGroup ℍ[ℝ] n), μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  obtain ⟨hr, hc, hfin, ⟨D, hD, hDc, hDu⟩, χ, hχ, hχ0, hχc, hχ1⟩ := exists_latticeData hΓ μ
  haveI := hr
  haveI := hc
  obtain ⟨K, C, hK, hC, h⟩ := exists_fixed.{0} hn μ
  exact hasKazhdanPropertyT_of_exists_fixed μ Γ hfin hD hDc hDu hχ hχ0 hχc hχ1 hK hC h

end HyperbolicLatticeCouplings.Lib.Taut.Kazhdan
