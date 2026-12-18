/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Kazhdan.Data
public import HyperbolicLatticeCouplings.Taut.Kazhdan.Fixed
public import HyperbolicLatticeCouplings.Taut.Kazhdan.Induce
public import HyperbolicLatticeCouplings.Taut.Lattice.Example

/-!
# Property (T) of `Sp(n,1)` and of its cocompact lattices

The group `Sp(n,1)`, `2 ≤ n`, has Kazhdan's property (T), with a fixed vector close to every vector
that a certain compact set moves little (`kazhdan_Sp_n_1`).

Every torsion-free cocompact lattice in `Sp(n,1)`, `2 ≤ n`, has Kazhdan's property (T)
(`hasKazhdanPropertyT_of_isUniformLattice`). The group `Sp(n,1)` has it by B. Kostant, and lattices
inherit it by D. Kazhdan. Here the first part comes from an inequality for the second derivatives of
one function (`IsGapData.gap`, `exists_fixed`), and the second part from the representation induced
from the lattice (`hasKazhdanPropertyT_of_exists_fixed`).

The method is known: N. Mok (1995) and P. Pansu (1998) deduced property (T) from identities of this
kind. The references are in the file `Gap`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped Quaternion

namespace HyperbolicLatticeCouplings.Lib.Taut.Kazhdan

universe w

/-- **Property (T) of `Sp(n,1)`, `2 ≤ n`.** There are a compact set `K` and a constant `C` such that
for every strongly continuous representation by isometries of a real Hilbert space, a vector that is
moved by at most `s` by the elements of `K` has a fixed vector at distance at most `C s`.
The property is due to D. Kazhdan, and that `Sp(n,1)` has it to B. Kostant. N. Mok and P. Pansu
deduced it from identities of the kind used here. -/
theorem kazhdan_Sp_n_1 {n : ℕ} (hn : 2 ≤ n) :
    ∃ (K : Set (hypGroup ℍ[ℝ] n)) (C : ℝ), IsCompact K ∧ 0 ≤ C ∧
      ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (ρ : hypGroup ℍ[ℝ] n →* (H ≃ₗᵢ[ℝ] H)) (_ : ∀ v, Continuous fun g => ρ g v) (v : H) (s : ℝ),
        0 ≤ s → (∀ g ∈ K, ‖ρ g v - v‖ ≤ s) → ∃ u : H, ‖u - v‖ ≤ C * s ∧ ∀ g, ρ g u = u := by
  letI : MeasurableSpace (hypGroup ℍ[ℝ] n) := borel _
  haveI : BorelSpace (hypGroup ℍ[ℝ] n) := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (hypGroup ℍ[ℝ] n), μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  obtain ⟨Γ, hΓ⟩ := existsUniformLattice_quaternion n
  haveI := (exists_latticeData hΓ μ).1
  exact exists_fixed hn μ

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
