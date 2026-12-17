/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CayleyGraphEigenvalueOneHalf.Main
public import CayleyGraphEigenvalueOneHalf.ThirdParty.OpenAI.DirectFiniteness.Main

/-!
# One half is an atom of a Cayley graph: the proof

`OAI.KaplanskyCounterexample.main_theorem` (OpenAI, copied into `CayleyGraphEigenvalueOneHalf/ThirdParty/OpenAI`) gives a
finite field `K` of characteristic 2, a group `G`, and `a`, `b` in `K[G]` with `a b = 1` and
`b a ≠ 1`. `isCayleyAtom_half` in `CayleyGraphEigenvalueOneHalf/Main.lean` turns them into the Cayley graph:

1. `exists_pair_zmod_two` (`Descent.lean`): the same over the field with two elements, for a
   larger group `H`.
2. `exists_half_of_pair` (`Lamps.lean`): a lamp group over `H × {1, -1}` and in its group ring
   elements `P`, `f` over the integers and `u`, `v` modulo 2 with `u v = P` and `f v = v`, where
   the projection of `P` has a larger trace than the projection of `f`.
3. `exists_element` (`Element.lean`): so some `N = N*` with integer coefficients has the
   eigenvalue `1/2` on `ℓ²`. The vector comes from `exists_vector` (`Kernel.lean`), by the mean
   ergodic theorem.
4. `isCayleyAtom_of_element` (`Cayley.lean`): the coefficients of `N` become numbers of
   generators, their signs become a character. This gives a connected Cayley graph with a cycle
   and the eigenvalue `1/2`.
5. `exists_spectral_measure` (`Spectral.lean`): the spectral measure exists, and an eigenvector
   that is not zero at the identity gives an atom.
-/

@[expose] public section

set_option autoImplicit false

namespace CayleyGraphEigenvalueOneHalf

open MeasureTheory

/-- There are a group `Γ` and a finite symmetric generating set `S` without the identity, such
that the Cayley graph is connected, joins `u` and `v` exactly when `u⁻¹ * v ∈ S`, has a cycle,
has the eigenvalue `1/2` on `ℓ²`, and has an atom at `1/2` in its spectral measure. -/
theorem half_is_an_atom :
    ∃ (Γ : Type) (_ : Group Γ) (S : Finset Γ),
      1 ∉ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (S : Set Γ) = ⊤ ∧
      (SimpleGraph.mulCayley (S : Set Γ)).Connected ∧
      (∀ u v, (SimpleGraph.mulCayley (S : Set Γ)).Adj u v ↔ u⁻¹ * v ∈ S) ∧
      ¬ (SimpleGraph.mulCayley (S : Set Γ)).IsAcyclic ∧
      IsEigenvalue (SimpleGraph.mulCayley (S : Set Γ)) (1 / 2) ∧
      ∃ μ : Measure ℝ,
        IsSpectralMeasure (SimpleGraph.mulCayley (S : Set Γ)) 1 μ ∧ μ {1 / 2} ≠ 0 := by
  obtain ⟨K, _, _, _, G, _, _, a, b, hab, hba⟩ := OAI.KaplanskyCounterexample.main_theorem
  exact isCayleyAtom_half a b hab hba

/-- The answer to the printed question is no. -/
theorem not_cayleyAtomsAreAlgebraicIntegers : ¬ CayleyAtomsAreAlgebraicIntegers := by
  exact not_cayleyAtoms_of_isCayleyAtom_half half_is_an_atom

end CayleyGraphEigenvalueOneHalf
