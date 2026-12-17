/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CayleyGraphEigenvalueOneHalf.Cayley
public import CayleyGraphEigenvalueOneHalf.Descent
public import CayleyGraphEigenvalueOneHalf.Lamps

/-!
# One half is an atom of a Cayley graph

If the group ring of some group over some finite field of characteristic 2 is not directly
finite, then `1/2` is an eigenvalue of a connected Cayley graph that is not a tree, and an atom
of its spectral measure. Such group rings exist: OpenAI, *Direct finiteness*, `openai/math`.
The file `CayleyGraphEigenvalueOneHalf/Solution.lean` puts the two together.
-/

@[expose] public section

set_option autoImplicit false

namespace CayleyGraphEigenvalueOneHalf

/-- **From a group ring that is not directly finite to a Cayley graph with the atom `1/2`.** -/
theorem isCayleyAtom_half {K G : Type} [Field K] [Fintype K] [CharP K 2] [Group G]
    (a b : MonoidAlgebra K G) (hab : a * b = 1) (hba : b * a ≠ 1) : IsCayleyAtom (1 / 2) := by
  obtain ⟨H, _, x, y, hxy, hyx⟩ := exists_pair_zmod_two a b hab hba
  obtain ⟨N, ξ, hN, hξ, h⟩ := exists_half_of_pair x y hxy hyx
  exact isCayleyAtom_of_element N hN hξ h

/-- `1/2` is not an algebraic integer. -/
lemma not_isIntegral_half : ¬ IsIntegral ℤ (1 / 2 : ℝ) := by
  intro h
  have h1 : (1 / 2 : ℝ) = algebraMap ℚ ℝ (1 / 2) := by
    rw [eq_ratCast]
    norm_num
  first
    | rw [h1, isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective] at h
    | rw [h1, isIntegral_algebraMap_iff] at h
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  have h2 : (n : ℚ) = 1 / 2 := hn
  have h3 : (2 * n : ℚ) = 1 := by
    rw [h2]
    norm_num
  have h4 : 2 * n = 1 := by exact_mod_cast h3
  omega

/-- An atom at `1/2` answers the printed question. -/
theorem not_cayleyAtoms_of_isCayleyAtom_half (h : IsCayleyAtom (1 / 2)) :
    ¬ CayleyAtomsAreAlgebraicIntegers := by
  obtain ⟨Γ, _, S, -, -, hgen, -, -, -, -, μ, hμ, hμ0⟩ := h
  exact fun H => not_isIntegral_half (H Γ S hgen μ hμ _ hμ0)

end CayleyGraphEigenvalueOneHalf
