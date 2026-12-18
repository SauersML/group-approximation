import GroupApproximation.Taut.Couplings.Conjugation
import GroupApproximation.Taut.Frame.Quaternionic

/-!
# Mostow rigidity for quaternionic hyperbolic space

Let `H` be the quaternionic hyperbolic space of dimension `n`, `2 ≤ n`. Every isomorphism between
two lattices in the isometry group of `H` is conjugation by exactly one isometry of `H` (`mostow`).
The lattices need not be cocompact, and they may have torsion.

For cocompact lattices this is a theorem of G. D. Mostow, and for the others of G. Prasad. Here it
follows from the theorem that the isometry group is taut, by Lemma 1.4 of U. Bader, A. Furman and
R. Sauer, arXiv:1006.5193.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Quaternion

namespace GroupApproximation.Taut.Quaternionic

variable {n : ℕ}

/-- **Mostow rigidity** for the quaternionic hyperbolic space of dimension `n`, `2 ≤ n`: every
isomorphism `f` between two lattices in its isometry group is conjugation by exactly one
isometry. -/
theorem mostow (hn : 2 ≤ n) (μ : Measure (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n)) [μ.IsHaarMeasure]
    {Γ₁ Γ₂ : Subgroup (Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n)} (h₁ : Couplings.IsLattice μ Γ₁)
    (h₂ : Couplings.IsLattice μ Γ₂) (f : Γ₁ ≃* Γ₂) :
    ∃! x : Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n,
      ∀ c : Γ₁, (f c : Hyp ℍ[ℝ] n ≃ᵢ Hyp ℍ[ℝ] n) = x⁻¹ * c * x := by
  haveI : μ.IsMulRightInvariant := isMulRightInvariant_hyp ℍ[ℝ] n μ
  exact (isTaut hn μ).existsUnique_conj_lattice h₁ h₂ f

end GroupApproximation.Taut.Quaternionic
