import GroupApproximation.Taut.Cusp.Selberg
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

/-!
# Selberg's lemma for groups of linear maps

A finitely generated group of linear maps of a real vector space of finite dimension has a subgroup
of finite index in which only 1 has finite order (`exists_torsionFree`). This is Selberg's lemma,
from the file `Selberg`, in a basis of the space.
-/

namespace GroupApproximation.Taut.Cusp

/-- **Selberg's lemma** for a finitely generated group with an injective representation on a real
vector space of finite dimension. -/
theorem exists_torsionFree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Γ : Type*} [Group Γ] [Group.FG Γ] (ρ : Γ →* (E →L[ℝ] E))
    (hρ : Function.Injective ρ) :
    ∃ N : Subgroup Γ, N.FiniteIndex ∧ ∀ γ ∈ N, IsOfFinOrder γ → γ = 1 := by
  have b := Module.finBasis ℝ E
  obtain ⟨φ, hφ⟩ : ∃ φ : Γ →* Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ,
      Function.Injective φ := by
    refine ⟨((LinearMap.toMatrixAlgEquiv b).toAlgHom.toRingHom.toMonoidHom.comp
      (ContinuousLinearMap.toLinearMapRingHom : (E →L[ℝ] E) →+* (E →ₗ[ℝ] E)).toMonoidHom).comp ρ,
      fun x y h => hρ (ContinuousLinearMap.coe_injective ?_)⟩
    exact (LinearMap.toMatrixAlgEquiv b).injective h
  obtain ⟨N, -, h1, h2⟩ := Selberg.exists_normal_finiteIndex_of_injective φ.toHomUnits
    fun x y h => hφ (congrArg Units.val h)
  exact ⟨N, h1, h2⟩

end GroupApproximation.Taut.Cusp
