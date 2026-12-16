import Mathlib.Algebra.Field.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod

/-!
# The switch doubles the space

The linear algebra in Step 2 of the counting proof that the group is not MF.  `U` is a space of quiet vectors, `V`
the map `P Λ_i` of the text, and `X` the multiplication by the hidden switch `x'`.  If `V v + X (V w) = 0` only for
`v = w = 0`, then all these sums form a space of twice the dimension of `U`.  That the two parts do not cancel is
shown in `CountDouble.lean`.
-/

namespace GroupApproximation.TwoTapes.Hotel.Count

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- If `V v` and `X (V w)` never cancel, then their sums form a space of twice the dimension. -/
theorem exists_double {V X : E →ₗ[𝕜] E} {U : Submodule 𝕜 E} [FiniteDimensional 𝕜 U]
    (h : ∀ v ∈ U, ∀ w ∈ U, V v + X (V w) = 0 → v = 0 ∧ w = 0) :
    ∃ U₂ : Submodule 𝕜 E, Module.finrank 𝕜 U₂ = 2 * Module.finrank 𝕜 U ∧
      ∀ u ∈ U₂, ∃ v ∈ U, ∃ w ∈ U, u = V v + X (V w) := by
  obtain ⟨f, hf⟩ : ∃ f : U × U →ₗ[𝕜] E, ∀ v w : U, f (v, w) = V v + X (V w) :=
    ⟨(V.comp U.subtype).coprod ((X.comp V).comp U.subtype), fun _ _ => rfl⟩
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v, w⟩ hvw
    rw [hf] at hvw
    obtain ⟨h1, h2⟩ := h v v.2 w w.2 hvw
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  refine ⟨LinearMap.range f, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, two_mul]
  · rintro _ ⟨⟨v, w⟩, rfl⟩
    exact ⟨v, v.2, w, w.2, hf v w⟩

end GroupApproximation.TwoTapes.Hotel.Count
