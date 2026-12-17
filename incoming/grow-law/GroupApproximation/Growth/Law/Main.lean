import GroupApproximation.Growth.Law.Products
import GroupApproximation.Growth.Law.Weak

/-!
# From increasing test functions to the law

The two main statements: products of smooth functions with compact support, integrated over the
spread start, determine convergence in law for the start at height `0`, and so do products of
increasing test functions.
-/

set_option autoImplicit false

namespace GroupApproximation.Growth.Law

/-- See `LawFromBumps`. -/
theorem lawFromBumps : LawFromBumps := by
  intro Θ J S _ _ l ν P P' Q j₀ s₀ hν h0 h hP'
  exact tendsto_of_agree (agree_of_spread hν h0 h) hP'

/-- See `LawFromTests`. -/
theorem lawFromTests : LawFromTests := by
  intro Θ J S _ _ l ν P P' Q j₀ s₀ 𝒞 a hν h0 h𝒞 h hP'
  haveI : Nonempty J := ⟨j₀⟩
  haveI : Nonempty S := ⟨s₀⟩
  exact lawFromBumps hν h0 (bumpsFromTests h𝒞 h) hP'

end GroupApproximation.Growth.Law
