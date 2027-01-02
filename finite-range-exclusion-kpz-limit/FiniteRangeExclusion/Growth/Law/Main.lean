/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Law.Products
public import FiniteRangeExclusion.Growth.Law.Weak

/-!
# From increasing test functions to the law

The main statements: products of increasing test functions determine convergence in law, for a fixed
start and for the start at height `0` if they are integrated over the spread start.
-/

@[expose] public section


set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Law

/-- See `LawOfFixedStart`. -/
theorem lawOfFixedStart : LawOfFixedStart := by
  intro Θ J S _ _ _ _ l 𝒞 a P P' Q h𝒞 h hP'
  exact tendsto_of_agree (bumpsFromTests h𝒞 h) hP'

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

end FiniteRangeExclusion.Growth.Law
