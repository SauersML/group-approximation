/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.LIXLemmaSixGlue

/-! # The equator embedding is a bijection onto the equator -/

@[expose] public section

-- Some types are compared after unfolding their definitions.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity
namespace LIX

open scoped Matrix ComplexOrder CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

/-- The inverse of `equatorEmb` on the equator. -/
def equatorInv (x : Fin 3 → ℂ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![(x 0).re, (x 0).im, (x 1).re, (x 1).im, (x 2).im]

theorem equatorInv_zero (x : Fin 3 → ℂ) : equatorInv x 0 = (x 0).re := rfl
theorem equatorInv_one (x : Fin 3 → ℂ) : equatorInv x 1 = (x 0).im := rfl
theorem equatorInv_two (x : Fin 3 → ℂ) : equatorInv x 2 = (x 1).re := rfl
theorem equatorInv_three (x : Fin 3 → ℂ) : equatorInv x 3 = (x 1).im := rfl
theorem equatorInv_four (x : Fin 3 → ℂ) : equatorInv x 4 = (x 2).im := rfl

/-- **The round trip.**  On the equator, `equatorEmb ∘ equatorInv` is the
identity: the first two coordinates reassemble `x₀` and `x₁`, and the third
reassembles `x₂` because its real part vanishes. -/
theorem equatorEmb_equatorInv {x : Fin 3 → ℂ} (h : (x 2).re = 0) :
    equatorEmb (equatorInv x) = x := by
  funext i
  fin_cases i
  · show equatorEmb (equatorInv x) 0 = x 0
    rw [equatorEmb_zero, equatorInv_zero, equatorInv_one]
    apply Complex.ext <;> simp
  · show equatorEmb (equatorInv x) 1 = x 1
    rw [equatorEmb_one, equatorInv_two, equatorInv_three]
    apply Complex.ext <;> simp
  · show equatorEmb (equatorInv x) 2 = x 2
    rw [equatorEmb_two, equatorInv_four]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, h]

end

end LIX
end K1Injectivity
