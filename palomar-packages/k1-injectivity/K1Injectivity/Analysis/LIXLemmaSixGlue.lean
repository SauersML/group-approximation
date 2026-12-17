/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.LIXLemmaSixShape

/-! # Gluing the two hemisphere frames over `S⁵` -/

@[expose] public section

-- Some types are compared after unfolding their definitions.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity
namespace LIX

open scoped Matrix ComplexOrder CStarAlgebra

set_option linter.unusedSectionVars false

noncomputable section

/-- The northern cap of `S⁵` for the chart with pole `e₃`. -/
def northCap : Set ↥STW59.sphereFive := {x | 0 ≤ ((x : Fin 3 → ℂ) 2).re}

theorem mem_northCap_iff (x : ↥STW59.sphereFive) :
    x ∈ northCap ↔ 0 ≤ ((x : Fin 3 → ℂ) 2).re := Iff.rfl

/-- On the northern cap the southern pole is excluded, which is exactly the
condition the northern frame needs. -/
theorem ne_neg_one_of_mem_northCap {x : ↥STW59.sphereFive} (hx : x ∈ northCap) :
    (x : Fin 3 → ℂ) 2 ≠ -1 := by
  intro hc
  rw [mem_northCap_iff, hc] at hx
  norm_num at hx

theorem continuous_capHeight :
    Continuous fun x : ↥STW59.sphereFive => ((x : Fin 3 → ℂ) 2).re :=
  Complex.continuous_re.comp ((continuous_apply 2).comp continuous_subtypeVal)

end

end LIX
end K1Injectivity
