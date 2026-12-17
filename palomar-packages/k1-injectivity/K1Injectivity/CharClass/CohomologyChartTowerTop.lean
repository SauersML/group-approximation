/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyChartTowerCollapse

/-! # The one index a rank restriction cannot see -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular
open K1Injectivity.STW59
open K1Injectivity.CharClass.CPn

namespace K1Injectivity.CharClass

noncomputable section

namespace KnCP

variable (U : Type) [TopologicalSpace U] (d : ℕ)

/-! ## 1. Powers past the fibre dimension -/

/-- **Powers of the generator past the fibre dimension vanish on the product**,
because they already vanish on the fibre. -/
theorem cupPowE_pull_eq_zero (hd : 1 ≤ d + 1) (p : ℕ) (hp : d + 1 < p) :
    cupPowE (pull (cpPrCP U d) 2 (cpGen (d + 1) hd)) p = 0 := by
  rw [← pull_cupPowE,
    cupPowE_eq_zero_of_gt (cpGen (d + 1) hd) (d + 1) (hasCPCohomology_CP (d + 1)) hp,
    pull_zero]

/-- One more generator past the top power is zero, with the generator on the left,
which is the side `cup_assoc'` produces. -/
theorem cup_gen_cupPowE_top_eq_zero (hd : 1 ≤ d + 1) :
    cup (pull (cpPrCP U d) 2 (cpGen (d + 1) hd))
        (cupPowE (pull (cpPrCP U d) 2 (cpGen (d + 1) hd)) (d + 1)) = 0 := by
  rw [cup_comm, ← cupPowE_succ, cupPowE_pull_eq_zero U d hd (d + 1 + 1) (by omega),
    cohCast_zero]

/-! ## 2. The last coefficient -/

/-- **The last coefficient of a vanishing tower vanishes**, at any rank and with no
hypothesis: it is the slice argument, not a Künneth statement. -/
theorem peelTower_top_coeff_eq_zero (hd : 1 ≤ d + 1) (m k : ℕ)
    (a : (j : ℕ) → Hmod2 (TopCat.of U) (m + 2 * j))
    (h : peelTower U d hd m a k = 0) : a k = 0 := by
  match k with
  | 0 => exact peelTower_zero_eq_zero U d hd m a h
  | (k' + 1) => exact (peelTower_succ_top_eq_zero U d hd m k' a h).1

/-! ## 3. The escaping index -/

set_option maxHeartbeats 1000000 in
/-- Below the escaping index every power has run past the fibre dimension, so the
whole tail annihilates the top power and only the escaping coefficient survives. -/
theorem cup_peelTower_cupPowE_top (hd : 1 ≤ d + 1) (m j₀ : ℕ)
    (a : (j : ℕ) → Hmod2 (TopCat.of U) (m + 2 * j)) :
    cup (peelTower U d hd m a j₀)
        (cupPowE (pull (cpPrCP U d) 2 (cpGen (d + 1) hd)) (d + 1))
      = cup (pull (cpPrU U d) (m + 2 * j₀) (a j₀))
          (cupPowE (pull (cpPrCP U d) 2 (cpGen (d + 1) hd)) (d + 1)) := by
  match j₀ with
  | 0 => simp only [peelTower]
  | (j' + 1) =>
    simp only [peelTower]
    rw [cup_add_left, cup_assoc', cup_gen_cupPowE_top_eq_zero U d hd, cup_zero,
      cohCast_zero, add_zero]

end KnCP

end

end K1Injectivity.CharClass
