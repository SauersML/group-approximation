/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyChartTowerFree

/-! # A tower with no coefficients above `j₀` is a shorter tower times a power -/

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

/-! ## 1. Freeness, index by index -/

/-- **Freeness stated index by index.**  A coefficient of a vanishing tower
vanishes as soon as *its own* power survives the rank, that is as soon as
`k - j ≤ d + 1`.  Strictly stronger than `PeelFree`, and stated so that the
restriction to the smaller rank is the same tower at the same base degree: no
index shift, hence no cast, at the step where the induction changes rank. -/
def PeelFreeAt (d : ℕ) : Prop :=
  ∀ (U : Type) [TopologicalSpace U] (hd : 1 ≤ d + 1) (m k : ℕ)
    (a : (j : ℕ) → Hmod2 (TopCat.of U) (m + 2 * j)),
    peelTower U d hd m a k = 0 → ∀ j, j ≤ k → k - j ≤ d + 1 → a j = 0

/-! ## 2. The collapse -/

set_option maxHeartbeats 1000000 in
/-- **A tower whose coefficients above `j₀` all vanish is the tower truncated at
`j₀`, cupped with a power of the generator.**  Proved by induction on the number
of vanishing coefficients, so the generator accumulates one power at a time and
`cup_assoc'` is applied once per step. -/
theorem peelTower_eq_cup_pow (hd : 1 ≤ d + 1) (m j₀ : ℕ)
    (a : (j : ℕ) → Hmod2 (TopCat.of U) (m + 2 * j)) :
    ∀ p : ℕ, (∀ j, j₀ < j → j ≤ j₀ + p → a j = 0) →
      peelTower U d hd m a (j₀ + p)
        = cohCast (show m + 2 * j₀ + 2 * p = m + 2 * (j₀ + p) by omega)
            (cup (peelTower U d hd m a j₀)
              (cupPowE (pull (cpPrCP U d) 2 (cpGen (d + 1) hd)) p)) := by
  intro p
  induction p with
  | zero =>
    intro _
    rw [cupPowE_zero, cup_one]
    exact rfl
  | succ q ih =>
    intro hz
    have ha : a (j₀ + q + 1) = 0 := hz (j₀ + q + 1) (by omega) (by omega)
    have hstep : peelTower U d hd m a (j₀ + (q + 1))
        = cup (peelTower U d hd m a (j₀ + q))
            (pull (cpPrCP U d) 2 (cpGen (d + 1) hd)) := by
      show peelTower U d hd m a (j₀ + q + 1) = _
      simp only [peelTower]
      rw [ha, pull_zero, zero_add]
    rw [hstep, ih (fun j hj1 hj2 => hz j hj1 (by omega)), cup_cohCast_left,
      cup_assoc', cohCast_cohCast, ← cupPowE_succ]

end KnCP

end

end K1Injectivity.CharClass
