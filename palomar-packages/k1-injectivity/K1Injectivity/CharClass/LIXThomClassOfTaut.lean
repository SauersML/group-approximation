/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXBaseInstances
public import K1Injectivity.CharClass.LIXBundleModel
public import K1Injectivity.CharClass.LIXThomDatum
public import K1Injectivity.CharClass.ThomHyperplaneLH

/-! # The Thom class of the LIX bundle -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.STW59
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

namespace ThomChernDeg

open LH

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ} {G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ}

/-! ## 1. The generator of the top coefficient group -/

/-- A degree transport of a nonzero class is nonzero. -/
theorem cohCast_ne_zero {Z : TopCat.{0}} {m m' : ℕ} (h : m = m') {a : Hmod2 Z m}
    (ha : a ≠ 0) : cohCast h a ≠ 0 := by
  subst h; exact ha

/-- The generator of the top Leray–Hirsch coefficient group, which is `H^0` of the
base. -/
def lixTopCoeff (dd : Fin ℓ → ℕ) :
    Hmod2 (lixN dd) (2 * lixRank dd - 2 * lixRank dd) :=
  cohCast (by omega) (one (lixN dd))

/-- **The generator is nonzero**, because the base is nonempty. -/
theorem lixTopCoeff_ne_zero (dd : Fin ℓ → ℕ) : lixTopCoeff dd ≠ 0 := by
  have : Nonempty ↥(lixN dd) := inferInstanceAs (Nonempty (↥sphereOne × baseM dd))
  exact cohCast_ne_zero _ (one_ne_zero_cohZero (lixN dd))

end ThomChernDeg

end

end K1Injectivity.CharClass
