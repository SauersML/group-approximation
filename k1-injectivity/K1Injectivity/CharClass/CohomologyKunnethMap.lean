/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyKunnethSplit

/-! # The Künneth map with a sphere factor, and the exact shape of what is left -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

variable (Y : Type) [TopologicalSpace Y] (n : ℕ)

/-- **The Künneth map with a sphere factor**,
`(u, v) ↦ pr_Y^* u + (pr_S^* σ_n) ⌣ pr_Y^* v`. -/
def kunnethMap (hn : 1 ≤ n) (m : ℕ) (u : Hmod2 (TopCat.of Y) (n + m))
    (v : Hmod2 (TopCat.of Y) m) : Hmod2 (TopCat.of (Y × Sphere n)) (n + m) :=
  pull (knPrY Y n) (n + m) u + cup (knSigma Y n hn) (pull (knPrY Y n) m v)

theorem kunnethMap_eq (hn : 1 ≤ n) (m : ℕ) (u : Hmod2 (TopCat.of Y) (n + m))
    (v : Hmod2 (TopCat.of Y) m) :
    kunnethMap Y n hn m u v
      = pull (knPrY Y n) (n + m) u + cup (knSigma Y n hn) (pull (knPrY Y n) m v) := rfl

/-- The one statement still missing for the Künneth isomorphism with a sphere
factor: cupping with the pulled-back fundamental class of the sphere is injective
on classes pulled back from the base. -/
def KunnethSecondInjective : Prop :=
  ∀ (hn : 1 ≤ n) (m : ℕ) (v : Hmod2 (TopCat.of Y) m),
    cup (knSigma Y n hn) (pull (knPrY Y n) m v) = 0 → v = 0

/-- **Injectivity of the Künneth map**, granted the second component.  The first
component is the slice argument `kunneth_fst_eq_zero`. -/
theorem kunnethInjective_of_second (p : Sphere n) (h : KunnethSecondInjective Y n)
    (hn : 1 ≤ n) (m : ℕ) (u : Hmod2 (TopCat.of Y) (n + m)) (v : Hmod2 (TopCat.of Y) m)
    (hz : kunnethMap Y n hn m u v = 0) : u = 0 ∧ v = 0 := by
  have hu : u = 0 := kunneth_fst_eq_zero Y n hn p m u v hz
  refine ⟨hu, h hn m v ?_⟩
  rw [kunnethMap_eq, hu, pull_zero, zero_add] at hz
  exact hz

end

end K1Injectivity.CharClass

/-!  -/
