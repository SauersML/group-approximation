/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXStepESpheresDischarged
public import K1Injectivity.CharClass.ThomStepCLocal
public import K1Injectivity.CharClass.ThomTopLineLIX

/-! # Step C with the top line discharged too -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix
open CategoryTheory Limits
open K1Injectivity.STW59
open K1Injectivity.Singular

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-- Read the claim narrowly.  What is free is the *index*: `Sphere n` is a reducible
abbreviation for `↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)`, and `5 + 1` and
`6` are the same literal, so the target of `unitVectorsThreeHomeo` already **is** `Sphere
5` and this restatement is `rfl`.

What is **not** free is the homeomorphism itself, and the two five-spheres are **not**
definitionally equal. `unitVectors n` is a subset of the plain function type `n → ℂ` with
its Pi norm, while `EuclideanSpace ℝ (Fin 6)` is `WithLp 2 (Fin 6 → ℝ)`, and at this pin
`WithLp` is a one-field *structure* over a real function type in six coordinates. Anyone reading this as "the models agree, so use `rfl`" will get an
elaboration failure that does not look like a type mismatch. -/
def unitVectorsThreeHomeoSphere : ↥(unitVectors (Fin 3)) ≃ₜ Sphere 5 :=
  unitVectorsThreeHomeo

/-! ## 2. The top line at `N` -/

theorem nonempty_absEquiv_lix (dd : Fin ℓ → ℕ) (hdd : ∀ j, 0 < dd j) :
    Nonempty (cohomologyZMod2 (lixN dd) (2 * lixRank dd) ≃ₗ[ZMod 2] ZMod 2) :=
  absEquiv_lixN unitVectorsThreeHomeoSphere dd hdd

end K1Injectivity.CharClass
