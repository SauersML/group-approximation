/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LemmaTwoTopClass
public import K1Injectivity.CharClass.ThomTopLineCircle

/-! # The top line of the LIX base -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular
open K1Injectivity.STW59

namespace K1Injectivity.CharClass

noncomputable section

set_option linter.unusedSectionVars false

/-! ## 1. The two sphere factors -/

/-- **The circle factor, with no transport.**  `sphereOne` *is* the unit sphere of
`EuclideanSpace ℝ (Fin 2)`, so the sphere base case applies on the nose. -/
theorem hasTopLine_sphereOne : HasTopLine ↥sphereOne 1 :=
  hasTopLine_sphere 1 (by norm_num)

/-- **`H^6(S¹ × S⁵; F₂) ≃ F₂`**, modulo the model homeomorphism for `S⁵`. -/
theorem hasTopLine_circleTimesFive (e : ↥(unitVectors (Fin 3)) ≃ₜ Sphere 5) :
    HasTopLine (↥sphereOne × ↥(unitVectors (Fin 3))) 6 :=
  (hasTopLine_prod_sphere circleTopLineStep ↥sphereOne 1 hasTopLine_sphereOne 5
    (by norm_num)).congr ((Homeomorph.refl ↥sphereOne).prodCongr e.symm)

/-! ## 2. The induction over the projective factors -/

/-- **The top line at the LIX base.**  Induction on the number of projective
factors, peeling the last one with `baseSnocHomeo` and transporting with
`HasTopLine.congr`; the base case is `baseNilHomeo` against the two sphere
factors.  The circle step is already discharged, so this is unconditional given
the model homeomorphism. -/
theorem hasTopLine_lixBase (hbase : HasTopLine (↥sphereOne × ↥(unitVectors (Fin 3))) 6) :
    ∀ (ℓ : ℕ) (dd : Fin ℓ → ℕ), (∀ j, 0 < dd j) →
      HasTopLine (↥sphereOne × baseM dd) (2 * (∑ j, dd j) + 6) := by
  intro ℓ
  induction ℓ with
  | zero =>
      intro dd _
      have hdeg : 2 * (∑ j : Fin 0, dd j) + 6 = 6 := by simp
      rw [hdeg]
      exact hbase.congr (baseNilHomeo dd).symm
  | succ ℓ ih =>
      intro dd hdd
      have hdeg : 2 * (∑ j : Fin (ℓ + 1), dd j) + 6
          = (2 * (∑ j : Fin ℓ, dd j.castSucc) + 6) + 2 * dd (Fin.last ℓ) := by
        rw [Fin.sum_univ_castSucc dd]
        ring
      rw [hdeg]
      refine HasTopLine.congr ?_ (baseSnocHomeo dd).symm
      exact hasTopLine_prod_CP circleTopLineStep _ _
        (ih (fun j => dd j.castSucc) (fun j => hdd j.castSucc))
        (dd (Fin.last ℓ)) (hdd (Fin.last ℓ))

/-! ## 3. Hypothesis 8 of Step C -/

/-- **The top line at `N`, in the degree index `LemmaTwoStepC` uses.** -/
theorem hasTopLine_lixN (e : ↥(unitVectors (Fin 3)) ≃ₜ Sphere 5)
    {ℓ : ℕ} (dd : Fin ℓ → ℕ) (hdd : ∀ j, 0 < dd j) :
    HasTopLine (↥sphereOne × baseM dd) (lixTopDegree dd) :=
  hasTopLine_lixBase (hasTopLine_circleTimesFive e) ℓ dd hdd

/-- **Hypothesis 8 of Step C**: the top mod-2 cohomology of `N` is a line. -/
theorem absEquiv_lixN (e : ↥(unitVectors (Fin 3)) ≃ₜ Sphere 5)
    {ℓ : ℕ} (dd : Fin ℓ → ℕ) (hdd : ∀ j, 0 < dd j) :
    Nonempty (cohomologyZMod2 (lixN dd) (2 * lixRank dd) ≃ₗ[ZMod 2] ZMod 2) := by
  have h := hasTopLine_lixN e dd hdd
  rw [lixTopDegree_eq_two_mul_lixRank dd] at h
  exact h.line

end

end K1Injectivity.CharClass
