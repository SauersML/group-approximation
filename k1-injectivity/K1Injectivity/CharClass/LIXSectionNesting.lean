/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXSectionManuscript

/-! # The base as a left-nested chain of binary products -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open K1Injectivity.STW59

set_option linter.unusedSectionVars false

/-! ## 1. Peeling the last factor of a dependent product -/

/-- **Peel the last factor off a dependent finite product.** -/
def piFinSnocHomeo {n : ℕ} (X : Fin (n + 1) → Type) [∀ i, TopologicalSpace (X i)] :
    (∀ i, X i) ≃ₜ (∀ i : Fin n, X i.castSucc) × X (Fin.last n) where
  toFun f := (fun i => f i.castSucc, f (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := Fin.snoc_init_self f
  right_inv p := by simp
  continuous_toFun :=
    (continuous_pi fun i => continuous_apply i.castSucc).prodMk
      (continuous_apply (Fin.last n))
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact continuous_snd
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact (continuous_apply j).comp continuous_fst

/-! ## 2. The binary step for the LIX base -/

variable {ℓ : ℕ}

/-- **The binary step.** The base with `ℓ + 1` projective factors is the base with `ℓ` of
them, times one `ℂP`, adjoined on the right. -/
def baseSnocHomeo (dd : Fin (ℓ + 1) → ℕ) :
    (↥sphereOne × baseM dd)
      ≃ₜ (↥sphereOne × baseM (fun j => dd j.castSucc)) × CP (dd (Fin.last ℓ)) :=
  (((Homeomorph.refl (↥sphereOne)).prodCongr
        ((Homeomorph.refl (↥(unitVectors (Fin 3)))).prodCongr
          (piFinSnocHomeo (fun j : Fin (ℓ + 1) => CP (dd j))))).trans
    ((Homeomorph.refl (↥sphereOne)).prodCongr
      (Homeomorph.prodAssoc (↥(unitVectors (Fin 3)))
        (∀ j : Fin ℓ, CP (dd j.castSucc)) (CP (dd (Fin.last ℓ)))).symm)).trans
    (Homeomorph.prodAssoc (↥sphereOne)
      (↥(unitVectors (Fin 3)) × (∀ j : Fin ℓ, CP (dd j.castSucc)))
      (CP (dd (Fin.last ℓ)))).symm

/-- **The base case.**  With no projective factors the base is just `S¹ × S⁵`; the
dependent product over `Fin 0` is a one-point space. -/
def baseNilHomeo (dd : Fin 0 → ℕ) :
    (↥sphereOne × baseM dd) ≃ₜ ↥sphereOne × ↥(unitVectors (Fin 3)) :=
  (Homeomorph.refl (↥sphereOne)).prodCongr
    (Homeomorph.prodUnique (↥(unitVectors (Fin 3))) (∀ j : Fin 0, CP (dd j)))

end K1Injectivity.CharClass
