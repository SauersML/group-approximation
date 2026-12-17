/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXSectionLocalHomeo
public import K1Injectivity.CharClass.LIXSectionNesting
public import K1Injectivity.CharClass.ThomPuncturedPi
public import K1Injectivity.CharClass.ThomToolkitInstance

/-! # Step E, first piece: the punctured-product vanishing at the LIX base -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open K1Injectivity.STW59

set_option linter.unusedSectionVars false

section StepE

/-- **The punctured-product vanishing at the LIX base.**

Induction on the number of projective factors, peeling the last one with `baseSnocHomeo`
and transporting with `PuncturedAcyclic.congr'`. The base case is `baseNilHomeo` against
the two sphere factors. -/
theorem puncturedAcyclic_lixBase
    (hCPacyclic : ∀ d : ℕ, 0 < d → ∀ w : CP d, PuncturedAcyclic (CP d) (2 * d) w)
    (kCP : ∀ d : ℕ, 0 < d → KunnethFactor (CP d) (2 * d))
    (kCPpunct : ∀ d : ℕ, 0 < d → ∀ w : CP d,
      KunnethFactor ↥({w}ᶜ : Set (CP d)) (2 * d - 1))
    (hbase : ∀ w : ↥sphereOne × ↥(unitVectors (Fin 3)),
      PuncturedAcyclic (↥sphereOne × ↥(unitVectors (Fin 3))) 6 w) :
    ∀ (ℓ : ℕ) (dd : Fin ℓ → ℕ), (∀ j, 0 < dd j) →
    ∀ z : ↥sphereOne × baseM dd,
      PuncturedAcyclic (↥sphereOne × baseM dd) (2 * (∑ j, dd j) + 6) z := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro dd _ z
    have hdeg : 2 * (∑ j : Fin 0, dd j) + 6 = 6 := by simp
    rw [hdeg]
    exact PuncturedAcyclic.congr' cohomologyToolkit (baseNilHomeo dd) rfl
      (hbase (baseNilHomeo dd z))
  | succ ℓ ih =>
    intro dd hdd z
    have hdeg : 2 * (∑ j : Fin (ℓ + 1), dd j) + 6
        = (2 * (∑ j : Fin ℓ, dd j.castSucc) + 6) + 2 * dd (Fin.last ℓ) := by
      rw [Fin.sum_univ_castSucc dd]
      ring
    rw [hdeg]
    refine PuncturedAcyclic.congr' cohomologyToolkit (baseSnocHomeo dd) rfl ?_
    have hprod := puncturedAcyclic_prod
      (x₀ := (baseSnocHomeo dd z).1) (y₀ := (baseSnocHomeo dd z).2)
      (kCP (dd (Fin.last ℓ)) (hdd (Fin.last ℓ)))
      (kCPpunct (dd (Fin.last ℓ)) (hdd (Fin.last ℓ)) (baseSnocHomeo dd z).2)
      (ih (fun j => dd j.castSucc) (fun j => hdd j.castSucc) (baseSnocHomeo dd z).1)
      (hCPacyclic (dd (Fin.last ℓ)) (hdd (Fin.last ℓ)) (baseSnocHomeo dd z).2)
    simpa using hprod

theorem puncturedAcyclic_lixBase_lixTopDegree
    (hCPacyclic : ∀ d : ℕ, 0 < d → ∀ w : CP d, PuncturedAcyclic (CP d) (2 * d) w)
    (kCP : ∀ d : ℕ, 0 < d → KunnethFactor (CP d) (2 * d))
    (kCPpunct : ∀ d : ℕ, 0 < d → ∀ w : CP d,
      KunnethFactor ↥({w}ᶜ : Set (CP d)) (2 * d - 1))
    (hbase : ∀ w : ↥sphereOne × ↥(unitVectors (Fin 3)),
      PuncturedAcyclic (↥sphereOne × ↥(unitVectors (Fin 3))) 6 w)
    {ℓ : ℕ} (dd : Fin ℓ → ℕ)
    (hdd : ∀ j, 0 < dd j) (z : ↥sphereOne × baseM dd) :
    PuncturedAcyclic (↥sphereOne × baseM dd) (lixTopDegree dd) z :=
  puncturedAcyclic_lixBase hCPacyclic kCP kCPpunct hbase ℓ dd hdd z

end StepE

end K1Injectivity.CharClass
