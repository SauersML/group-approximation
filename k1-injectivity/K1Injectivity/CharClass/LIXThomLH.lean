/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyLHDegreewise
public import K1Injectivity.CharClass.LIXThomDatum

/-! # The Leray–Hirsch coefficients at the top degree, as a linear equivalence -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular
open K1Injectivity.CharClass.LH

namespace K1Injectivity.CharClass

noncomputable section

variable {X P : TopCat.{0}}

/-- The Leray–Hirsch coefficient group in slot `i` at the top degree. -/
abbrev lhCoeffTop (X : TopCat.{0}) (r : ℕ) (i : Fin (r + 1)) : Type :=
  Hmod2 X (2 * r - 2 * (i : ℕ))

/-- The coefficient combination at the top degree, as a linear map. -/
def lhSumTop (π : P ⟶ X) (ξ : Hmod2 P 2) (r : ℕ) :
    ((i : Fin (r + 1)) → lhCoeffTop X r i) →ₗ[ZMod 2] Hmod2 P (2 * r) where
  toFun a := ∑ i : Fin (r + 1), lhTerm π ξ (2 * r) (i : ℕ) (a i)
  map_add' a b := by
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => lhTerm_add π ξ (2 * r) (i : ℕ) (a i) (b i)
  map_smul' c a := by
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl
    · simp [lhTerm_zero]
    · simp

@[simp] theorem lhSumTop_apply (π : P ⟶ X) (ξ : Hmod2 P 2) (r : ℕ)
    (a : (i : Fin (r + 1)) → lhCoeffTop X r i) :
    lhSumTop π ξ r a = ∑ i : Fin (r + 1), lhTerm π ξ (2 * r) (i : ℕ) (a i) := rfl

/-- **The coefficient product is the absolute top cohomology.** -/
noncomputable def lhTopEquiv {π : P ⟶ X} {ξ : Hmod2 P 2} {r : ℕ}
    (L : LerayHirschGraded π ξ (r + 1)) :
    ((i : Fin (r + 1)) → lhCoeffTop X r i) ≃ₗ[ZMod 2] Hmod2 P (2 * r) :=
  LinearEquiv.ofBijective (lhSumTop π ξ r) (LHCast.bijective_sum_lhTerm_top L)

end

end K1Injectivity.CharClass
