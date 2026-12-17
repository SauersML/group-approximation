/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.AcyclicModels

/-! # Acyclicity on models from vanishing homology -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace K1Injectivity.CharClass

open CategoryTheory CategoryTheory.Limits

variable {Λ : Type} [CommRing Λ]

/-- Vanishing homology in a positive degree makes cycles into boundaries. -/
lemma exists_preimage_of_isZero_homology (K : ChainComplex (ModuleCat.{0} Λ) ℕ) (k : ℕ)
    (h : IsZero (K.homology (k + 1))) (y : K.X (k + 1))
    (hy : (K.d (k + 1) k).hom y = 0) :
    ∃ z : K.X (k + 2), (K.d (k + 2) (k + 1)).hom z = y := by
  have hprev : (ComplexShape.down ℕ).prev (k + 1) = k + 2 := ChainComplex.prev ℕ (k + 1)
  have hnext : (ComplexShape.down ℕ).next (k + 1) = k := ChainComplex.next_nat_succ k
  have hex : K.ExactAt (k + 1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology K (k + 1)).2 h
  rw [HomologicalComplex.exactAt_iff' (K := K) (i := k + 2) (j := k + 1) (k := k)
      hprev hnext, ShortComplex.moduleCat_exact_iff] at hex
  exact hex y hy

end K1Injectivity.CharClass
