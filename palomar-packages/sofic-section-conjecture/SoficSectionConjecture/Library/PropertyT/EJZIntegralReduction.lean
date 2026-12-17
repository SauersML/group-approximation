/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.PropertyT.FinitelyGeneratedRing
public import SoficSectionConjecture.Library.Steinberg.FreeRingPresentation

/-!
# Reduction of the full elementary property-(T) theorem to integral free rings

After M. Ershov and A. Jaikin-Zapirain, *Property (T) for noncommutative universal lattices*.
-/

@[expose] public noncomputable section

namespace GroupApproximation

/-- Property `(T)` in every elementary rank over every finite-rank free
associative `ℤ`-algebra.  This is the characteristic-zero universal case to
which the general coefficient theorem reduces. -/
def FreeIntegralGeneralRankElementaryPropertyT : Prop :=
  ∀ (X : Type) [Fintype X] (n : ℕ), 3 ≤ n →
    HasKazhdanPropertyT.{0, 0}
      (elementaryGroup (Fin n) (FreeAlgebra ℤ X))

/-- The coefficient-general Ershov--Jaikin-Zapirain conclusion, stated for
finitely generated rings. -/
def FinitelyGeneratedRingGeneralRankElementaryPropertyT : Prop :=
  ∀ (A : Type) [Ring A], IsFinitelyGeneratedRing A →
    ∀ (n : ℕ), 3 ≤ n →
      HasKazhdanPropertyT.{0, 0} (elementaryGroup (Fin n) A)

/-- **The full coefficient theorem reduces to the integral free case.**

The proof chooses the finite free `ℤ`-algebra presentation of the
coefficient ring, maps elementary matrices coefficientwise, proves that this
group map is surjective, and descends property `(T)` through that quotient.
No characteristic hypothesis occurs. -/
theorem freeIntegralGeneralRank_implies_finitelyGeneratedRingGeneralRank
    (hfree : FreeIntegralGeneralRankElementaryPropertyT) :
    FinitelyGeneratedRingGeneralRankElementaryPropertyT := by
  intro A _ hfg n hn
  haveI : Algebra.FiniteType ℤ A :=
    (isFinitelyGeneratedRing_iff_finiteType_int A).mp hfg
  obtain ⟨X, hX, f, hf⟩ := exists_finite_freeAlgebraInt_ringHom_surjection A
  letI : Fintype X := hX
  exact HasKazhdanPropertyT.of_surjective
    (elementaryGroupMap (ι := Fin n) f)
    (elementaryGroupMap_surjective_of_surjective f hf)
    (hfree X n hn)

end GroupApproximation
