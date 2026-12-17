/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ChernClasses
public import K1Injectivity.CharClass.ChernEulerSqOne
public import K1Injectivity.CharClass.ChernRelation
public import K1Injectivity.CharClass.LerayHirschDegree
public import K1Injectivity.CharClass.SqDataInstance

/-! # Whitney on the flag bundle -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open CategoryTheory Polynomial

noncomputable section

namespace LerayHirschData

variable {X P : TopCat.{0}} (D : LerayHirschData X P)

/-- The `k`-th Chern class is the coefficient of the relation in degree
`rank - k`.  `chernClass_of_le` at the power basis, whose dimension is the rank by
`rfl`. -/
theorem chern_eq_coeff {i : ℕ} (hi : i ≤ D.rank) :
    D.chern i = D.chernPolynomial.coeff (D.rank - i) :=
  @chernClass_of_le (TotalH X) (TotalH P) _ _ D.algebra D.powerBasis i hi

end LerayHirschData

/-- **Whitney on the flag bundle.**  If the Chern polynomial splits into linear
factors after pullback, its coefficients are the elementary symmetric functions of
the roots.

In range this is Vieta plus the definition of the Chern classes as coefficients.
Above the rank both sides vanish: the left because the relation has degree the
rank, the right because a set of that size has no subsets of larger cardinality. -/
theorem chern_split_of_splitPoly {N F P : TopCat.{0}} (D : LerayHirschData N P)
    (proj : F ⟶ N) (r : ℕ) (hr : D.rank = r) (root : ℕ → Hmod2 F 2)
    (hsplit : D.chernPolynomial.map (TotalH.map proj)
      = ∏ l ∈ Finset.range r, (X + C (TotalH.of F 2 (root l))))
    (k : ℕ) :
    TotalH.map proj (D.chern k)
      = esymmOn (Finset.range r) (fun l => TotalH.of F 2 (root l)) k := by
  subst hr
  by_cases hk : k ≤ D.rank
  · have hcoeff : TotalH.map proj (D.chern k)
        = (D.chernPolynomial.map (TotalH.map proj)).coeff (D.rank - k) := by
      rw [Polynomial.coeff_map, D.chern_eq_coeff hk]
    rw [hcoeff, hsplit,
      Finset.prod_X_add_C_coeff _ _ (by rw [Finset.card_range]; omega), esymmOn_def]
    congr 2
    rw [Finset.card_range]
    omega
  · replace hk : D.rank < k := by omega
    have h1 : D.chern k = 0 := D.chern_eq_zero_of_lt hk
    have h2 : esymmOn (Finset.range D.rank) (fun l => TotalH.of F 2 (root l)) k = 0 := by
      rw [esymmOn_def,
        Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_range]; omega)]
      exact Finset.sum_empty
    rw [h1, h2, map_zero]

end

end CharClass
end K1Injectivity
