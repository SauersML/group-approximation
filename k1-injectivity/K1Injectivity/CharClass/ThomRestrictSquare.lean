/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyKunnethHemi
public import K1Injectivity.CharClass.CohomologyLHRestrict
public import K1Injectivity.CharClass.ThomChernDegreewise
public import K1Injectivity.CharClass.ThomFreeDegreewise

/-! # The restriction of a pair, in Leray–Hirsch coordinates -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

namespace ThomChernDeg

open LH

set_option linter.unusedSectionVars false

variable {X P : TopCat.{0}}

/-- **The restriction of the pair, in Leray–Hirsch coordinates.**  The first `r`
coefficients are carried across unchanged, and the top one is folded into them by
the Chern relation on the subspace, which is exactly `ThomDeg.restrictMap` at
`g i = γ_{r-i} ⌣ ·`.

The ambient Leray–Hirsch instance is not a hypothesis: the statement is about what
an ambient combination restricts to, not about which classes such combinations
reach. -/
theorem absToSub_sum_lhTerm (Z : Set P)
    (π : P ⟶ X) (π' : TopCat.of Z ⟶ X) (hπ : sInclusion Z ≫ π = π')
    (ξ : Hmod2 P 2) (ξ' : Hmod2 (TopCat.of Z) 2) (hξ : pull (sInclusion Z) 2 ξ = ξ')
    {r : ℕ} (L' : LerayHirschGraded π' ξ' r)
    (a : (i : Fin (r + 1)) → Hmod2 X (2 * r - 2 * (i : ℕ))) :
    (absToSub (ZMod 2) Z (2 * r)).hom
        (∑ i : Fin (r + 1), lhTerm π ξ (2 * r) (i : ℕ) (a i))
      = ∑ i : Fin r, lhTerm π' ξ' (2 * r) (i : ℕ)
          (ThomDeg.restrictMap (R := ZMod 2)
            (M := fun i : Fin (r + 1) => Hmod2 X (2 * r - 2 * (i : ℕ)))
            (fun i => chernMul L' i) a i) := by
  have hterm : ∀ i : Fin (r + 1),
      pull (sInclusion Z) (2 * r) (lhTerm π ξ (2 * r) (i : ℕ) (a i))
        = lhTerm π' ξ' (2 * r) (i : ℕ) (a i) :=
    fun i => LHCast.pull_lhTerm (sInclusion Z) π π' hπ ξ ξ' hξ (2 * r) (i : ℕ) (a i)
  have hlast : lhTerm π' ξ' (2 * r) ((Fin.last r : Fin (r + 1)) : ℕ) (a (Fin.last r))
      = ∑ i : Fin r, lhTerm π' ξ' (2 * r) (i : ℕ) (chernMul L' i (a (Fin.last r))) :=
    lhTerm_top_eq_sum L' (a (Fin.last r))
  rw [absToSub_eq_cohPullback, cohPullback_apply_eq, pull_sum]
  simp only [hterm]
  rw [Fin.sum_univ_castSucc, hlast, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact (lhTerm_add π' ξ' (2 * r) (i : ℕ) (a i.castSucc)
    (chernMul L' i (a (Fin.last r)))).symm

end ThomChernDeg

end

end K1Injectivity.CharClass
