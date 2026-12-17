/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ChernSplitRelation

/-! # The split relation with the hypotheses restricted to the range -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity.CharClass

open CategoryTheory TopologicalSpace
open K1Injectivity.CharClass.Bundle
open K1Injectivity.CharClass.LH
open K1Injectivity.CharClass.CPn
open K1Injectivity.CharClass.LHCast

noncomputable section

/-! ## 1. The iteration, restricted -/

variable {X : TopCat.{0}}

/-- The induction, with the vanishing hypothesis only below `r`. -/
theorem exists_prod_vanishing_on_coverSup_lt (U : ℕ → Opens X) (d : ℕ) (hd : 0 < d)
    (a : ℕ → Hmod2 X d) (r : ℕ) (ha : ∀ l, l < r → pull (opIncl (U l)) d (a l) = 0) :
    ∀ k : ℕ, k < r → ∃ (m : ℕ) (c : Hmod2 X m), 0 < m ∧
      (∏ l ∈ Finset.range (k + 1), TotalH.of X d (a l)) = TotalH.of X m c ∧
      pull (opIncl (coverSup U (k + 1))) m c = 0 := by
  intro k
  induction k with
  | zero =>
      intro hk
      refine ⟨d, a 0, hd, ?_, ?_⟩
      · rw [Finset.prod_range_one]
      · rw [coverSup_one]
        exact ha 0 hk
  | succ k ih =>
      intro hk
      obtain ⟨m, c, hm, hprod, hvan⟩ := ih (by omega)
      refine ⟨m + d, cup c (a (k + 1)), by omega, ?_, ?_⟩
      · rw [Finset.prod_range_succ, hprod, TotalH.of_mul]
      · exact pull_cup_eq_zero_of_eq_sup (coverSup U (k + 1)) (U (k + 1))
          (coverSup U (k + 1 + 1)) (coverSup_succ U (k + 1)) (by omega) c (a (k + 1))
          hvan (ha (k + 1) hk)

/-- **A product over a finite open cover vanishes**, with the vanishing hypothesis
only below `r`. -/
theorem prod_eq_zero_of_cover_lt (U : ℕ → Opens X) (r : ℕ) (hr : 0 < r)
    (hcov : coverSup U r = ⊤) (d : ℕ) (hd : 0 < d) (a : ℕ → Hmod2 X d)
    (ha : ∀ l, l < r → pull (opIncl (U l)) d (a l) = 0) :
    (∏ l ∈ Finset.range r, TotalH.of X d (a l)) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  obtain ⟨m, c, _hm, hprod, hvan⟩ :=
    exists_prod_vanishing_on_coverSup_lt U d hd a (k + 1) ha k (by omega)
  rw [hcov] at hvan
  rw [hprod, eq_zero_of_pull_opIncl_top hvan, map_zero]

/-! ## 2. The split relation, restricted -/

variable {Y : Type} [TopologicalSpace Y] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The split relation**, with the trace hypothesis only below the rank and the
roots taken as a parameter.  This is the form a flag family supplies, and the form
a family that is zero off the range supplies. -/
theorem splitRelation_of_sum_lt [CompactSpace Y] [Nonempty Y]
    (p : Bundle Y ι) (r : ℕ) (hr1 : 1 ≤ r) (hrank : ∀ x, p.rank x = r)
    (qf : ℕ → Bundle Y ι) (hq : ∀ l, l < r → ∀ x, (qf l x).trace = 1)
    (hsum : ∀ x, p x = ∑ l ∈ Finset.range r, qf l x)
    (root : ℕ → Hmod2 (TopCat.of Y) 2)
    (hroot : ∀ l, ∀ hl : l < r, root l = lineEulerOf (qf l) (hq l hl)) :
    LerayHirschData.SplitRelation
      (lerayHirschData_of_graded (lerayHirschGraded_compact p r hrank hr1)) r root := by
  show (∏ l ∈ Finset.range r,
      (TotalH.of (TopCat.of (Proj p)) 2 (tautEulerOf p)
        + TotalH.map (projMapOf p) (TotalH.of (TopCat.of Y) 2 (root l)))) = 0
  have hfac : ∀ l : ℕ,
      (TotalH.of (TopCat.of (Proj p)) 2 (tautEulerOf p)
        + TotalH.map (projMapOf p) (TotalH.of (TopCat.of Y) 2 (root l)))
      = TotalH.of (TopCat.of (Proj p)) 2
          (tautEulerOf p + pull (projMapOf p) 2 (root l)) := by
    intro l
    rw [TotalH.map_of, map_add]
  rw [Finset.prod_congr rfl (fun l (_ : l ∈ Finset.range r) => hfac l)]
  refine prod_eq_zero_of_cover_lt (fun l => lineOpens p (qf l)) r hr1
    (coverSup_lineOpens p r qf hsum) 2 (by omega) _ ?_
  intro l hl
  rw [hroot l hl]
  exact pull_factor_eq_zero p (qf l) (hq l hl)

end

end K1Injectivity.CharClass
