/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ChernFactorBridge
public import K1Injectivity.CharClass.ChernSliceNaturality
public import K1Injectivity.CharClass.ChernSplitRelation
public import K1Injectivity.CharClass.ParityEvenFlagCompact

/-! # `HasSplitting` for a bundle over a compact base, from the flag relation -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace Wu

open CategoryTheory
open K1Injectivity.Singular
open K1Injectivity.CharClass.Bundle
open K1Injectivity.CharClass.LH
open K1Injectivity.CharClass.LHCast

noncomputable section

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

/-- The bundle pulled back to the flag total space. -/
abbrev flagPullback (p : Bundle X ι) (r : ℕ) : Bundle (Bundle.Flag p r) ι :=
  Bundle.comap (Bundle.flagProj p r) p

theorem rank_flagPullback (p : Bundle X ι) (r : ℕ) (hrank : ∀ x, p.rank x = r)
    (w : Bundle.Flag p r) : (flagPullback p r).rank w = r :=
  hrank (Bundle.flagProj p r w)

/-- **`Wu.HasSplitting` from the flag split relation.**  Every field but the split
relation is discharged here. -/
theorem hasSplitting_of_flagSplitRelation [DecidableEq ι] [CompactSpace X] [Nonempty X]
    [Nontrivial (TotalH (TopCat.of X))]
    (p : Bundle X ι) (r : ℕ) (hr1 : 1 ≤ r) (hrank : ∀ x, p.rank x = r)
    [CompactSpace (Bundle.Flag p r)] [Nonempty (Bundle.Flag p r)]
    [Nontrivial (TotalH (TopCat.of (Bundle.Flag p r)))]
    (root : ℕ → Hmod2 (TopCat.of (Bundle.Flag p r)) 2)
    (hroot : ∀ l : ℕ, ∃ (d : ℕ) (g : TopCat.of (Bundle.Flag p r) ⟶ CPtop d)
      (h : Hmod2 (CPtop d) 2), root l = pull g 2 h)
    (hrel : (lerayHirschData_of_graded (lerayHirschGraded_compact (flagPullback p r) r
        (rank_flagPullback p r hrank) hr1)).SplitRelation r root) :
    Wu.HasSplitting (TopCat.of X)
      (lerayHirschData_of_graded (lerayHirschGraded_compact p r hrank hr1)).chern := by
  refine hasSplitting_of_splitRelation
    (lerayHirschData_of_graded (lerayHirschGraded_compact p r hrank hr1))
    (lerayHirschData_of_graded (lerayHirschGraded_compact (flagPullback p r) r
      (rank_flagPullback p r hrank) hr1))
    (cmap (Bundle.flagProj p r)) (cmap (Bundle.projComap (Bundle.flagProj p r) p))
    ?_ ?_ (flagProj_map_injective_compact p r hrank) r rfl rfl root hroot hrel
  · apply TopCat.ext
    intro z
    rfl
  · rw [TotalH.map_of]
    exact congrArg (TotalH.of (TopCat.of (Bundle.Proj (flagPullback p r))) 2)
      (LH.tautEulerOf_comap (Bundle.flagProj p r) p).symm

end

end Wu
end CharClass
end K1Injectivity
