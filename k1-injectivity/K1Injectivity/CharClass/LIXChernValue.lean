/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXBundleModel
public import K1Injectivity.CharClass.LIXChern
public import K1Injectivity.CharClass.LIXSectionManuscript

/-! # The Chern classes on a family of constant positive rank -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace K1Injectivity
namespace CharClass

open CategoryTheory
open K1Injectivity.STW59

noncomputable section

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-- The Leray–Hirsch datum does not depend on which spelling of the rank it was
built from. -/
theorem chern_congr_rank {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {ι : Type} [Fintype ι] [DecidableEq ι] (q : Bundle X ι) {s t : ℕ} (h : s = t)
    (hs : ∀ x, q.rank x = s) (hs1 : 1 ≤ s) (ht : ∀ x, q.rank x = t) (ht1 : 1 ≤ t)
    (k : ℕ) :
    (LHCast.lerayHirschData_of_graded (LH.lerayHirschGraded_compact q s hs hs1)).chern k
      = (LHCast.lerayHirschData_of_graded (LH.lerayHirschGraded_compact q t ht ht1)).chern k := by
  subst h
  rfl

open scoped Classical in
/-- **The branch is taken** whenever the bundle has constant positive rank. -/
theorem lixChern_eq_of_rank (P : LixFamily dd) (hcont : Continuous P)
    (hproj : ∀ p, IsStarProjection (P p)) (s : ℕ) (hs1 : 1 ≤ s)
    (hs : ∀ x, (⟨P, hcont, hproj⟩ : Bundle _ _).rank x = s) (k : ℕ) :
    lixChern dd P hcont hproj k
      = TotalH.component (lixN dd) (2 * k)
          ((LHCast.lerayHirschData_of_graded
            (LH.lerayHirschGraded_compact (⟨P, hcont, hproj⟩ : Bundle _ _) s hs hs1)).chern
              k) := by
  have hex : ∃ s : ℕ, 1 ≤ s ∧ ∀ x, (⟨P, hcont, hproj⟩ : Bundle _ _).rank x = s :=
    ⟨s, hs1, hs⟩
  have hchoose : hex.choose = s := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (↥sphereOne × baseM dd))
    exact (hex.choose_spec.2 x).symm.trans (hs x)
  show dite _ _ _ = _
  rw [dite_eq_left hex]
  exact congrArg _ (chern_congr_rank _ hchoose
    hex.choose_spec.2 hex.choose_spec.1 hs hs1 k)

theorem lixChern_mappingTorus (G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ)
    (hGc : Continuous G) (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m))
    (hcont : Continuous (mappingTorus Vmat G circHoriz circHeight))
    (hproj : ∀ p, IsStarProjection (mappingTorus Vmat G circHoriz circHeight p))
    (k : ℕ) :
    lixChern dd (mappingTorus Vmat G circHoriz circHeight) hcont hproj k
      = TotalH.component (lixN dd) (2 * k)
          ((LHCast.lerayHirschData_of_graded
            (LH.lerayHirschGraded_compact
              (⟨mappingTorus Vmat G circHoriz circHeight, hcont, hproj⟩ : Bundle _ _)
              (lixRank dd) (fun x => rank_lixBundle G hGc hGu x)
              (by simp [lixRank]))).chern k) :=
  lixChern_eq_of_rank _ hcont hproj (lixRank dd) (by simp [lixRank])
    (fun x => rank_lixBundle G hGc hGu x) k

end

end CharClass
end K1Injectivity
