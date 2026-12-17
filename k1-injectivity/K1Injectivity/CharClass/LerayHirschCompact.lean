/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleRankCard
public import K1Injectivity.CharClass.LerayHirschChartTautGen

/-! # Leray–Hirsch for a projectivised bundle over a compact base -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory TopologicalSpace
open K1Injectivity.STW59
open K1Injectivity.CharClass.Bundle

noncomputable section

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The class identification at a trivialising chart.** -/
theorem hxi_trivOpen (q : Bundle X ι) (x₀ : X) (W : Opens (TopCat.of X)) (d : ℕ)
    (hrank : q.rank x₀ = d + 1 + 1) :
    pull (chartProdIsoOfHomeo q (trivOpen q x₀ ⊓ W) (d + 1)
          (projTrivStdOn q x₀ _ (trivInter_subset q x₀ W) (d + 1) hrank)).hom 2
        (pull (KnCP.cpSnd
          ↥((trivOpen q x₀ ⊓ W : Opens (TopCat.of X)) : Set X) (d + 1)) 2
          (cpGen (d + 1) (by omega)))
      = lhClass (projMapOf q) (tautEulerOf q) (trivOpen q x₀ ⊓ W) := by
  have hcard : d + 1 ≤ tautCardOf ι := by
    have h := rank_le_card q x₀
    rw [hrank] at h
    show d + 1 ≤ Fintype.card ι
    omega
  exact pull_prodIso_cpGen q (trivOpen q x₀ ⊓ W) (d + 1) (by omega) _
    (chartCPOf q x₀ (trivOpen q x₀ ⊓ W) (trivInter_subset q x₀ W) (d + 1) hrank) rfl
    (chartInclOf q (trivOpen q x₀ ⊓ W)) rfl hcard
    (chartTautIsoGen q x₀ (trivOpen q x₀ ⊓ W) (trivInter_subset q x₀ W) (d + 1) hrank)

/-- **Leray–Hirsch for a projectivised bundle over a compact base**, at every rank.
`H^*(P(q))` is free over `H^*(X)` on the powers of the tautological Euler class. -/
theorem lerayHirschGraded_compact [CompactSpace X] [Nonempty X]
    (q : Bundle X ι) (s : ℕ) (hs : ∀ x, q.rank x = s) (hs1 : 1 ≤ s) :
    LerayHirschGraded (projMapOf q) (tautEulerOf q) s := by
  match s, hs1 with
  | 1, _ =>
    exact lerayHirschGraded_rankOne q
      (fun x => by rw [trace_eq_rank, hs x]; norm_num) _
  | (d + 2), _ =>
    exact lerayHirschGraded_of_trivializing_cover q (projMapOf q) (tautEulerOf q) (d + 2)
      (fun x₀ W => LHOver_trivOpen q x₀ W d (hs x₀) (hxi_trivOpen q x₀ W d (hs x₀)))

end

end LH
end CharClass
end K1Injectivity
