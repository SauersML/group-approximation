/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ChernFactorBridge
public import K1Injectivity.CharClass.ChernSplitFactor
public import K1Injectivity.CharClass.CohomologyLHRingData
public import K1Injectivity.CharClass.CupVanishIterate
public import K1Injectivity.CharClass.LerayHirschCompact

/-! # The split relation, for a bundle that is a sum of lines -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open CategoryTheory TopologicalSpace
open K1Injectivity.CharClass.Bundle
open K1Injectivity.CharClass.LH
open K1Injectivity.CharClass.CPn
open K1Injectivity.CharClass.LHCast

noncomputable section

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

def lineOpens (p q : Bundle X ι) : Opens (TopCat.of (Proj p)) :=
  ⟨lineOpenSet p q, isOpen_lineOpenSet p q⟩

/-- **Each factor vanishes on its own open set.**  The two Euler classes agree
there, and over `ZMod 2` a class plus itself is zero. -/
theorem pull_factor_eq_zero (p q : Bundle X ι) (hq : ∀ x, (q x).trace = 1) :
    pull (opIncl (lineOpens p q)) 2
        (tautEulerOf p + pull (projMapOf p) 2 (lineEulerOf q hq)) = 0 := by
  have hd : (1 : ℕ) ≤ 1 + tautCardOf ι := by omega
  have h1 : pull (opIncl (lineOpens p q)) 2 (tautEulerOf p)
      = lineEulerOf (Bundle.restrictTo (tautLine p) (lineOpenSet p q))
          (fun y => trace_tautLine p (y : Proj p)) :=
    (eulerOfBundle_comap hd
      (pushforward (tautEmbOf ι) (tautEmbOf_injective ι) (tautLine p)) _
      ⟨Subtype.val, continuous_subtypeVal⟩).symm
  have h2 : pull (opIncl (lineOpens p q)) 2 (pull (projMapOf p) 2 (lineEulerOf q hq))
      = lineEulerOf (Bundle.restrictTo (comap (projPi p) q) (lineOpenSet p q))
          (fun y => hq (projPi p (y : Proj p))) := by
    rw [← pull_comp]
    exact (eulerOfBundle_comap hd
      (pushforward (tautEmbOf ι) (tautEmbOf_injective ι) q) _
      ((projPi p).comp ⟨Subtype.val, continuous_subtypeVal⟩)).symm
  rw [pull_add, h1, h2, eulerOf_restrict_eq p q hq]
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from by decide, zero_smul]

omit [DecidableEq ι] in
/-- **The loci cover.** -/
theorem coverSup_lineOpens (p : Bundle X ι) (r : ℕ) (qf : ℕ → Bundle X ι)
    (hsum : ∀ x, p x = ∑ l ∈ Finset.range r, qf l x) :
    coverSup (fun l => lineOpens p (qf l)) r = ⊤ := by
  refine Opens.ext (Set.eq_univ_of_forall fun z => ?_)
  obtain ⟨l, hl, hz⟩ := exists_mem_lineOpenSet p r qf hsum z
  exact (Finset.le_sup (f := fun l => lineOpens p (qf l)) hl) hz

end

end CharClass
end K1Injectivity
