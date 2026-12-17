/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.GysinPairTaut
public import K1Injectivity.CharClass.GysinRetract
public import K1Injectivity.CharClass.MayerVietorisPullAmbient

/-! # The pair condition, in the form the Gysin datum states it -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace K1Injectivity
namespace CharClass
namespace Gysin

open CategoryTheory TopologicalSpace

noncomputable section

/-- The Mayer–Vietoris restriction to the first open is a pullback along its
inclusion. -/
theorem resU_eq_pull_opIncl {X : TopCat.{0}} (U V : Opens X) (hUV : U ⊔ V = ⊤)
    (n : ℕ) (a : Hmod2 X n) :
    (mvSequence U V hUV).resU n a = pull (LH.opIncl U) n a := by
  show (mvResU U V hUV n).hom a = _
  rw [mvResU_eq_pull]
  rfl

/-- And so is the restriction to the second. -/
theorem resV_eq_pull_opIncl {X : TopCat.{0}} (U V : Opens X) (hUV : U ⊔ V = ⊤)
    (n : ℕ) (a : Hmod2 X n) :
    (mvSequence U V hUV).resV n a = pull (LH.opIncl V) n a := by
  show (mvResV U V hUV n).hom a = _
  rw [mvResV_eq_pull]
  rfl

/-- **The pair condition, for the two readings of the Gysin datum.**  The readings
differ from the Mayer–Vietoris restrictions by the retractions onto the base, which
are isomorphisms on cohomology. -/
theorem bijective_pair_cpTaut (d m : ℕ) (hm : m < d) :
    Function.Bijective
      (fun z : Hmod2 (TopCat.of (Bundle.Proj (cpTaut d).plusOne)) (2 * m + 2) =>
        (rChart (cpTaut d) (2 * m + 2) z,
          rNotZero (cpTaut d) (trace_cpTaut d) (2 * m + 2) z)) := by
  have hf : Function.Bijective
      (pull (cmap (chartEquivBase (cpTaut d)).invFun) (2 * m + 2)) :=
    (pullEquivOfHomotopyEquiv (chartEquivBase (cpTaut d)) (2 * m + 2)).symm.bijective
  have hg : Function.Bijective
      (pull (cmap (notZeroEquivBase (cpTaut d) (trace_cpTaut d)).invFun) (2 * m + 2)) :=
    (pullEquivOfHomotopyEquiv (notZeroEquivBase (cpTaut d) (trace_cpTaut d))
      (2 * m + 2)).symm.bijective
  have hcomp : ∀ z : Hmod2 (TopCat.of (Bundle.Proj (cpTaut d).plusOne)) (2 * m + 2),
      (rChart (cpTaut d) (2 * m + 2) z,
          rNotZero (cpTaut d) (trace_cpTaut d) (2 * m + 2) z)
        = Prod.map (pull (cmap (chartEquivBase (cpTaut d)).invFun) (2 * m + 2))
            (pull (cmap (notZeroEquivBase (cpTaut d) (trace_cpTaut d)).invFun) (2 * m + 2))
            ((mvSequence (chartOpens (cpTaut d)) (notZeroOpens (cpTaut d))
                (chartOpens_sup_notZeroOpens (cpTaut d))).resU (2 * m + 2) z,
              (mvSequence (chartOpens (cpTaut d)) (notZeroOpens (cpTaut d))
                (chartOpens_sup_notZeroOpens (cpTaut d))).resV (2 * m + 2) z) := by
    intro z
    rw [resU_eq_pull_opIncl, resV_eq_pull_opIncl]
    rfl
  have heq : (fun z : Hmod2 (TopCat.of (Bundle.Proj (cpTaut d).plusOne)) (2 * m + 2) =>
        (rChart (cpTaut d) (2 * m + 2) z,
          rNotZero (cpTaut d) (trace_cpTaut d) (2 * m + 2) z))
      = Prod.map (pull (cmap (chartEquivBase (cpTaut d)).invFun) (2 * m + 2))
          (pull (cmap (notZeroEquivBase (cpTaut d) (trace_cpTaut d)).invFun) (2 * m + 2))
        ∘ (fun z => ((mvSequence (chartOpens (cpTaut d)) (notZeroOpens (cpTaut d))
              (chartOpens_sup_notZeroOpens (cpTaut d))).resU (2 * m + 2) z,
            (mvSequence (chartOpens (cpTaut d)) (notZeroOpens (cpTaut d))
              (chartOpens_sup_notZeroOpens (cpTaut d))).resV (2 * m + 2) z)) :=
    funext hcomp
  rw [heq]
  exact (hf.prodMap hg).comp (bijective_resPair_cpTaut d m hm)

end

end Gysin
end CharClass
end K1Injectivity
