/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleTautPieces
public import K1Injectivity.CharClass.CohomologyShapes
public import K1Injectivity.CharClass.GysinRetract
public import K1Injectivity.CharClass.LerayHirschChartClass

/-! # The tautological class on the two pieces -/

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

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## 1. The two sections, as single morphisms -/

/-- The chart's section into `P(p ⊕ 1)`. -/
def chartSectionProj (p : Bundle X ι) :
    TopCat.of X ⟶ TopCat.of (Bundle.Proj p.plusOne) :=
  cmap (chartEquivBase p).invFun ≫ LH.opIncl (chartOpens p)

/-- The complement's section into `P(p ⊕ 1)`. -/
def notZeroSectionProj (p : Bundle X ι) (hp : ∀ x, (p x).trace = 1) :
    TopCat.of X ⟶ TopCat.of (Bundle.Proj p.plusOne) :=
  cmap (notZeroEquivBase p hp).invFun ≫ LH.opIncl (notZeroOpens p)

theorem rChart_eq (p : Bundle X ι) (k : ℕ)
    (z : Hmod2 (TopCat.of (Bundle.Proj p.plusOne)) k) :
    rChart p k z = pull (chartSectionProj p) k z :=
  (pull_comp _ _ k z).symm

theorem rNotZero_eq (p : Bundle X ι) (hp : ∀ x, (p x).trace = 1) (k : ℕ)
    (z : Hmod2 (TopCat.of (Bundle.Proj p.plusOne)) k) :
    rNotZero p hp k z = pull (notZeroSectionProj p hp) k z :=
  (pull_comp _ _ k z).symm

/-! ## 2. Both readings are multiplicative over the base -/

theorem rChart_cup (p : Bundle X ι) (k : ℕ) (b : Hmod2 (TopCat.of X) k)
    (t : Hmod2 (TopCat.of (Bundle.Proj p.plusOne)) 2) :
    rChart p (k + 2) (cup (pull (gysinProj p) k b) t) = cup b (rChart p 2 t) := by
  have h1 : rChart p (k + 2) (cup (pull (gysinProj p) k b) t)
      = cup (rChart p k (pull (gysinProj p) k b)) (rChart p 2 t) := by
    simp only [rChart_eq, pull_cup]
  rw [h1, rChart_pull]

theorem rNotZero_cup (p : Bundle X ι) (hp : ∀ x, (p x).trace = 1) (k : ℕ)
    (b : Hmod2 (TopCat.of X) k) (t : Hmod2 (TopCat.of (Bundle.Proj p.plusOne)) 2) :
    rNotZero p hp (k + 2) (cup (pull (gysinProj p) k b) t)
      = cup b (rNotZero p hp 2 t) := by
  have h1 : rNotZero p hp (k + 2) (cup (pull (gysinProj p) k b) t)
      = cup (rNotZero p hp k (pull (gysinProj p) k b)) (rNotZero p hp 2 t) := by
    simp only [rNotZero_eq, pull_cup]
  rw [h1, rNotZero_pull]

/-! ## 3. The chart's section is the zero section -/

/-- **The chart's section is the zero section.**

It is *not* definitional here, because the homotopy equivalence is assembled from
`Homeomorph.symm`s and `symm.symm` does not reduce.  So it is taken as a hypothesis
until that lemma lands, at which point every use below is discharged in one line. -/
def IsZeroSectionChart (p : Bundle X ι) : Prop :=
  chartSectionProj p = cmap (Bundle.zeroSectionProj p)

/-! ## 4. The tautological class dies on the chart -/

/-- **The tautological class dies on the chart.**  Pulled back along the zero section
the tautological line is constant, so its classifying map is constant and factors
through a point, which has no `H²`.

Everything here is proved; the only input is the identification of the chart's
section with the zero section. -/
theorem rChart_tautEuler [Nonempty X] (p : Bundle X ι) (hsec : IsZeroSectionChart p) :
    rChart p 2 (LH.tautEuler p) = 0 := by
  classical
  have hqt : ∀ x, ((Bundle.pushforward (LH.tautEmb ι) (LH.tautEmb_injective ι)
      (Bundle.comap (Bundle.zeroSectionProj p) (Bundle.tautLine p.plusOne))) x).trace = 1 :=
    fun x => CPn.trace_pushforward_one (LH.tautEmb ι) (LH.tautEmb_injective ι) _
      (fun y => Bundle.trace_tautLine p.plusOne (Bundle.zeroSectionProj p y)) x
  have hstep : rChart p 2 (LH.tautEuler p)
      = eulerOfBundle (show 1 ≤ 1 + LH.tautCard ι by omega)
          (Bundle.pushforward (LH.tautEmb ι) (LH.tautEmb_injective ι)
            (Bundle.comap (Bundle.zeroSectionProj p) (Bundle.tautLine p.plusOne))) hqt := by
    rw [rChart_eq, hsec, LH.tautEuler, ← eulerOfBundle_comap]
    rfl
  rw [hstep]
  refine eulerOfBundle_eq_zero_of_factors (show 1 ≤ 1 + LH.tautCard ι by omega) _ hqt
    (P := TopCat.of PUnit) (cmap ⟨fun _ => PUnit.unit, continuous_const⟩)
    (cmap (ContinuousMap.const PUnit
      (Bundle.classifyOne _ hqt (Classical.arbitrary X)))) ?_ ?_
  · exact TopCat.hom_ext (ContinuousMap.ext fun _ => Subtype.ext rfl)
  · exact fun a => (hasPointCohomology_of_contractible PUnit).2 2 (by omega) a

end

end Gysin
end CharClass
end K1Injectivity
