/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleTautPieces
public import K1Injectivity.CharClass.ChernTautRestrict
public import K1Injectivity.CharClass.CohomologyBridge
public import K1Injectivity.CharClass.CohomologyContractible
public import K1Injectivity.CharClass.LerayHirschChartClassGen
public import K1Injectivity.CharClass.ThomBridgeNatural

/-! # The tautological class vanishes on the affine chart -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TopologicalSpace
open K1Injectivity.Singular
open K1Injectivity.CharClass.Bundle

namespace K1Injectivity.CharClass

noncomputable section

open LH

set_option linter.unusedSectionVars false

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## 1. A bundle pulled back from a point has vanishing Euler class -/

/-- **A line pulled back from a point has vanishing Euler class.**  Naturality
moves the class onto the point, and `H^2` of a point is zero. -/
theorem eulerOfBundle_comap_const_eq_zero {N : ℕ} (hN : 1 ≤ N)
    (Q : Bundle Unit (Fin (N + 1))) (hQ : ∀ y, (Q y).trace = 1) :
    eulerOfBundle hN (comap (ContinuousMap.const X (() : Unit)) Q)
        (fun x => hQ ((ContinuousMap.const X (() : Unit)) x)) = 0 := by
  rw [eulerOfBundle_comap hN Q hQ (ContinuousMap.const X (() : Unit))]
  have h := cohomology_unit_isZero 2 (by omega)
  rw [ModuleCat.isZero_iff_subsingleton] at h
  have := h
  have hz : eulerOfBundle hN Q hQ = 0 := Subsingleton.elim _ _
  rw [hz, pull_zero]

/-- **A line isomorphic to the trivial one has vanishing Euler class**, at any
index it is pushed into.  The trivial line is pulled back from a point, so this
is the previous lemma once the representative is changed. -/
theorem eulerOfBundle_pushforward_eq_zero_of_trivIso {κ : Type} [Fintype κ]
    [DecidableEq κ] {N : ℕ} (hN : 1 ≤ N) (q : Bundle X κ)
    (e : BundleIso q (triv X (Fin 1))) {f : κ → Fin (N + 1)}
    (hf : Function.Injective f)
    (hfq : ∀ x, ((pushforward f hf q) x).trace = 1) :
    eulerOfBundle hN (pushforward f hf q) hfq = 0 := by
  have hg : Function.Injective (fun _ : Fin 1 => (0 : Fin (N + 1))) :=
    fun a b _ => Subsingleton.elim a b
  have htriv : ∀ y : Unit, ((triv Unit (Fin 1)) y).trace = 1 := by
    intro _
    show (1 : Matrix (Fin 1) (Fin 1) ℂ).trace = 1
    simp
  have htrX : ∀ x : X, ((triv X (Fin 1)) x).trace = 1 := by
    intro _
    show (1 : Matrix (Fin 1) (Fin 1) ℂ).trace = 1
    simp
  have hgq : ∀ x : X, ((pushforward _ hg (triv X (Fin 1))) x).trace = 1 :=
    CPn.trace_pushforward_one _ hg (triv X (Fin 1)) htrX
  rw [CPn.eulerOfBundle_pushforward_congr hN q (triv X (Fin 1)) hf hg hfq hgq e]
  exact eulerOfBundle_comap_const_eq_zero hN (pushforward _ hg (triv Unit (Fin 1)))
    (CPn.trace_pushforward_one _ hg (triv Unit (Fin 1)) htriv)

/-! ## 2. The class dies on the zero section -/

namespace LH

/-- **`ξ` restricts to zero on the zero section.** -/
theorem pull_zeroSectionProj_tautEulerOf (p : Bundle X ι) :
    pull (cmap (zeroSectionProj p)) 2 (tautEulerOf p.plusOne) = 0 := by
  have h := eulerOfBundle_comap (show 1 ≤ 1 + tautCardOf (ι ⊕ Unit) by omega)
    (pushforward (tautEmbOf (ι ⊕ Unit)) (tautEmbOf_injective (ι ⊕ Unit))
      (tautLine p.plusOne))
    (CPn.trace_pushforward_one (tautEmbOf (ι ⊕ Unit)) (tautEmbOf_injective (ι ⊕ Unit))
      (tautLine p.plusOne) (trace_tautLine p.plusOne))
    (zeroSectionProj p)
  refine h.symm.trans ?_
  exact eulerOfBundle_pushforward_eq_zero_of_trivIso
    (show 1 ≤ 1 + tautCardOf (ι ⊕ Unit) by omega)
    (comap (zeroSectionProj p) (tautLine p.plusOne)) (tautLineZeroSectionIso p)
    (tautEmbOf_injective (ι ⊕ Unit)) _

end LH

/-- The affine chart, as a map into the projectivisation. -/
def chartInclMap (p : Bundle X ι) : C(↥(chartOpensSet p), Proj p.plusOne) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

/-- The chart identification, as a map out of the total space. -/
def chartSymmMap (p : Bundle X ι) : C(Total p, ↥(chartOpensSet p)) :=
  ⟨(chartOpensHomeoTotal p).symm, (chartOpensHomeoTotal p).symm.continuous⟩

/-- `bridgeChartIncl` is the chart identification followed by the inclusion. -/
theorem bridgeChartIncl_eq (p : Bundle X ι) :
    bridgeChartIncl p = (chartInclMap p).comp (chartSymmMap p) :=
  ContinuousMap.ext fun _ => rfl

namespace LH

/-- **`ξ` restricts to zero on the affine chart**, in the subspace spelling.  The
chart's homotopy inverse is the zero section, so the restriction to the chart is
carried by an injection onto the restriction to the zero section, which is zero. -/
theorem pull_chartInclMap_tautEulerOf (p : Bundle X ι) :
    pull (cmap (chartInclMap p)) 2 (tautEulerOf p.plusOne) = 0 := by
  set e := chartOpensHomotopyEquivBase p
  have hround : ∀ a : Hmod2 (TopCat.of ↥(chartOpensSet p)) 2,
      pull (cmap e.toFun) 2 (pull (cmap e.invFun) 2 a) = a := by
    intro a
    rw [← pull_comp,
      show (cmap e.toFun ≫ cmap e.invFun) = cmap (e.invFun.comp e.toFun) from rfl,
      pull_eq_of_homotopic (f := cmap (e.invFun.comp e.toFun))
        (g := 𝟙 (TopCat.of ↥(chartOpensSet p))) e.left_inv 2 a, pull_id]
  have hmap : cmap e.invFun ≫ cmap (chartInclMap p) = cmap (zeroSectionProj p) := by
    apply TopCat.Hom.ext
    refine ContinuousMap.ext fun x => ?_
    exact chartOpensHomotopyEquivBase_invFun_apply p x
  have hzero : pull (cmap e.invFun) 2
      (pull (cmap (chartInclMap p)) 2 (tautEulerOf p.plusOne)) = 0 := by
    rw [← pull_comp, hmap]
    exact pull_zeroSectionProj_tautEulerOf p
  calc pull (cmap (chartInclMap p)) 2 (tautEulerOf p.plusOne)
      = pull (cmap e.toFun) 2
          (pull (cmap e.invFun) 2 (pull (cmap (chartInclMap p)) 2 (tautEulerOf p.plusOne))) :=
        (hround _).symm
    _ = pull (cmap e.toFun) 2 0 := by rw [hzero]
    _ = 0 := pull_zero _ _

/-- **`ξ` restricts to zero along the chart inclusion of the total space**, which
is the map `bridgeTotal` is built from. -/
theorem pull_bridgeChartIncl_tautEulerOf (p : Bundle X ι) :
    pull (cmap (bridgeChartIncl p)) 2 (tautEulerOf p.plusOne) = 0 := by
  rw [bridgeChartIncl_eq p,
    show cmap ((chartInclMap p).comp (chartSymmMap p))
      = cmap (chartSymmMap p) ≫ cmap (chartInclMap p) from rfl,
    pull_comp, pull_chartInclMap_tautEulerOf, pull_zero]

end LH

/-! ## 4. The chart inclusion lies over the base -/

/-- **The chart inclusion lies over the base.**  `chartOf` divides the matrix
entries and leaves the base point alone, so both sides read the same coordinate. -/
theorem bridgeChartIncl_comp_projMapOf (p : Bundle X ι) :
    cmap (bridgeChartIncl p) ≫ projMapOf p.plusOne = cmap (totalPi p) := by
  apply TopCat.Hom.ext
  exact ContinuousMap.ext fun _ => rfl

end

end K1Injectivity.CharClass
