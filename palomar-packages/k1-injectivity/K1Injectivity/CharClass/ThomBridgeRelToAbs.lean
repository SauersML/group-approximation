/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.RelativeSubspaceIso
public import K1Injectivity.CharClass.ThomBridgeChartHom
public import K1Injectivity.CharClass.ThomBridgeTotalNatural

/-! # The bridge commutes with `relToAbs` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TopologicalSpace
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

open ThomChernDeg RelativeSupport

set_option linter.unusedSectionVars false

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `pull` is the ambient pullback of a map of pairs, on the nose. -/
theorem pull_eq_absPull {Z W : TopCat.{0}} (f : Z ⟶ W) (n : ℕ) (a : Hmod2 W n) :
    pull f n a = (absPull f n).hom a := rfl

/-- **The bridge commutes with `relToAbs`.**  The relative-to-absolute image of a
class of the vector-bundle pair is the restriction to the affine chart of the
relative-to-absolute image of the class it becomes on the projectivisation pair.

Two applications of `relToAbs_naturality`: one along the chart inclusion, whose
`relPullback` is `bridgeChart` by `bridgeChart_hom_eq`, and one along the
identity of `P(p ⊕ 1)`, whose ambient pullback is the identity. -/
theorem relToAbs_bridgeTotal [CompactSpace X] [T2Space X] (p : Bundle X ι) (n : ℕ)
    (u : ↥(relCohomology (ZMod 2) (TopCat.of (Bundle.Total p))
      ((Subtype.val : Bundle.Total p → X × (ι → ℂ)) ⁻¹' Bundle.puncturedSet p) n)) :
    (relToAbs (ZMod 2) (TopCat.of (Bundle.Total p))
        ((Subtype.val : Bundle.Total p → X × (ι → ℂ)) ⁻¹' Bundle.puncturedSet p) n).hom u
      = pull (cmap (bridgeChartIncl p)) n
          ((relToAbs (ZMod 2) (TopCat.of (Bundle.Proj p.plusOne))
            (Set.range (Bundle.projIncl p)) n).hom (bridgeTotal p n u)) := by
  have hA : ∀ v ∈ ((Subtype.val : Bundle.Total p → X × (ι → ℂ)) ⁻¹'
        Bundle.puncturedSet p),
      (ConcreteCategory.hom (cmap (bridgeChartIncl p))) v
        ∈ ((Gysin.notZeroOpens p : Opens (TopCat.of (Bundle.Proj p.plusOne)))
          : Set (Bundle.Proj p.plusOne)) := by
    intro v hv
    have hmem : (((Bundle.chartOpensHomeoTotal p)
        ((Bundle.chartOpensHomeoTotal p).symm v) : Bundle.Total p) : X × (ι → ℂ))
        ∈ Bundle.puncturedSet p := by
      rw [(Bundle.chartOpensHomeoTotal p).apply_symm_apply]
      exact hv
    exact (Bundle.chartOpensHomeoTotal_mem_puncturedSet p
      ((Bundle.chartOpensHomeoTotal p).symm v)).mp hmem
  have hid := (bridgeChart p n).inv_hom_id
  have hu : ((bridgeChart p n).hom).hom ((bridgeChart p n).inv.hom u) = u := by
    have h := congrArg (fun t => t.hom u) hid
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      ModuleCat.hom_id, LinearMap.id_coe, id_eq] at h
    exact h
  -- square one: the chart inclusion
  have hsq1 := relToAbs_naturality (ZMod 2) (cmap (bridgeChartIncl p)) hA n
  have hnat1 := congrArg (fun t => t.hom ((bridgeChart p n).inv.hom u)) hsq1
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hnat1
  rw [bridgeChart_hom_eq p n hA] at hu
  rw [hu] at hnat1
  -- square two: the identity of `P(p ⊕ 1)`, shrinking the subspace
  have hsq2 := relToAbs_naturality (ZMod 2) (𝟙 (TopCat.of (Bundle.Proj p.plusOne)))
    (A := (Set.range (Bundle.projIncl p) : Set ↥(TopCat.of (Bundle.Proj p.plusOne))))
    (B := ((Gysin.notZeroOpens p : Opens (TopCat.of (Bundle.Proj p.plusOne)))
      : Set (Bundle.Proj p.plusOne)))
    (fun _ hx => range_projIncl_subset_notZero p hx) n
  have hnat2 := congrArg (fun t => t.hom ((bridgeChart p n).inv.hom u)) hsq2
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    absPull_id_apply] at hnat2
  -- Join the two squares inside the hypothesis, never inside the goal: rewriting
  -- the goal with `hnat2` has to abstract over the map-of-pairs proof carried by
  -- `relPullback`, and the abstraction is not type-correct at `instances`
  -- transparency.  Rewriting `hnat1` instead touches no dependent argument.
  rw [hnat2] at hnat1
  rw [pull_eq_absPull, bridgeTotal_apply]
  exact hnat1.symm

end

end K1Injectivity.CharClass
