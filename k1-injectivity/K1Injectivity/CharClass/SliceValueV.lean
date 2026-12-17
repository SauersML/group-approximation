/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ParityEvenVSlice
public import K1Injectivity.CharClass.SliceHomogeneous
public import K1Injectivity.CharClass.SliceReindex
public import K1Injectivity.CharClass.SliceRoots
public import K1Injectivity.CharClass.SliceVGenerator

/-! # The value of the Chern classes of `V` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open CategoryTheory
open K1Injectivity.STW59
open K1Injectivity.CharClass.Bundle
open K1Injectivity.CharClass.LH
open K1Injectivity.CharClass.LHCast

noncomputable section

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-- Equal bundles have equal Euler classes; the trace proofs are irrelevant. -/
theorem lineEulerOf_congr {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]
    [DecidableEq ι] {L L' : Bundle X ι} (h : L = L')
    (hL : ∀ x, (L x).trace = 1) (hL' : ∀ x, (L' x).trace = 1) :
    lineEulerOf L hL = lineEulerOf L' hL' := by
  subst h
  rfl

/-- The roots of `V`, as the Euler classes of the flat family. -/
def vRootE (dd : Fin ℓ → ℕ) (l : ℕ) : Hmod2 (TopCat.of (baseY dd)) 2 :=
  lineEulerOf (vLineFlatBundle dd l) (fun y => trace_vLineFlatBundle dd l y)

/-- At an index coming from the block type, the root is the block's Euler class. -/
theorem vRootE_equiv (dd : Fin ℓ → ℕ) (k : Fin 3 ⊕ HBlk dd) :
    vRootE dd ((vIndexEquiv dd k : Fin (lixRank dd)) : ℕ)
      = lineEulerOf (vLineYBundle k) (fun y => trace_vLineY k y) := by
  refine lineEulerOf_congr ?_ _ _
  refine congrArg vLineYBundle ?_
  have hlt : ((vIndexEquiv dd k : Fin (lixRank dd)) : ℕ) < lixRank dd :=
    (vIndexEquiv dd k).isLt
  have h : (⟨((vIndexEquiv dd k : Fin (lixRank dd)) : ℕ) % lixRank dd,
      Nat.mod_lt _ (lixRank_pos dd)⟩ : Fin (lixRank dd)) = vIndexEquiv dd k :=
    Fin.ext (Nat.mod_eq_of_lt hlt)
  rw [h]
  exact (vIndexEquiv dd).symm_apply_apply k

/-- **The value of the Chern classes of `V`.** -/
theorem vSliceValue_sliceGen (dd : Fin ℓ → ℕ) (hdd : ∀ j, 0 < dd j)
    [CompactSpace (baseY dd)] [Nonempty (baseY dd)] :
    VSliceValue dd (sliceGen dd hdd) := by
  intro q
  set D := lerayHirschData_of_graded
    (lerayHirschGraded_compact (vBundleY dd) (lixRank dd)
      (rank_vBundleY_lixRank dd) (lixRank_pos dd)) with hD
  -- the split relation, at the Euler-class roots
  have hrel : D.SplitRelation (lixRank dd) (vRootE dd) :=
    splitRelation_V dd (vRootE dd) (fun _ _ => rfl)
  -- the factorisation
  have hsplit := D.splitPoly_of_splitRelation D (𝟙 _) (𝟙 _) (by simp) (by simp)
    (lixRank dd) rfl rfl (vRootE dd) hrel
  -- the Chern class is the elementary symmetric function of the roots
  have hchern : D.chern q
      = esymmOn (Finset.range (lixRank dd))
          (fun l => TotalH.of (TopCat.of (baseY dd)) 2 (vRootE dd l)) q := by
    have h := chern_split_of_splitPoly D (𝟙 _) (lixRank dd) rfl (vRootE dd) hsplit q
    rwa [ThomChern.totalMap_id] at h
  -- the slice polynomial's coefficient is the same symmetric function
  have hcoeff : (sliceClass (Finset.univ : Finset (Fin ℓ)) (sliceGen dd hdd) dd).coeff q
      = esymmOn (Finset.range (lixRank dd))
          (fun l => TotalH.of (TopCat.of (baseY dd)) 2 (vRootE dd l)) q := by
    rw [← coeff_prod_one_add_C_mul_X,
      prod_range_of_equiv (lixRank dd) (vIndexEquiv dd)
        (fun k => 1 + Polynomial.C (TotalH.of (TopCat.of (baseY dd)) 2
          (lineEulerOf (vLineYBundle k) (fun y => trace_vLineY k y))) * Polynomial.X)
        (fun l => 1 + Polynomial.C (TotalH.of (TopCat.of (baseY dd)) 2
          (vRootE dd l)) * Polynomial.X)
        (fun k => by rw [vRootE_equiv]),
      prod_blocks_eq_sliceClass dd (sliceGen dd hdd) _
        (fun i => by rw [lineEulerOf_vLineY_inl dd i, map_zero])
        (fun b => sliceGen_eq_root dd hdd b)]
  -- assemble
  show TotalH.of (TopCat.of (baseY dd)) (2 * q)
      (TotalH.component (TopCat.of (baseY dd)) (2 * q) (D.chern q)) = _
  rw [hchern, hcoeff, of_component_esymmOn]

end

end CharClass
end K1Injectivity
