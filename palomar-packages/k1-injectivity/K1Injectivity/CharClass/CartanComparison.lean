/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CartanComposeA
public import K1Injectivity.CharClass.CartanEvaluation

/-! # The acyclic-models comparison of the two composites -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory
open K1Injectivity.Singular

noncomputable section

/-! ## 1. The differentials, without the projection -/

/-- The differential of the pair complex.  Stated so that nothing downstream has
to force the structure projection of `tensorFreeCx`, whose `d_d` field is a large
proof and makes `whnf` expensive. -/
theorem pairFreeCx_d (X : TopCat.{0}) (k : ℕ) :
    (pairFreeCx X).d k = tensorD (singFreeCx X) (singFreeCx X) k := rfl

/-! ## 2. The comparison data -/

variable (compB : src singularBoundary ⟶ four)
variable (hzero : ∀ X : TopCat.{0}, (compA.app X).f 0 = (compB.app X).f 0)

/-- **The comparison data of the Cartan formula.**  The source is free on the
standard simplices, the fourfold is acyclic on them, and the two composites are
natural transformations agreeing in degree zero. -/
noncomputable def cartanComparison :
    DiagonalComparison stdSimplexTop GroupRingZ2 (src singularBoundary) four where
  free := srcFree singularBoundary
  acyclic := four_acyclicOnModels
  Φ₁ := compA
  Φ₂ := compB
  agree_zero := hzero

@[simp] theorem cartanComparison_Φ₁ : (cartanComparison compB hzero).Φ₁ = compA := rfl

@[simp] theorem cartanComparison_Φ₂ : (cartanComparison compB hzero).Φ₂ = compB := rfl

/-- **The natural equivariant chain homotopy** between the two composites. -/
noncomputable def cartanHomotopy :
    NaturalHomotopy (src singularBoundary) four compA compB :=
  (cartanComparison compB hzero).homotopy

/-! ## 3. The evaluated comparison -/

/-- **The comparison, evaluated.**  A functional on the fourfold that kills
boundaries and on which the group ring acts trivially sees the two composites
differ by an explicit coboundary; the `(1 + t)` half of the source differential
contributes nothing, because a `Λ`-linear functional into a trivial-action module
kills it in characteristic two. -/
theorem cartan_eval (X : TopCat.{0}) (n : ℕ)
    {R : ModuleCat.{0} GroupRingZ2} (u : (four.obj X).X (n + 1) ⟶ R)
    (hu : (four.obj X).d (n + 2) (n + 1) ≫ u = 0)
    (htriv : ∀ r : R, (groupRingGen : GroupRingZ2) • r = r)
    (x : ((src singularBoundary).obj X).X (n + 1))
    (y z : ((src singularBoundary).obj X).X n)
    (hx : (((src singularBoundary).obj X).d (n + 1) n).hom x
      = (1 + groupRingGen) • y + z) :
    ((compA.app X).f (n + 1) ≫ u).hom x
      = ((compB.app X).f (n + 1) ≫ u).hom x
        + ((cartanHomotopy compB hzero).s n X ≫ u).hom z :=
  (cartanComparison compB hzero).eval_sub_eq X n u hu groupRingGen htriv
    two_eq_zero_groupRingZ2 x y z hx

end

end K1Injectivity.CharClass
