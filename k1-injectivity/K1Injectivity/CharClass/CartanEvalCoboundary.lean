/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CartanEvalCocycle
public import K1Injectivity.CharClass.CartanEvalMaster

/-! # The leftover term is a coboundary -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular
open K1Injectivity.Singular.AlexanderWhitney

namespace K1Injectivity.CharClass

noncomputable section

variable (compB : src singularBoundary ⟶ four)
variable (hzero : ∀ X : TopCat.{0}, (compA.app X).f 0 = (compB.app X).f 0)

/-- The value of the homotopy functional on one generator. -/
noncomputable def homVal (X : TopCat.{0}) (p q : ℕ)
    (α : singularCochainGroup (ZMod 2) X p) (β : singularCochainGroup (ZMod 2) X q)
    (n : ℕ) (m : Fin (n + 1)) (τ : singularSimplices X m.val) : ZMod 2 :=
  fourEvalF2 X p q α β (n + 1)
    (((cartanHomotopy compB hzero).s n X).hom
      (Finsupp.single (⟨m, simplexEquiv X m.val τ⟩ : WSIndex n X) (1 : GroupRingZ2)))

/-- **The homotopy cochain**, whose coboundary is the difference of the two
evaluations. -/
noncomputable def homCochain (X : TopCat.{0}) (p q : ℕ)
    (α : singularCochainGroup (ZMod 2) X p) (β : singularCochainGroup (ZMod 2) X q)
    (n : ℕ) (m : Fin (n + 1)) : singularCochainGroup (ZMod 2) X m.val :=
  cochainOfFun m.val (homVal compB hzero X p q α β n m)

theorem cochainEval_homCochain (X : TopCat.{0}) (p q : ℕ)
    (α : singularCochainGroup (ZMod 2) X p) (β : singularCochainGroup (ZMod 2) X q)
    (n : ℕ) (m : Fin (n + 1)) (τ : singularSimplices X m.val) :
    cochainEval m.val (homCochain compB hzero X p q α β n m) τ
      = fourEvalF2 X p q α β (n + 1)
          (((cartanHomotopy compB hzero).s n X).hom
            (Finsupp.single (⟨m, simplexEquiv X m.val τ⟩ : WSIndex n X) (1 : GroupRingZ2))) := by
  rw [homCochain, cochainEval_cochainOfFun]
  rfl

/-- The simplicial half of the source differential on a generator is the sum of
the faces, with the `W`-index kept. -/
theorem wDiffS_succ_eq_sum (X : TopCat.{0}) (n : ℕ) (m : Fin (n + 1))
    (σ : singularSimplices X (m.val + 1)) :
    wDiffS singularBoundary X n (Fin.succ m) (simplexEquiv X (Fin.succ m).val σ)
      = ∑ j : Fin (m.val + 2),
          Finsupp.single
            (⟨m, simplexEquiv X m.val (faceSimplex X m.val j σ)⟩ : WSIndex n X)
            (1 : GroupRingZ2) := by
  have hbd : singularBoundary.bd X m.val
        (Finsupp.single (simplexEquiv X (m.val + 1) σ) (1 : GroupRingZ2))
      = ∑ j : Fin (m.val + 2),
          Finsupp.single (simplexEquiv X m.val (faceSimplex X m.val j σ))
            (1 : GroupRingZ2) := by
    show Finsupp.mapDomain (simplexEquiv X m.val)
        (bdU GroupRingZ2 X m.val
          (Finsupp.mapDomain (simplexEquiv X (m.val + 1)).symm
            (Finsupp.single (simplexEquiv X (m.val + 1) σ) (1 : GroupRingZ2)))) = _
    rw [Finsupp.mapDomain_single, Equiv.symm_apply_apply, bdU_single,
      Finsupp.mapDomain_finsetSum]
    exact Finset.sum_congr rfl fun j _ => Finsupp.mapDomain_single
  rw [wDiffS_succ]
  show Finsupp.lmapDomain GroupRingZ2 GroupRingZ2 (fun τ => (⟨m, τ⟩ : WSIndex n X))
      (singularBoundary.bd X m.val
        (Finsupp.single (simplexEquiv X (m.val + 1) σ) (1 : GroupRingZ2))) = _
  rw [hbd, Finsupp.lmapDomain_apply, Finsupp.mapDomain_finsetSum]
  exact Finset.sum_congr rfl fun j _ => Finsupp.mapDomain_single

/-- **The leftover term of the master identity is a coboundary.** -/
theorem fourEval_s_wDiffS (X : TopCat.{0}) (p q : ℕ)
    (α : singularCochainGroup (ZMod 2) X p) (β : singularCochainGroup (ZMod 2) X q)
    (n : ℕ) (m : Fin (n + 1)) (σ : singularSimplices X (m.val + 1)) :
    fourEvalF2 X p q α β (n + 1)
        (((cartanHomotopy compB hzero).s n X).hom
          (wDiffS singularBoundary X n (Fin.succ m)
            (simplexEquiv X (Fin.succ m).val σ)))
      = cochainEval (m.val + 1)
          (cochainCoboundary (ZMod 2) X m.val
            (homCochain compB hzero X p q α β n m)) σ := by
  rw [wDiffS_succ_eq_sum X n m σ]
  refine Eq.trans
    (congrArg (fourEvalF2 X p q α β (n + 1)) (map_sum _ _ Finset.univ)) ?_
  refine Eq.trans (map_sum _ _ Finset.univ) ?_
  have hterm : ∀ j : Fin (m.val + 2),
      fourEvalF2 X p q α β (n + 1)
          (((cartanHomotopy compB hzero).s n X).hom
            (Finsupp.single
              (⟨m, simplexEquiv X m.val (faceSimplex X m.val j σ)⟩ : WSIndex n X)
              (1 : GroupRingZ2)))
        = evAt X m.val (homCochain compB hzero X p q α β n m) m.val
            (faceSimplex X m.val j σ) := by
    intro j
    rw [evAt_self, cochainEval_homCochain]
  refine Eq.trans (Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hterm j) ?_
  refine Eq.trans
    (sum_evAt_face X m.val (homCochain compB hzero X p q α β n m) m.val σ) ?_
  exact evAt_self X (m.val + 1) _ σ

end

end K1Injectivity.CharClass
