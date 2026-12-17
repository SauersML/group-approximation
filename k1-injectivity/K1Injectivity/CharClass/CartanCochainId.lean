/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CartanMasterEval

/-! # The Cartan formula, at cochain level -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

/-- Composite A evaluated on a basis element, with the total degree and the
source index carried as parameters. -/
theorem fourEval_compA_single' (X : TopCat.{0}) (p q : ℕ)
    (α : singularCochainGroup (ZMod 2) X p) (β : singularCochainGroup (ZMod 2) X q)
    (k j : ℕ) (hk : p + q + (p + q) = k) (hj : j ≤ p + q)
    (i : Fin (k + 1)) (hi : j + (p + q) = i.val)
    (σ : singularSimplices X i.val) :
    fourEvalF2 X p q α β k
        (((compA.app X).f k).hom
          (Finsupp.single (⟨i, simplexEquiv X i.val σ⟩ : WSIndex k X) (1 : GroupRingZ2)))
      = cochainEval i.val
          (cochainCast hi (sqCochain (p + q) j (cochainCup p q α β))) σ := by
  subst hk
  obtain ⟨iv, ihv⟩ := i
  cases hi
  refine Eq.trans (fourEval_compA_single X p q α β j hj σ) ?_
  exact congrArg (fun γ => cochainEval (j + (p + q)) γ σ) (cochainCast_rfl _).symm

/-- **The Cartan formula at cochain level**, evaluated on a simplex.  The square
of the cup product is the sum of the cup products of the two squares, plus a
coboundary. -/
theorem cartan_cochainEval (X : TopCat.{0}) (p q : ℕ)
    (α : singularCochainGroup (ZMod 2) X p) (β : singularCochainGroup (ZMod 2) X q)
    (hα : cochainCoboundary (ZMod 2) X p α = 0)
    (hβ : cochainCoboundary (ZMod 2) X q β = 0)
    (n j d e : ℕ) (hn : n + 1 = p + q + (p + q)) (hj : j ≤ p + q)
    (hd : d + 1 = j + (p + q)) (he : d + 1 + e = n + 1) (hdn : d < n + 1)
    (σ : singularSimplices X (d + 1)) :
    cochainEval (d + 1)
        (cochainCast hd.symm (sqCochain (p + q) j (cochainCup p q α β))) σ
      = (∑ j' ∈ Finset.range (e + 1),
          evAt X (p + p - j' + (q + q - (e - j')))
            (cochainCup (p + p - j') (q + q - (e - j'))
              (cochainCupI j' p p (p + p - j') α α)
              (cochainCupI (e - j') q q (q + q - (e - j')) β β)) (d + 1) σ)
        + cochainEval (d + 1)
            (cochainCoboundary (ZMod 2) X d
              (homCochain Steenrod.compBNat compA_eq_compBNat_zero X p q α β n
                ⟨d, hdn⟩)) σ := by
  have hmaster := cartan_master X p q α β hα hβ n ⟨d, hdn⟩ σ
  rw [fourEval_compA_single' X p q α β (n + 1) j hn.symm hj
      (Fin.succ (⟨d, hdn⟩ : Fin (n + 1))) hd.symm σ,
    compB_single_eq X (n + 1) (Fin.succ (⟨d, hdn⟩ : Fin (n + 1))) σ,
    show n + 1 - (Fin.succ (⟨d, hdn⟩ : Fin (n + 1))).val = e from by
      simp only [Fin.val_succ]
      omega,
    ] at hmaster
  exact hmaster.trans
    (congr_arg₂ (· + ·) (fourEvalF2_compBGen' p q α β (n + 1) e (d + 1) he σ) rfl)

end

end K1Injectivity.CharClass
