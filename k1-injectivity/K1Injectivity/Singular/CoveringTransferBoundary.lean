/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Singular.AlexanderWhitneyChainMapMore
public import K1Injectivity.Singular.AlexanderWhitneyFaceMapsMore
public import K1Injectivity.Singular.Chains
public import K1Injectivity.Singular.CoveringTransferChains
public import K1Injectivity.Singular.CupProductMore

/-! # The mod-2 transfer of `Sⁿ → RPⁿ` is a chain map -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory AlgebraicTopology Limits
open K1Injectivity.Singular.AlexanderWhitney

namespace K1Injectivity.Singular

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The singular mod-2 chain complex of a space, as a `ChainComplex`. By
construction `(singularChainCx X).X k = singularChainZMod2 X k`. -/
abbrev singularChainCx (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  (TopCat.toSSet.obj X).chainComplex transferCoeff

/-! ## 1. The mod-2 boundary on a basis simplex -/

/-- Morphism-level action of the simplicial face map `δ i` on a basis simplex:
the coproduct injection of `ρ` post-composed with `δ i` is the coproduct
injection of the `i`-th face `faceSimplex X k i ρ`. -/
theorem singularChainSimplicialModule_δ_ι (X : TopCat.{0}) (k : ℕ) (i : Fin (k + 2))
    (ρ : singularSimplices X (k + 1)) :
    Sigma.ι (fun (_ : singularSimplices X (k + 1)) => transferCoeff) ρ
        ≫ (singularChainSimplicialModule (ZMod 2) X).δ i
      = Sigma.ι (fun (_ : singularSimplices X k) => transferCoeff) (faceSimplex X k i ρ) := by
  simp [singularChainSimplicialModule, SimplicialObject.whiskering, Limits.sigmaConst,
    faceSimplex, SimplicialObject.δ]

/-- In a `2`-torsion abelian group the sign `(-1)^m` acts trivially. -/
theorem neg_one_zsmul_eq_self {A : Type*} [AddCommGroup A] (h2 : ∀ a : A, a + a = 0)
    (m : ℕ) (g : A) : (-1 : ℤ) ^ m • g = g := by
  have hneg : -g = g := neg_eq_of_add_eq_zero_right (h2 g)
  rcases Nat.even_or_odd m with he | ho
  · rw [he.neg_one_pow, one_zsmul]
  · rw [ho.neg_one_pow, neg_zsmul, one_zsmul, hneg]

/-- The hom-groups of the singular mod-2 chain complex are `2`-torsion. -/
theorem singularChain_add_self (X : TopCat.{0}) (k : ℕ)
    (g : transferCoeff ⟶ (singularChainCx X).X k) : g + g = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc g + g = (2 : ZMod 2) • g := by rw [two_smul]
    _ = 0 := by rw [h2, zero_smul]

/-- **Unsigned mod-2 boundary formula.** The singular differential `d` applied to
a basis simplex `ρ` is the unsigned sum of the coproduct injections of the
boundary faces of `ρ` (the signs `(-1)^i` collapse over `ZMod 2`). -/
theorem singular_d_ι (X : TopCat.{0}) (k : ℕ) (ρ : singularSimplices X (k + 1)) :
    Sigma.ι (fun (_ : singularSimplices X (k + 1)) => transferCoeff) ρ
        ≫ (singularChainCx X).d (k + 1) k
      = ∑ i : Fin (k + 2),
          Sigma.ι (fun (_ : singularSimplices X k) => transferCoeff) (faceSimplex X k i ρ) := by
  rw [show (singularChainCx X).d (k + 1) k
        = (AlternatingFaceMapComplex.obj (singularChainSimplicialModule (ZMod 2) X)).d (k + 1) k
      from rfl, AlternatingFaceMapComplex.obj_d_eq, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Preadditive.comp_zsmul, singularChainSimplicialModule_δ_ι]
  exact neg_one_zsmul_eq_self (singularChain_add_self X k) _ _

end K1Injectivity.Singular
