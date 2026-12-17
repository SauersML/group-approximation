/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CartanFourfold
public import K1Injectivity.CharClass.SteenrodFourfoldAW

/-! # The first composite, `A = (Φ₀ ⊗ Φ₀) ∘ Φ` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity
namespace CharClass
namespace Steenrod

noncomputable section

/-! ## 1. `Φ₀` and `Φ₀ ⊗ Φ₀` as chain maps -/

/-- **The Alexander–Whitney diagonal as a chain map** `S(X) → S(X) ⊗ S(X)`. -/
noncomputable def awHom (X : TopCat.{0}) : FreeCxHom (singFreeCx X) (pairFreeCx X) where
  f k := awDiag X k
  comm k u := by
    show awDiag X k (bdU (ZMod 2) X k u)
        = tensorD (singFreeCx X) (singFreeCx X) k (awDiag X (k + 1) u)
    rw [tensorD_eq_dTgt]
    exact (dTgt_awDiag X k u).symm

/-- `Φ₀ ⊗ Φ₀`, from the pair complex to the fourfold. -/
noncomputable def awPairHom (X : TopCat.{0}) : FreeCxHom (pairFreeCx X) (fourFreeCx X) :=
  tenFreeCxHom (awHom X) (awHom X)

/-- `Φ₀ ⊗ Φ₀` carries the factor swap of the pair to the **block** swap of the
fourfold.  This is where `(13)(24)` rather than `(12)(34)` comes from. -/
theorem awPairHom_swap (X : TopCat.{0}) (k : ℕ) (z : PairIdx X k →₀ ZMod 2) :
    (awPairHom X).f k (swapEnd X k z)
      = tenSwap (pairFreeCx X) k ((awPairHom X).f k z) :=
  tenHom_tenSwap (awHom X) k z

theorem awPairHom_smul (X : TopCat.{0}) (k : ℕ) (c : GroupRingZ2)
    (z : PairIdx X k →₀ ZMod 2) :
    (awPairHom X).f k (c • z) = c • (awPairHom X).f k z :=
  galAlgHom_comm (swapEnd X k) (swapEnd_sq X k)
    (tenSwap (pairFreeCx X) k) (tenSwap_mul_self (pairFreeCx X) k)
    ((awPairHom X).f k) (awPairHom_swap X k) c z

/-- `Φ₀ ⊗ Φ₀` as a map of modules over the group ring. -/
noncomputable def awPairLambda (X : TopCat.{0}) (k : ℕ) :
    (PairIdx X k →₀ ZMod 2) →ₗ[GroupRingZ2]
      (TensorIdx (pairFreeCx X) (pairFreeCx X) k →₀ ZMod 2) where
  toFun := (awPairHom X).f k
  map_add' u v := map_add _ u v
  map_smul' c z := awPairHom_smul X k c z

/-! ## 2. The composite -/

/-- **The first composite of the Cartan comparison**, `(Φ₀ ⊗ Φ₀) ∘ Φ`, as a map
of modules over the group ring. -/
noncomputable def compA (X : TopCat.{0}) (k : ℕ) :
    WTensorSMod X k →ₗ[GroupRingZ2]
      (TensorIdx (pairFreeCx X) (pairFreeCx X) k →₀ ZMod 2) :=
  (awPairLambda X k).comp (PhiHom X k)

@[simp] theorem compA_apply (X : TopCat.{0}) (k : ℕ) (y : WTensorSMod X k) :
    compA X k y = (awPairHom X).f k (PhiHom X k y) := rfl

/-! ## 3. The degree-zero value -/

/-- `x ⊗ x ⊗ x ⊗ x`, written as `Φ₀(x) ⊗ Φ₀(x)`: the value both composites take
on `e₀ ⊗ x`, and the reason the acyclic-models uniqueness applies to them. -/
def fourDiagZero (X : TopCat.{0}) (σ : singularSimplices X 0) :
    TensorIdx (pairFreeCx X) (pairFreeCx X) 0 →₀ ZMod 2 :=
  tenElt (pairFreeCx X) (pairFreeCx X) (⟨(0, 0), rfl⟩ : PairDeg 0)
    (phiZero X 0 σ) (phiZero X 0 σ)

theorem awPairHom_phiZero_zero (X : TopCat.{0}) (σ : singularSimplices X 0) :
    (awPairHom X).f 0 (phiZero X 0 σ) = fourDiagZero X σ := by
  rw [phiZero_degree_zero]
  show tenHom (awHom X) (awHom X) 0
      (Finsupp.single (⟨⟨(0, 0), rfl⟩, (σ, σ)⟩ : PairIdx X 0) 1) = _
  rw [tenHom_single, one_smul]
  show tenElt (pairFreeCx X) (pairFreeCx X) (⟨(0, 0), rfl⟩ : PairDeg 0)
      (awDiag X 0 (Finsupp.single σ 1)) (awDiag X 0 (Finsupp.single σ 1)) = _
  rw [awDiag_single_one]
  rfl

/-- **The degree-zero normalisation.**  `A(e₀ ⊗ x) = x ⊗ x ⊗ x ⊗ x`. -/
theorem compA_zero (X : TopCat.{0})
    (φ : stdSimplexTop (0 : Fin (0 + 1)).val ⟶ X) :
    compA X 0 (Finsupp.single (⟨0, φ⟩ : Σ n : Fin (0 + 1), stdSimplexTop n.val ⟶ X) 1)
      = fourDiagZero X ((simplexEquiv X 0).symm φ) := by
  show (awPairHom X).f 0 (PhiHom X 0 (Finsupp.single (⟨0, φ⟩ : Σ n : Fin (0 + 1), stdSimplexTop n.val ⟶ X) 1)) = _
  rw [PhiHom_single, one_smul]
  have hz : phiPair X 0 (wsOfHom X 0 ⟨0, φ⟩)
      = phiZero X 0 ((simplexEquiv X 0).symm φ) := phiPair_last X 0 _
  rw [hz]
  exact awPairHom_phiZero_zero X _

/-! ## 4. Naturality -/

theorem singHom_single {X Y : TopCat.{0}} (f : X ⟶ Y) (a : ℕ)
    (x : singularSimplices X a) :
    (singHom f).f a (Finsupp.single x (1 : ZMod 2))
      = Finsupp.single (pushSimplex f a x) 1 := by
  show Finsupp.mapDomain (pushSimplex f a) (Finsupp.single x (1 : ZMod 2)) = _
  exact Finsupp.mapDomain_single

/-- The two
presentations agree because a decomposable of two singles is a single.

`singFreeCx` is a plain `def`, so `rw` with a lemma whose left side mentions
`A.ι` cannot see that the index type is a type of simplices; everything below is
therefore `calc` closed by `exact`, and the only rewrites are with closed
equations. -/
theorem pairHom_f_eq {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) :
    (pairHom f).f k = pairPushLin X Y f k := by
  apply Finsupp.lhom_ext'
  intro q
  apply LinearMap.ext_ring
  obtain ⟨⟨⟨a, b⟩, hab⟩, x, y⟩ := q
  show (pairHom f).f k
      (Finsupp.single (⟨⟨(a, b), hab⟩, (x, y)⟩ : PairIdx X k) (1 : ZMod 2))
    = pairPushLin X Y f k
      (Finsupp.single (⟨⟨(a, b), hab⟩, (x, y)⟩ : PairIdx X k) (1 : ZMod 2))
  calc (pairHom f).f k
        (Finsupp.single (⟨⟨(a, b), hab⟩, (x, y)⟩ : PairIdx X k) (1 : ZMod 2))
      = tenElt (singFreeCx Y) (singFreeCx Y) (⟨(a, b), hab⟩ : PairDeg k)
          ((singHom f).f a (Finsupp.single x 1))
          ((singHom f).f b (Finsupp.single y 1)) :=
        (tenHom_single (singHom f) (singHom f) k
          (⟨⟨(a, b), hab⟩, (x, y)⟩ : PairIdx X k) 1).trans (one_smul _ _)
    _ = tenElt (singFreeCx Y) (singFreeCx Y) (⟨(a, b), hab⟩ : PairDeg k)
          (Finsupp.single (pushSimplex f a x) 1)
          (Finsupp.single (pushSimplex f b y) 1) := by
        -- `exact`-terminated on purpose: whether `rw` would close this itself
        -- depends on whether `singFreeCx` is reducible, so relying on its
        -- trailing `rfl` would make this proof break either way round.
        exact (congrArg (fun w => tenElt (singFreeCx Y) (singFreeCx Y)
              (⟨(a, b), hab⟩ : PairDeg k) w ((singHom f).f b (Finsupp.single y 1)))
            (singHom_single f a x)).trans
          (congrArg (tenElt (singFreeCx Y) (singFreeCx Y) (⟨(a, b), hab⟩ : PairDeg k)
              (Finsupp.single (pushSimplex f a x) 1)) (singHom_single f b y))
    _ = Finsupp.single
          (⟨⟨(a, b), hab⟩, (pushSimplex f a x, pushSimplex f b y)⟩ : PairIdx Y k) 1 :=
        tenElt_single_single (singFreeCx Y) (singFreeCx Y) _ _ _
    _ = pairPushLin X Y f k
          (Finsupp.single (⟨⟨(a, b), hab⟩, (x, y)⟩ : PairIdx X k) 1) :=
        (pairPushLin_single f k (⟨⟨(a, b), hab⟩, (x, y)⟩ : PairIdx X k) 1).symm

end

end Steenrod
end CharClass
end K1Injectivity
