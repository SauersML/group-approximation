/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CartanSourceFunctor
public import K1Injectivity.CharClass.SteenrodChainMapHom

/-! # Naturality of the diagonal, and of the target -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits AlgebraicTopology Simplicial SimplexCategory
open K1Injectivity.Singular
open K1Injectivity.Singular.AlexanderWhitney

namespace K1Injectivity
namespace CharClass
namespace Steenrod

noncomputable section

/-! ## 1. The pushforward on the target -/

/-- Pushing a pair index forward along a map of spaces: the bidegree is
untouched, both simplices move. -/
def pairIdxPush {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) (q : PairIdx X k) : PairIdx Y k :=
  ⟨q.1, (pushSimplex f q.1.val.1 q.2.1, pushSimplex f q.1.val.2 q.2.2)⟩

/-- The pushforward on the target module, `F₂`-linearly. -/
def pairPushLin (X Y : TopCat.{0}) (f : X ⟶ Y) (k : ℕ) :
    (PairIdx X k →₀ ZMod 2) →ₗ[ZMod 2] (PairIdx Y k →₀ ZMod 2) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (pairIdxPush f k)

theorem pairPushLin_single {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) (q : PairIdx X k)
    (c : ZMod 2) :
    pairPushLin X Y f k (Finsupp.single q c) = Finsupp.single (pairIdxPush f k q) c := by
  unfold pairPushLin
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem swapEnd_pairPushLin {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ)
    (z : PairIdx X k →₀ ZMod 2) :
    pairPushLin X Y f k (swapEnd X k z) = swapEnd Y k (pairPushLin X Y f k z) := by
  unfold pairPushLin swapEnd
  rw [Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
    Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-! ## 2. Commuting with the swap is `Λ`-linearity -/

/-- **The criterion.**  An `F₂`-linear map between two target modules that
commutes with their swaps is linear over the whole group ring.  Only two of the
three cases of the induction carry content, and the scalar case is trivial
because `ZMod 2` has two elements, so no scalar-tower instance is needed. -/
theorem smul_of_swap {X Y : TopCat.{0}} {j k : ℕ}
    (F : (PairIdx X j →₀ ZMod 2) →ₗ[ZMod 2] (PairIdx Y k →₀ ZMod 2))
    (hF : ∀ z, F (swapEnd X j z) = swapEnd Y k (F z)) (c : GroupRingZ2)
    (z : PairIdx X j →₀ ZMod 2) : F (c • z) = c • F z := by
  refine MonoidAlgebra.induction_on
    (motive := fun c : GroupRingZ2 => F (c • z) = c • F z) c ?_ ?_ ?_
  · intro m
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd m) with hm | hm
    · have hm1 : m = 1 := by
        show Multiplicative.ofAdd (Multiplicative.toAdd m) = Multiplicative.ofAdd (0 : ZMod 2)
        rw [hm]
      have hone : (MonoidAlgebra.of (ZMod 2) (Multiplicative (ZMod 2)) m : GroupRingZ2) = 1 := by
        rw [hm1, map_one]
      rw [hone, one_smul, one_smul]
    · have hm1 : m = Multiplicative.ofAdd (1 : ZMod 2) := by
        show Multiplicative.ofAdd (Multiplicative.toAdd m) = Multiplicative.ofAdd (1 : ZMod 2)
        rw [hm]
      have hgen : (MonoidAlgebra.of (ZMod 2) (Multiplicative (ZMod 2)) m : GroupRingZ2)
          = groupRingGen := by
        rw [hm1]
        rfl
      rw [hgen, groupRingGen_smul, groupRingGen_smul]
      exact hF z
  · intro c₁ c₂ h₁ h₂
    rw [add_smul, map_add, h₁, h₂, add_smul]
  · intro r c hc
    rcases zmod2_eq_zero_or_one r with hr | hr
    · rw [hr, zero_smul]
      simp
    · rw [hr, one_smul]
      exact hc

theorem pairPushLin_smul {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) (c : GroupRingZ2)
    (z : PairIdx X k →₀ ZMod 2) :
    pairPushLin X Y f k (c • z) = c • pairPushLin X Y f k z :=
  smul_of_swap (pairPushLin X Y f k) (swapEnd_pairPushLin f k) c z

/-! ## 4. The diagonal is natural -/

theorem phiPair_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) (b : WSIndex X k) :
    Finsupp.mapDomain (pairIdxPush f k) (phiPair X k b) = phiPair Y k (wsPush f k b) := by
  have hfun : (pairIdxPush f k ∘ pairIndexToIdx X k)
      = (pairIndexToIdx Y k ∘ pairPush f k) := rfl
  unfold phiPair
  rw [← Finsupp.mapDomain_comp, hfun, Finsupp.mapDomain_comp,
    phiBasis_naturality f (ZMod 2) b]

theorem wsOfHom_srcMapIdx {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ)
    (b : Σ n : Fin (k + 1), stdSimplexTop n.val ⟶ X) :
    wsOfHom Y k (srcMapIdx f k b) = wsPush f k (wsOfHom X k b) := rfl

theorem PhiHom_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) (y : WTensorSMod X k) :
    pairPushLin X Y f k (PhiHom X k y)
      = PhiHom Y k (Finsupp.lmapDomain GroupRingZ2 GroupRingZ2 (srcMapIdx f k) y) := by
  classical
  refine Finsupp.induction_linear y ?_ ?_ ?_
  · simp
  · intro u v hu hv
    rw [map_add, map_add, hu, hv, map_add]
    exact (map_add (PhiHom Y k) _ _).symm
  · intro b c
    rw [PhiHom_single, pairPushLin_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      PhiHom_single, wsOfHom_srcMapIdx]
    exact congrArg (fun z => c • z) (phiPair_naturality f k (wsOfHom X k b))

end

end Steenrod
end CharClass
end K1Injectivity
