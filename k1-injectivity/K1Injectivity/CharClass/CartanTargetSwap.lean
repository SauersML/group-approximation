/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CartanGroupRing
public import K1Injectivity.CharClass.SteenrodDiagonalTarget

/-! # The `ℤ/2`-action on `S(X) ⊗ S(X)` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory
open K1Injectivity.Singular

noncomputable section

/-! ## 1. The swap on the index -/

/-- Exchange the two degrees. -/
def pairDegSwap {k : ℕ} (p : Steenrod.PairDeg k) : Steenrod.PairDeg k :=
  ⟨(p.val.2, p.val.1), by have := p.property; omega⟩

/-- Exchange the two factors of a pair of simplices, degrees and all. -/
def pairIdxSwap {X : TopCat.{0}} {k : ℕ} (q : Steenrod.PairIdx X k) :
    Steenrod.PairIdx X k :=
  ⟨pairDegSwap q.1, (q.2.2, q.2.1)⟩

theorem pairIdxSwap_involutive {X : TopCat.{0}} {k : ℕ} (q : Steenrod.PairIdx X k) :
    pairIdxSwap (pairIdxSwap q) = q := rfl

/-! ## 2. The swap as an involution of the free module -/

/-- The factor swap, as an endomorphism of the free `F₂`-module on pairs. -/
def pairSwap (X : TopCat.{0}) (k : ℕ) :
    Module.End (ZMod 2) (Steenrod.PairIdx X k →₀ ZMod 2) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) pairIdxSwap

theorem pairSwap_apply (X : TopCat.{0}) (k : ℕ)
    (y : Steenrod.PairIdx X k →₀ ZMod 2) :
    pairSwap X k y = Finsupp.mapDomain pairIdxSwap y := rfl

@[simp] theorem pairSwap_single (X : TopCat.{0}) (k : ℕ)
    (q : Steenrod.PairIdx X k) (c : ZMod 2) :
    pairSwap X k (Finsupp.single q c) = Finsupp.single (pairIdxSwap q) c := by
  rw [pairSwap_apply, Finsupp.mapDomain_single]

theorem pairSwap_mul_self (X : TopCat.{0}) (k : ℕ) :
    pairSwap X k * pairSwap X k = 1 := by
  apply LinearMap.ext
  intro y
  show pairSwap X k (pairSwap X k y) = y
  rw [pairSwap_apply, pairSwap_apply, ← Finsupp.mapDomain_comp]
  have h : (pairIdxSwap ∘ pairIdxSwap :
      Steenrod.PairIdx X k → Steenrod.PairIdx X k) = id :=
    funext fun q => pairIdxSwap_involutive q
  rw [h, Finsupp.mapDomain_id]

/-! ## 3. The group-ring module structure -/

/-- **The `Λ`-module structure of the target**: the generator acts by the factor
swap.  This is the structure the chain-map condition for `Φ` requires; the free
`Λ`-module on pairs is a different object and the condition is false there. -/
noncomputable abbrev pairModule (X : TopCat.{0}) (k : ℕ) :
    Module GroupRingZ2 (Steenrod.PairIdx X k →₀ ZMod 2) :=
  moduleOfInvolution (pairSwap X k) (pairSwap_mul_self X k)

end

end K1Injectivity.CharClass
