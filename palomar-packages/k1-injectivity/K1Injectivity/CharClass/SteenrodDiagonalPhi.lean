/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CartanGroupRing
public import K1Injectivity.CharClass.SteenrodDiagonalTarget

/-! # Steenrod's diagonal into the target with the geometric swap action -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity
namespace CharClass
namespace Steenrod

noncomputable section

/-! ## 1. The swap on pairs -/

/-- The geometric factor swap on a pair index: exchange the two degrees and the
two simplices.  The degree constraint is re-derived, and since it is a `Prop`
nothing is transported. -/
def swapIdx {X : TopCat.{0}} {k : ℕ} (q : PairIdx X k) : PairIdx X k :=
  ⟨⟨(q.1.val.2, q.1.val.1), by have h := q.1.property; omega⟩, (q.2.2, q.2.1)⟩

@[simp] theorem swapIdx_swapIdx {X : TopCat.{0}} {k : ℕ} (q : PairIdx X k) :
    swapIdx (swapIdx q) = q := rfl

/-- The swap as an `F₂`-linear involution of the module of pairs. -/
def swapEnd (X : TopCat.{0}) (k : ℕ) : Module.End (ZMod 2) (PairIdx X k →₀ ZMod 2) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) swapIdx

@[simp] theorem swapEnd_single (X : TopCat.{0}) (k : ℕ) (q : PairIdx X k) (c : ZMod 2) :
    swapEnd X k (Finsupp.single q c) = Finsupp.single (swapIdx q) c := by
  unfold swapEnd
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem swapEnd_sq (X : TopCat.{0}) (k : ℕ) : swapEnd X k * swapEnd X k = 1 := by
  apply Finsupp.lhom_ext'
  intro q
  apply LinearMap.ext_ring
  show swapEnd X k (swapEnd X k (Finsupp.single q (1 : ZMod 2))) = Finsupp.single q 1
  rw [swapEnd_single, swapEnd_single, swapIdx_swapIdx]

/-! ## 2. The target module -/

/-- **The target of `Φ`**: the `F₂`-module on pairs, with `Λ` acting through the
geometric swap.  This is the module structure the chain-map condition needs. -/
noncomputable instance tgtModule (X : TopCat.{0}) (k : ℕ) :
    Module GroupRingZ2 (PairIdx X k →₀ ZMod 2) :=
  moduleOfInvolution (swapEnd X k) (swapEnd_sq X k)

/-- **The generator acts as the swap**, by construction.  This is the equation
that turns `(1 + t) • y = y + T y` into the low terms of the boundary identity. -/
theorem groupRingGen_smul (X : TopCat.{0}) (k : ℕ) (y : PairIdx X k →₀ ZMod 2) :
    (groupRingGen : GroupRingZ2) • y = swapEnd X k y :=
  moduleOfInvolution_smul (swapEnd X k) (swapEnd_sq X k) y

theorem one_add_gen_smul (X : TopCat.{0}) (k : ℕ) (y : PairIdx X k →₀ ZMod 2) :
    ((1 : GroupRingZ2) + groupRingGen) • y = y + swapEnd X k y := by
  rw [add_smul, one_smul, groupRingGen_smul]

/-! ## 3. The corrected diagonal -/

/-- `Φ` on a basis element, valued in the `F₂`-module of pairs.  This is the
published `phiBasis` at `Λ = ZMod 2`, moved along the carrier bridge; the
mathematics is unchanged. -/
def phiPair (X : TopCat.{0}) (k : ℕ) (b : WSIndex X k) : PairIdx X k →₀ ZMod 2 :=
  Finsupp.mapDomain (pairIndexToIdx X k) (phiBasis X (ZMod 2) b)

end

end Steenrod
end CharClass
end K1Injectivity
