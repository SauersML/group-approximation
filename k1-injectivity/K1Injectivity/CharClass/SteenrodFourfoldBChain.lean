/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodFourfoldAW
public import K1Injectivity.CharClass.SteenrodFourfoldBridge

/-! # The chain-map computation for `B`, first layer -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity
namespace CharClass
namespace Steenrod

noncomputable section

/-! ## 1. The diagonal above the dimension -/

/-- `Φ(e_i ⊗ σ)` vanishes once `i` exceeds the dimension of `σ`: an `N`-simplex
has no `(i+1)`-element set of cut points when `i > N`. -/
theorem phiAtDeg_eq_zero_of_lt (X : TopCat.{0}) (m i N : ℕ)
    (σ : singularSimplices X N) (h : N < i) : phiAtDeg X m i σ = 0 := by
  unfold phiAtDeg
  refine Finset.sum_eq_zero fun a _ => ?_
  unfold phiCell
  rw [steenrodDiag_eq_zero_of_lt i a (m - a) σ h]
  exact map_zero (cellPair X m a (m - a))

/-! ## 2. A linear map through a linear combination -/

theorem apply_linearCombination' {α M N : Type} [AddCommGroup M] [Module (ZMod 2) M]
    [AddCommGroup N] [Module (ZMod 2) N] (L : M →ₗ[ZMod 2] N) (g : α → M)
    (z : α →₀ ZMod 2) :
    L (Finsupp.linearCombination (ZMod 2) g z)
      = Finsupp.linearCombination (ZMod 2) (fun a => L (g a)) z := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]
  | single a c =>
      have h1 : Finsupp.linearCombination (ZMod 2) g (Finsupp.single a c) = c • g a := by
        simp
      have h2 : Finsupp.linearCombination (ZMod 2) (fun a => L (g a))
          (Finsupp.single a c) = c • L (g a) := by
        simp
      rw [h1, h2, map_smul]

end

end Steenrod
end CharClass
end K1Injectivity
