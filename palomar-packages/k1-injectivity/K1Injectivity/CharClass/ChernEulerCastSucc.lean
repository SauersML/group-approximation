/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleLineTriv
public import K1Injectivity.CharClass.ChernEulerEmbed
public import K1Injectivity.CharClass.LerayHirschTransport
public import K1Injectivity.CharClass.ProjectiveSpaceIterate

/-! # The first-block coordinate inclusion fixes the degree-two generator -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace CPn

open CategoryTheory
open scoped Matrix
open K1Injectivity.STW59
open K1Injectivity.CharClass.Bundle

noncomputable section

/-! ## 1. `cpEmbed` respects an equality of matrices -/

/-- Transport `cpEmbed` along an equality of the underlying matrices.  The
isometry proofs are irrelevant, so this is `subst` and `rfl`; it exists because a
dependent `congr` on `cpEmbed` is fragile. -/
theorem cpEmbed_congr {d N : ℕ} {A B : Matrix (Fin (N + 1)) (Fin (d + 1)) ℂ}
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (h : A = B) : cpEmbed A hA = cpEmbed B hB := by
  subst h
  rfl

end

end CPn
end CharClass
end K1Injectivity
