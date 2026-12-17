/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ChernEulerIso

/-! # Composing a classifying map with a coordinate embedding leaves the Euler class alone -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace CPn

open CategoryTheory
open K1Injectivity.CharClass.Bundle

noncomputable section

/-- The iterated coordinate embedding fixes the degree-two generator. -/
theorem pull_cpEmbed_iterMat_cpGen (a k : ℕ) (ha : 1 ≤ a) :
    pull (cmap (cpEmbed (iterMat a k) (iterMat_isometry a k))) 2
        (cpGen (a + k) (by omega))
      = cpGen a ha := by
  rw [← cpInclIter_eq_cmap_cpEmbed]
  exact pull_cpInclIter_cpGen a ha k

/-- **Composing a classifying map with the iterated coordinate embedding leaves the
Euler class alone.**  This is what makes pushing two bundles into a common larger
index free in cohomology. -/
theorem eulerClass_cpEmbed_iterMat {X : TopCat.{0}} (a k : ℕ) (ha : 1 ≤ a)
    (g : X ⟶ CPtop a) :
    eulerClass (cpGen (a + k) (by omega))
        (g ≫ cmap (cpEmbed (iterMat a k) (iterMat_isometry a k)))
      = eulerClass (cpGen a ha) g := by
  rw [eulerClass, eulerClass, pull_comp, pull_cpEmbed_iterMat_cpGen a k ha]

end

end CPn
end CharClass
end K1Injectivity
