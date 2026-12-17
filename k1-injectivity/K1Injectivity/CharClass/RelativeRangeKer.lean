/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.RelativeLES

/-! # Exactness of the pair sequence as `range = ker` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits AlgebraicTopology
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

/-- **Exactness at `H^n(X)` as an equality of submodules.**  The image of `j^*` is
the kernel of `i^*`. -/
theorem relLES_range_eq_ker (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    LinearMap.range (relToAbs (ZMod 2) X A n).hom
      = LinearMap.ker (absToSub (ZMod 2) A n).hom :=
  ((pairShortExact (ZMod 2) X A).homology_exact₂ n).moduleCat_range_eq_ker

end

end K1Injectivity.CharClass
