/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ProjectiveSpaceCover
public import K1Injectivity.CharClass.ProjectiveSpaceRing

/-! # The mod-2 Euler class of a line bundle -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open CategoryTheory

/-- **The mod-2 Euler class** of the line bundle classified by `f`, relative to a
chosen degree-2 class `hgen` on the target projective space. -/
noncomputable def eulerClass {X : TopCat.{0}} {d : ℕ} (hgen : Hmod2 (CPtop d) 2) (f : X ⟶ CPtop d) :
    Hmod2 X 2 :=
  pull f 2 hgen

/-- **Naturality.**  Pulling a line bundle back along `g` pulls its Euler class
back along `g`. -/
theorem eulerClass_comp {X Y : TopCat.{0}} {d : ℕ} (hgen : Hmod2 (CPtop d) 2)
    (g : X ⟶ Y) (f : Y ⟶ CPtop d) :
    eulerClass hgen (g ≫ f) = pull g 2 (eulerClass hgen f) :=
  pull_comp g f 2 hgen

end CharClass
end K1Injectivity
