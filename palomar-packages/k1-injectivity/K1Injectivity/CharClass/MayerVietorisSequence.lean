/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.MayerVietorisElement
public import K1Injectivity.CharClass.ProjectiveSpaceCohomology

/-! # The Mayer–Vietoris sequence, packaged -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory TopologicalSpace
open K1Injectivity.Singular

noncomputable section

variable {X : TopCat.{0}}

/-- **The Mayer–Vietoris sequence of a two-element open cover**, in the form
`ProjectiveSpaceCohomology` consumes. -/
def mvSequence (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    MVSequence X (mvU U) (mvU V) (mvInter U V) where
  resU n := (mvResU U V hUV n).hom.toAddMonoidHom
  resV n := (mvResV U V hUV n).hom.toAddMonoidHom
  resWU n := (mvResWU U V hUV n).hom.toAddMonoidHom
  resWV n := (mvResWV U V hUV n).hom.toAddMonoidHom
  δ n := (mvDelta U V hUV n).hom.toAddMonoidHom
  exact_X n x := mvExactX U V hUV n x
  exact_sum n a b := mvExactSum U V hUV n a b
  exact_W n w := mvExactW U V hUV n w

end

end K1Injectivity.CharClass
