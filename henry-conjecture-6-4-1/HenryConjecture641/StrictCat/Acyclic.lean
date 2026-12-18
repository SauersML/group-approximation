/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.Steiner.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Complexes with zero reduced homology modulo 2

`DirCx.Acyclic K` says that the chain complex of `K`, together with the empty face in dimension
`-1`, has no cohomology with coefficients in the field with two elements. The empty complex is excluded:
with the empty face it has cohomology in dimension `-1`.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib.DirCx

/-- `K` is not empty, and every cocycle modulo 2 is a coboundary, where the constant functions on the elements of
dimension 0 count as coboundaries. All dimensions are treated at once. -/
def Acyclic (K : DirCx) : Prop :=
  Nonempty K.B ∧ ∀ c : K.B → ZMod 2, (∀ e, ∑ b, (K.d e b : ZMod 2) * c b = 0) →
    ∃ (w : K.B → ZMod 2) (t : ZMod 2),
      ∀ b, c b = ∑ a, (K.d b a : ZMod 2) * w a + if K.dim b = 0 then t else 0

end HenryConjecture641.Lib.DirCx
