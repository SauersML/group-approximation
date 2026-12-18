/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.AnyOrientals
public import HenryConjecture641.StrictCat.Poly.OrientalsQuillen

/-!
# The inclusion of semi-simplicial sets into P+ is not a left Quillen equivalence: the proof

For the orientals, in whatever way they are given, the inclusion of semi-simplicial sets into
positive polygraphs is the left adjoint in a Quillen pair, but it is not a left Quillen equivalence.
S. Henry, *Regular polygraphs and the Simpson conjecture*, arXiv:1807.02627v1, Conjecture 6.4.1,
first form, asks for one. `Challenge.lean` has the statement; its header lists where the definitions
differ from the print and what is cited. The definitions themselves stand in `Defs.lean` too, the
same byte for byte.

*Where the parts are.* `OrientalsExist.lean`: the orientals of the library satisfy the description
in the statement. `OrientalsQuillen.lean`: for them the pair is a Quillen pair and no Quillen
equivalence. `AnyOrientals.lean`: so it is for all functors that satisfy the description. The reason
is in `PolyNotAnEquivalence.lean`: a Quillen equivalence would give a cup product of two classes of
degree 3 that is strict, and there is none.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641

/-- **The inclusion of semi-simplicial sets into P+ is not a left Quillen equivalence.** S. Henry,
arXiv:1807.02627v1, Conjecture 6.4.1, first form, asks for one. In full: the orientals exist in P+;
and for the orientals, in whatever way they are given, the inclusion of semi-simplicial sets exists,
it is the left adjoint in a Quillen pair, and it is not a left Quillen equivalence. -/
theorem inclusion_not_quillenEquivalence :
    (∃ O c, IsOrientals O c) ∧
      ∀ O c, IsOrientals O c → ∃ _ : (R O).IsRightAdjoint,
        ModelData.IsQuillenPair SSSet.modelData Polygraph.modelData (R O).leftAdjoint (R O) ∧
          ¬ Conjecture641 O :=
  inclusion_not_quillenEquivalence_of isOrientals quillenPair_not_quillenEquivalence

end HenryConjecture641
