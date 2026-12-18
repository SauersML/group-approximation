import GroupApproximation.StrictCat.Poly.AnyOrientals
import GroupApproximation.StrictCat.Poly.OrientalsQuillen

/-!
# The inclusion of semi-simplicial sets into P+ is not a left Quillen equivalence

`conjecture641IsFalse` proves `Conjecture641IsFalse`, the last definition in `Conjecture.lean`: for
the orientals, in whatever way they are given, the inclusion of semi-simplicial sets into positive
polygraphs is the left adjoint in a Quillen pair, but it is not a left Quillen equivalence.
S. Henry, *Regular polygraphs and the Simpson conjecture*, arXiv:1807.02627v1, Conjecture 6.4.1,
first form, asks for one. `Conjecture.lean` lists where the definitions differ from the print
and what is cited.

*Where the parts are.* `OrientalsExist.lean`: the orientals of the library satisfy the description
in the statement. `OrientalsQuillen.lean`: for them the pair is a Quillen pair and no Quillen
equivalence. `AnyOrientals.lean`: so it is for all functors that satisfy the description. The reason
is in `PolyNotAnEquivalence.lean`: a Quillen equivalence would give a cup product of two classes of
degree 3 that is strict, and there is none.
-/

set_option autoImplicit false

namespace GeneralSimpson

/-- **The inclusion of semi-simplicial sets into positive polygraphs, by the orientals, is the left
adjoint in a Quillen pair, but it is not a left Quillen equivalence.** S. Henry, arXiv:1807.02627,
Conjecture 6.4.1, first form, asks for one. -/
theorem conjecture641IsFalse : Conjecture641IsFalse :=
  conjecture641IsFalse_of isOrientals quillenPair_and_not_conjecture641

end GeneralSimpson
