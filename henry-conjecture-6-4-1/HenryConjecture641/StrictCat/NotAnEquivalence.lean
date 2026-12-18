/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.BarCertificate
public import HenryConjecture641.StrictCat.OfCertificate

/-!
# The nerve of strict categories without identities is not an equivalence

`no_strictCup`: if `E` is a strict category without identities and `p : E ⟶ EM (ℤ/2 × ℤ/2) 3` is a
trivial fibration, then no strict cocycle of degree 6 on `E` represents the cup product of the two
classes of degree 3 given by `p`.

`nerveIsNotAnEquivalence`: the Street nerve is defined on the localizations of the fibrant
categories and of the Kan complexes at the trivial fibrations, and it does not induce an equivalence
between them. How this is related to the general Simpson conjecture of S. Henry is said in
`Statement`.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

/-- **The cup product of the two universal classes of degree 3 is not strict.** -/
theorem no_strictCup : IsEmpty StrictCup :=
  StrictCup.isEmpty_of_certificate cellCertificate

/-- **Main theorem.** The nerve takes fibrant categories without identities to Kan complexes and
trivial fibrations to trivial fibrations, but it does not induce an equivalence of the localizations
at the trivial fibrations. -/
theorem nerveIsNotAnEquivalence : NerveIsNotAnEquivalence :=
  nerveIsNotAnEquivalence_of_certificate cellCertificate

end HenryConjecture641.Lib
