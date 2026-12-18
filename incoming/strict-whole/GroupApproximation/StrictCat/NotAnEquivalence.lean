import GroupApproximation.StrictCat.BarCertificate
import GroupApproximation.StrictCat.OfCertificate

set_option autoImplicit false

/-!
# The nerve of strict categories without identities is not an equivalence

`no_strictCup`: no strict category without identities over `EM (ℤ/2 × ℤ/2) 3` carries a strict
cocycle of degree 6 that represents the cup product of the two classes of degree 3.

`nerveIsNotAnEquivalence`: the Street nerve is defined on the localizations of the fibrant
categories and of the Kan complexes at the trivial fibrations, and it does not induce an equivalence
between them. How this is related to the general Simpson conjecture of S. Henry is said in
`Statement`.
-/

namespace Simpson

/-- **The cup product of two classes of degree 3 is not strict.** -/
theorem no_strictCup : IsEmpty StrictCup :=
  StrictCup.isEmpty_of_certificate cellCertificate

/-- **Main theorem.** The nerve takes fibrant categories without identities to Kan complexes and
trivial fibrations to trivial fibrations, but it does not induce an equivalence of the localizations
at the trivial fibrations. -/
theorem nerveIsNotAnEquivalence : NerveIsNotAnEquivalence :=
  nerveIsNotAnEquivalence_of_certificate cellCertificate

end Simpson
