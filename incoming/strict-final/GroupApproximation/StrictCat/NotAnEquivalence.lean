import GroupApproximation.StrictCat.BarCertificate
import GroupApproximation.StrictCat.CellCriterion
import GroupApproximation.StrictCat.CupOfEquivalence
import GroupApproximation.StrictCat.Nerve
import GroupApproximation.StrictCat.NerveMap
import GroupApproximation.StrictCat.Transfer

set_option autoImplicit false

/-!
# The nerve of strict categories without identities is not an equivalence

`no_strictCup`: no strict category without identities over `EM (ℤ/2 × ℤ/2) 3` carries a strict
cocycle of degree 6 that represents the cup product of the two classes of degree 3.

`nerve_not_isLocalizedEquivalence`: hence the Street nerve does not induce an equivalence between
the localizations of the fibrant categories and of the Kan complexes at the trivial fibrations. How
this is related to the general Simpson conjecture of S. Henry is said in `Statement`.

`nerveIsNotAnEquivalence`: both together with the fact that the nerve is defined on them (`Nerve`).
-/

open CategoryTheory

namespace Simpson

/-- **The cup product of two classes of degree 3 is not strict.** -/
theorem no_strictCup : IsEmpty StrictCup :=
  StrictCup.isEmpty_of_pieces hasNerveMap (transfer_of_hasNerveMap hasNerveMap) cellCriterion
    cellCertificate

/-- **The nerve is not an equivalence**, whenever it is defined on the localizations. -/
theorem nerve_not_isLocalizedEquivalence
    (hK : ∀ C : NUCat.{0}, NUCat.Fibrant C → SSSet.Kan (streetNerve.obj C))
    (hT : ∀ (C D : NUCat.{0}) (p : C ⟶ D), NUCat.TrivFib p → SSSet.TrivFib (streetNerve.map p)) :
    ¬ (nerve hK hT).IsLocalizedEquivalence := fun h =>
  (strictCup_of_equivalence hK hT h).elim no_strictCup.false

/-- **Main theorem.** The nerve takes fibrant categories without identities to Kan complexes and
trivial fibrations to trivial fibrations, but it does not induce an equivalence of the localizations
at the trivial fibrations. -/
theorem nerveIsNotAnEquivalence : NerveIsNotAnEquivalence :=
  ⟨fun _ => SSSet.kan_nerve, fun _ _ _ => SSSet.trivFib_nerve, nerve_not_isLocalizedEquivalence _ _⟩

end Simpson
