import GroupApproximation.StrictCat.CellCriterion
import GroupApproximation.StrictCat.CupOfEquivalence
import GroupApproximation.StrictCat.Nerve
import GroupApproximation.StrictCat.NerveMap
import GroupApproximation.StrictCat.Transfer

set_option autoImplicit false

/-!
# A certificate is enough

`CellCertificate` (see `Pieces`) is a finite cycle of pastings over every strict cup product, on
which the cup product of the two classes is 1. If there is one, then the cup product is not strict,
and the Street nerve does not induce an equivalence between the localizations of the fibrant
categories and of the Kan complexes at the trivial fibrations. The certificate itself is in
`BarCertificate`.
-/

open CategoryTheory

namespace Simpson

/-- A certificate excludes strict cup products. -/
theorem StrictCup.isEmpty_of_certificate (h : CellCertificate) : IsEmpty StrictCup :=
  StrictCup.isEmpty_of_pieces hasNerveMap (transfer_of_hasNerveMap hasNerveMap) cellCriterion h

/-- Without strict cup products the nerve is not an equivalence, whenever it is defined on the
localizations. -/
theorem nerve_not_isLocalizedEquivalence_of_isEmpty (h₀ : IsEmpty StrictCup)
    (hK : ∀ C : NUCat.{0}, NUCat.Fibrant C → SSSet.Kan (streetNerve.obj C))
    (hT : ∀ (C D : NUCat.{0}) (p : C ⟶ D), NUCat.TrivFib p → SSSet.TrivFib (streetNerve.map p)) :
    ¬ (nerve hK hT).IsLocalizedEquivalence := fun h =>
  (strictCup_of_equivalence hK hT h).elim h₀.false

/-- A certificate shows that the nerve is not an equivalence. -/
theorem nerveIsNotAnEquivalence_of_certificate (h : CellCertificate) : NerveIsNotAnEquivalence :=
  ⟨fun _ => SSSet.kan_nerve, fun _ _ _ => SSSet.trivFib_nerve,
    nerve_not_isLocalizedEquivalence_of_isEmpty (StrictCup.isEmpty_of_certificate h) _ _⟩

end Simpson
