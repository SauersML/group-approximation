/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.CellCriterion
public import HenryConjecture641.StrictCat.CupOfEquivalence
public import HenryConjecture641.StrictCat.Nerve
public import HenryConjecture641.StrictCat.NerveMap
public import HenryConjecture641.StrictCat.Transfer

/-!
# A certificate is enough

**What is proved here is an implication.** `CellCertificate` (see `Pieces`) says that over every
strict cup product there is a finite cycle of pastings on which the cup product of the two classes
is 1. If this holds, then there is no strict cup product, and the Street nerve does not induce an
equivalence between the localizations of the fibrant categories and of the Kan complexes at the
trivial fibrations.

Read literally, `CellCertificate` is equivalent to `IsEmpty StrictCup`: it implies it by the first
theorem below, and if there is no strict cup product, it holds vacuously. So it is not a finite
statement by itself. What reduces it to a finite check is `cellCertificate_of_parts` together with
`exists_bars`.

`CellCertificate` itself is not proved in this file but in `BarCertificate`, with a cycle of 188
pastings. The theorem without a hypothesis is `nerveIsNotAnEquivalence` in `NotAnEquivalence`. What
it means for the general Simpson conjecture of S. Henry is said in `Statement`.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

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

end HenryConjecture641.Lib
