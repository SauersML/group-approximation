import GroupApproximation.StrictCat.Poly.BridgePoly
import GroupApproximation.StrictCat.Poly.Mono
import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Monomorphisms of polygraphs, in the statement of the conjecture

`Conjecture.lean` takes as cofibrations of polygraphs the maps that are injective on generators, and
S. Henry, arXiv:1807.02627, 6.1.1, takes the monomorphisms. These are the same maps
(`Polygraph.mono_iff`). This is `Simpson.Polygraph.mono_iff`, carried over by the equivalence of
`BridgePoly.lean`.
-/

set_option autoImplicit false

open CategoryTheory

namespace GeneralSimpson

universe u

namespace Polygraph

variable {L M : Polygraph.{u}}

/-- **The monomorphisms are the maps that are injective on generators.** -/
theorem mono_iff (i : L ⟶ M) : Mono i ↔ Cofibration i := by
  have h : toLib.{u}.IsEquivalence := libEquiv.{u}.isEquivalence_inverse
  exact (toLib.mono_map_iff_mono i).symm.trans Simpson.Polygraph.mono_iff

/-- **The class of cofibrations in the statement is that of the monomorphisms.** -/
theorem cof_eq_monomorphisms :
    modelData.{u}.cof = MorphismProperty.monomorphisms Polygraph.{u} := by
  ext L M i
  exact (mono_iff i).symm

end Polygraph

end GeneralSimpson
