import GroupApproximation.StrictCat.Poly.BridgeLocal
import GroupApproximation.StrictCat.Poly.BridgePoly
import GroupApproximation.StrictCat.Poly.BridgeSSet
import GroupApproximation.StrictCat.Poly.PolyNotAnEquivalence

/-!
# The nerve in the statement is not the right adjoint of a Quillen equivalence

Let `O` be a functor from the semi-simplex category to the polygraphs of the statement, and suppose
that `X ↦ Hom(O, X)` is the nerve of polygraphs of the library, up to isomorphism. Then this functor
is not the right adjoint of a Quillen equivalence (`not_isQuillenEquivalence`). S. Henry,
arXiv:1807.02627, Conjecture 6.4.1, says that it is one if `O` is the functor of the orientals.

*Proof.* The polygraphs of the statement and those of the library form equivalent categories, with
the same fibrant objects and the same acyclic fibrations, and the same is true of semi-simplicial
sets. So a Quillen equivalence would make the nerve of the library an equivalence between the
localizations of the fibrant objects. But it is not one
(`Simpson.Polygraph.not_isLocalizedEquivalence`).
-/

set_option autoImplicit false

open CategoryTheory

namespace GeneralSimpson

/-- `ofLib` is an equivalence of categories. -/
instance : Polygraph.ofLib.{0}.IsEquivalence :=
  inferInstanceAs Polygraph.libEquiv.{0}.functor.IsEquivalence

/-- **The nerve is not the right adjoint of a Quillen equivalence**, whatever its left adjoint. -/
theorem not_isQuillenEquivalence {O : SemiSimplexCategory ⥤ Polygraph.{0}}
    (n : Polygraph.ofLib ⋙ R O ≅ Simpson.Polygraph.nerve) {L : SSSet ⥤ Polygraph.{0}}
    (adj : L ⊣ R O) :
    ¬ ModelData.IsQuillenEquivalence SSSet.modelData Polygraph.modelData adj := fun ⟨_, H⟩ =>
  Simpson.Polygraph.not_isLocalizedEquivalence
    (ModelData.isLocalizedEquivalence_of_onFibrant
      (𝟭 SSSet) (fun _ => SSSet.fibrant_iff_kan)
      (fun _ _ _ => ⟨fun h => SSSet.trivFib_of_rlp h.2, SSSet.acyclic_of_trivFib⟩)
      Polygraph.ofLib (fun X => (Polygraph.fibrant_toLib_iff (Polygraph.ofLib.obj X)).symm)
      (fun _ _ _ => ⟨fun h => Polygraph.acyclicFib_toLib h.2, Polygraph.acyclicFib_ofLib⟩)
      Simpson.Polygraph.nerveFibrant
      (Functor.isoWhiskerLeft Simpson.Polygraph.fibrant.ι n) H)

end GeneralSimpson
