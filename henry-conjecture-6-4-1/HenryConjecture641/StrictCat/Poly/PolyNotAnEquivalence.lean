/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.NotAnEquivalence
public import HenryConjecture641.StrictCat.Poly.FibrantEM
public import HenryConjecture641.StrictCat.Poly.NerveKeeps
public import HenryConjecture641.StrictCat.Poly.PolyNerveOut
public import HenryConjecture641.StrictCat.Poly.Replace
public import HenryConjecture641.StrictCat.Poly.Squares
public import HenryConjecture641.StrictCat.Poly.StrictCupOfCover

/-!
# The nerve of polygraphs is not an equivalence

The nerve of polygraphs takes fibrant polygraphs to Kan complexes and acyclic fibrations to trivial
fibrations, so it induces a functor between the two localizations (`Polygraph.nerveFibrant`). This
functor is not an equivalence (`Polygraph.not_isLocalizedEquivalence`). S. Henry, arXiv:1807.02627,
Conjecture 6.4.1, says that the left adjoint of the nerve of polygraphs is a Quillen equivalence.

*Proof.* Suppose that it is an equivalence. The cup product of the two classes of degree 3 is a map
from the nerve of `EM (ℤ/2 × ℤ/2) 3` to the nerve of `EM (ℤ/2) 6`. These are also the nerves of the
polygraphs `N(EM (ℤ/2 × ℤ/2) 3)` and `N(EM (ℤ/2) 6)`, which are fibrant. So there are a polygraph
`X`, an acyclic fibration `s` from `X` to the first one and a map `f` from `X` to the second one,
such that on the nerve of `X` the class of `f` and the cup product of the classes of `s` are
cohomologous.

Let `E` be the free category on `X`. Then `s` gives a trivial fibration `p : E ⟶ EM (ℤ/2 × ℤ/2) 3`
(`Polygraph.AcyclicFib.trivFib`), and `f` gives a functor `q : E ⟶ EM (ℤ/2) 6`. The nerve of `X` is
a cover of the nerve of `E` on which `q` is the cup product of the two classes of `p`. So it is so
on the nerve of `E` (`strictCup_of_cover`). But this is impossible (`no_strictCup`).
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Opposite

namespace HenryConjecture641.Lib

namespace Polygraph

/-- The nerve as a functor from the fibrant polygraphs to the Kan complexes. It takes acyclic
fibrations to trivial fibrations. -/
def nerveFibrant : LocalizerMorphism acyclicFib.{0} SSSet.trivFib where
  functor := SSSet.Kan.lift (fibrant.{0}.ι ⋙ Polygraph.nerve) fun X => kan_nerve X.property
  map _ _ p hp := trivFib_nerve (p := p.hom) hp

/-- `N(EM A n)` as a fibrant polygraph. -/
noncomputable def fibrantEM (A : Type) [AddCommGroup A] (n : ℕ) : fibrant.{0}.FullSubcategory :=
  ⟨ofCat (EM A n), fibrant_ofCat_EM A n⟩

/-! ## The nerve of a map to `N(C)` -/

/-- The nerve of a map from `X` to `N(C)`, as a map to the nerve of `C`: it goes through the nerve
of the free category on `X`. -/
theorem toNerve_comp {X : Polygraph.{0}} {C : NUCat.{0}} (s : X ⟶ ofCat C) :
    toNerve X ≫ streetNerve.map (s.functor ≫ out C) =
      Polygraph.nerve.map s ≫ (nerveOfCat C).hom := by
  rw [nerveOfCat_hom, Functor.map_comp, ← Category.assoc, ← Category.assoc, toNerve_naturality]

/-- **The nerve of `X` is a cover of the nerve of its free category**, if `X` has an acyclic
fibration to `N(C)`. -/
theorem AcyclicFib.trivFib_toNerve {X : Polygraph.{0}} {C : NUCat.{0}} {s : X ⟶ ofCat C}
    (hs : AcyclicFib s) : SSSet.TrivFib (toNerve X ≫ streetNerve.map (s.functor ≫ out C)) := by
  rw [toNerve_comp]
  intro n
  have := trivFib_nerve hs n
  infer_instance

/-! ## The cup product -/

/-- The class of degree 6 on the nerve of the polygraph `N(EM (ℤ/2) 6)`. -/
noncomputable def classTarget (x : (Polygraph.nerve.obj (ofCat (EM (ZMod 2) 6))).obj (op ⟨6⟩)) :
    ZMod 2 :=
  SSSet.fundamental (ZMod 2) 6 ((nerveOfCat (EM (ZMod 2) 6)).hom.app (op ⟨6⟩) x)

theorem δ_classTarget :
    SSSet.δ (X := Polygraph.nerve.obj (ofCat (EM (ZMod 2) 6))) 6 classTarget = 0 :=
  SSSet.δ_pullback (nerveOfCat (EM (ZMod 2) 6)).hom (SSSet.δ_fundamental (ZMod 2) 6)

/-- The cup product of the two classes of degree 3 on the nerve of the polygraph
`N(EM (ℤ/2 × ℤ/2) 3)`. -/
noncomputable def cupSource
    (x : (Polygraph.nerve.obj (ofCat (EM (ZMod 2 × ZMod 2) 3))).obj (op ⟨6⟩)) : ZMod 2 :=
  SSSet.cupClass ((nerveOfCat (EM (ZMod 2 × ZMod 2) 3)).hom.app (op ⟨6⟩) x)

/-- The cup product is the class of a map between the nerves of the two polygraphs. -/
theorem exists_cupMap : ∃ g : Polygraph.nerve.obj (ofCat (EM (ZMod 2 × ZMod 2) 3)) ⟶
    Polygraph.nerve.obj (ofCat (EM (ZMod 2) 6)),
      ∀ x, classTarget (g.app (op ⟨6⟩) x) = cupSource x := by
  let c : streetNerve.obj (EM (ZMod 2 × ZMod 2) 3) ⟶ streetNerve.obj (EM (ZMod 2) 6) :=
    SSSet.classify SSSet.cupClass SSSet.δ_cupClass
  refine ⟨(nerveOfCat (EM (ZMod 2 × ZMod 2) 3)).hom ≫ c ≫ (nerveOfCat (EM (ZMod 2) 6)).inv,
    fun x => ?_⟩
  let y : (streetNerve.obj (EM (ZMod 2 × ZMod 2) 3)).obj (op ⟨6⟩) :=
    (nerveOfCat (EM (ZMod 2 × ZMod 2) 3)).hom.app (op ⟨6⟩) x
  have e₁ : (nerveOfCat (EM (ZMod 2) 6)).hom.app (op ⟨6⟩)
      ((nerveOfCat (EM (ZMod 2) 6)).inv.app (op ⟨6⟩) (c.app (op ⟨6⟩) y)) = c.app (op ⟨6⟩) y :=
    SSSet.app_congr (nerveOfCat (EM (ZMod 2) 6)).inv_hom_id (op ⟨6⟩) (c.app (op ⟨6⟩) y)
  have e₂ : SSSet.fundamental (ZMod 2) 6 (c.app (op ⟨6⟩) y) = SSSet.cupClass y :=
    SSSet.fundamental_classify SSSet.δ_cupClass y
  exact (congrArg (SSSet.fundamental (ZMod 2) 6) e₁).trans e₂

/-- If the class of `f` and the cup product of the two classes of the acyclic fibration `s` are
cohomologous on the nerve of `X`, then the cup product is strict. -/
theorem strictCup_of_maps {X : Polygraph.{0}} {s : X ⟶ ofCat (EM (ZMod 2 × ZMod 2) 3)}
    (hs : AcyclicFib s) (f : X ⟶ ofCat (EM (ZMod 2) 6))
    {v : (Polygraph.nerve.obj X).obj (op ⟨5⟩) → ZMod 2}
    (hv : ∀ z : (Polygraph.nerve.obj X).obj (op ⟨6⟩),
      classTarget ((Polygraph.nerve.map f).app (op ⟨6⟩) z) +
        cupSource ((Polygraph.nerve.map s).app (op ⟨6⟩) z) = SSSet.δ 5 v z) :
    Nonempty StrictCup := by
  refine strictCup_of_cover (q := f.functor ≫ out (EM (ZMod 2) 6)) hs.trivFib hs.trivFib_toNerve
    (v := v) fun z => ?_
  have e₁ := SSSet.app_congr (toNerve_comp f) (op ⟨6⟩) z
  have e₂ := SSSet.app_congr (toNerve_comp s) (op ⟨6⟩) z
  exact (congrArg₂ (· + ·) (congrArg (SSSet.fundamental (ZMod 2) 6) e₁)
    (congrArg SSSet.cupClass e₂)).trans (hv z)

/-- **If the nerve of polygraphs is an equivalence, then the cup product of the two classes of
degree 3 is strict**, up to a trivial fibration. -/
theorem strictCup_of_isLocalizedEquivalence (h : nerveFibrant.IsLocalizedEquivalence) :
    Nonempty StrictCup := by
  -- the cup product as a map between the nerves of two fibrant polygraphs
  obtain ⟨g, hg⟩ := exists_cupMap
  let g' : nerveFibrant.functor.obj (fibrantEM (ZMod 2 × ZMod 2) 3) ⟶
      nerveFibrant.functor.obj (fibrantEM (ZMod 2) 6) := ObjectProperty.homMk g
  -- it comes from a roof
  obtain ⟨X, s, f, hs, e⟩ := HenryConjecture641.Lib.exists_roof acyclicFib_pull nerveFibrant g'
  -- so two cocycles on the nerve of `X` are cohomologous
  obtain ⟨v, hv⟩ := SSSet.cohomologous_of_Q_map_eq _ _ e 5 classTarget δ_classTarget
  refine strictCup_of_maps (s := s.hom) hs f.hom (v := v) fun z => ?_
  exact (congrArg (classTarget ((Polygraph.nerve.map f.hom).app (op ⟨6⟩) z) + ·)
    (hg ((Polygraph.nerve.map s.hom).app (op ⟨6⟩) z)).symm).trans (hv z)

/-- **The nerve of polygraphs is not an equivalence** between the localization of the fibrant
polygraphs at the acyclic fibrations and the localization of the Kan complexes at the trivial
fibrations. -/
theorem not_isLocalizedEquivalence : ¬ nerveFibrant.IsLocalizedEquivalence := fun h =>
  (strictCup_of_isLocalizedEquivalence h).elim no_strictCup.false

end Polygraph

end HenryConjecture641.Lib
