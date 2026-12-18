/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.SemiSimplicial.Defs
public import HenryConjecture641.StrictCat.Acyclic
public import HenryConjecture641.StrictCat.CatMathlib
public import HenryConjecture641.StrictCat.EM
public import HenryConjecture641.StrictCat.Maps
public import HenryConjecture641.StrictCat.Orientals
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism

/-!
# The nerve of a strict category without identities, and the statement about it

Definitions only; nothing is proved here.

* `streetNerve`: the functor `C ↦ Hom(O_n, C)`, where `O_n` are R. Street's orientals. They are
  defined here by the chain complexes of the simplices; that this gives Street's orientals is
  R. Steiner's Example 3.8 (arXiv:math/0403237), which is cited and not proved.
* `NerveIsNotAnEquivalence`: the nerve takes fibrant categories to Kan complexes and trivial
  fibrations to trivial fibrations, but the functor that it induces between the two localizations
  at the trivial fibrations is not an equivalence.
* `StrictCup`: a strict functor that represents the cup product of two classes of degree 3.
* `Diagram`, `Diagram.Represents`, `Diagram.CupZero`: finite diagrams of pasting shapes over a
  category, and classes on the nerve of the partially ordered set of such a diagram.

S. Henry states the general Simpson conjecture for positive polygraphs (arXiv:1807.02627, Conjecture
6.4.1). In the introduction, 1.0.1, it is described as "essentially" the statement that the model
category of non-unital infinity-categories is Quillen equivalent to that of spaces. With theorems
printed there, among them Theorem 6.2.5, Conjecture 6.4.1 would make the functor above an
equivalence. Those theorems are not proved here. That the localization of the fibrant objects at the
trivial fibrations is the homotopy category is Henry's description after 6.1.8.

The diagram behind the proof is Zhenyu Sun's: two crossing bars and the loop of interchange laws
around them. It is in *Counterexamples to homotopical pasting for positive polygraphs*, 15 December
2026, Zenodo 25218849, Theorem 1.2 and Section 4.4. Sun also computes there what strict pasting does
to the homotopy type of the diagram, after all arrows are inverted: the cofiber of the comparison
with the homotopy pushout is the sphere of dimension 6 (Theorem 1.2), the strict category has sixth
homology ℤ (Section 4.4), and its Euler characteristic is 0, where the homotopy pushout would have
-1 (Section 5). Sun uses the diagram, next to two other families of examples (Theorems 1.1 and
1.3), to answer another question: the strict category that is built freely on a positive polygraph
need not be freely built as a weak one. T. Campion (arXiv:2311.00200, abstract) calls the opposite,
for non-unital computads, Henry's conjecture.

Added here is that, because of this diagram, the nerve does not induce an equivalence, with a proof
by a cup product.

Sun has published other texts on neighbouring questions in the same days: weak units in dimension
four (Zenodo 25134091), connected homotopy 3-types (Zenodo 25335608) and the failure of pasting for
regular 4-polygraphs (Zenodo 25337574).

Strict infinity-categories with identities give all homotopy types through the Street nerve, if one
inverts all functors whose nerve is a weak equivalence (A. Gagna, arXiv:1612.04450v2, Theorem 5.6;
an equivalence of homotopy categories). The statement here is about categories without given
identities and about other weak equivalences, those of Henry's weak model structure. Its fibrant
objects have units and inverses weakly inside the category.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Opposite

namespace HenryConjecture641.Lib

/-! ## The nerve -/

/-- The Street nerve: `n ↦ Hom(O_n, C)`. -/
def streetNerve : NUCat.{0} ⥤ SSSet :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj orientals.op

/-- The nerve as a functor between the fibrant objects, compatible with trivial fibrations. -/
def nerve (hK : ∀ C : NUCat.{0}, NUCat.Fibrant C → SSSet.Kan (streetNerve.obj C))
    (hT : ∀ (C D : NUCat.{0}) (p : C ⟶ D), NUCat.TrivFib p → SSSet.TrivFib (streetNerve.map p)) :
    LocalizerMorphism NUCat.trivFib.{0} SSSet.trivFib where
  functor := SSSet.Kan.lift (NUCat.fibrant.ι ⋙ streetNerve) fun C => hK _ C.property
  map _ _ p hp := hT _ _ p.hom hp

/-- The nerve is well defined on the localizations of the fibrant objects at the trivial fibrations,
and it is not an equivalence between them. -/
def NerveIsNotAnEquivalence : Prop :=
  ∃ hK hT, ¬ (nerve hK hT).IsLocalizedEquivalence

/-! ## Strict cup products -/

section Faces

variable {E : NUCat.{0}}

/-- The face of `s` that is given by an order embedding of the vertices. -/
def faceOf {m n : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1)) (s : oriental n ⟶ E) : oriental m ⟶ E :=
  orientalMap f ≫ s

/-- The face opposite to the vertex `i`. -/
def faceAt {n : ℕ} (i : Fin (n + 2)) (s : oriental (n + 1) ⟶ E) : oriental n ⟶ E :=
  faceOf (Fin.succAboveOrderEmb i) s

/-- The face on the first four of seven vertices. -/
def front (s : oriental 6 ⟶ E) : oriental 3 ⟶ E := faceOf (Fin.castLEOrderEmb (by omega)) s

/-- The face on the last four of seven vertices. -/
def back (s : oriental 6 ⟶ E) : oriental 3 ⟶ E := faceOf (Fin.natAddOrderEmb 3) s

end Faces

/-- What an equivalence would give: a strict cocycle `q` which is, up to the coboundary of `w`, the
cup product of the two classes of degree 3 in `p`. -/
structure StrictCup where
  E : NUCat.{0}
  p : E ⟶ EM (ZMod 2 × ZMod 2) 3
  p_triv : NUCat.TrivFib p
  q : E ⟶ EM (ZMod 2) 6
  w : (oriental 5 ⟶ E) → ZMod 2
  hw : ∀ s : oriental 6 ⟶ E,
    EM.val (q.toFun (s.toFun (top 6))) =
      (EM.val (p.toFun ((front s).toFun (top 3)))).1 *
        (EM.val (p.toFun ((back s).toFun (top 3)))).2 + ∑ i : Fin 7, w (faceAt i s)

/-! ## Finite diagrams of pasting shapes -/

/-- A finite poset of acyclic (in particular non-empty) pasting shapes of dimension at most 5, with
functors to `E`. The functors between the shapes are given by chain maps; they need not be
inclusions, but may take a cell to a composite. That the one for `p ≤ p` is the identity is not
asked for; one may put the identity there, and all laws still hold. -/
structure Diagram (E : NUCat.{0}) where
  P : Type
  [fin : Fintype P]
  [ord : PartialOrder P]
  shape : P → DirCx
  good : ∀ p, (shape p).Good
  acyclic : ∀ p, (shape p).Acyclic
  low : ∀ p b, (shape p).dim b ≤ 5
  incl : ∀ {p r : P}, p ≤ r → DirCx.ChMap (shape p) (shape r)
  incl_comp : ∀ {p r s : P} (h : p ≤ r) (k : r ≤ s), (incl h).trans (incl k) = incl (h.trans k)
  map : ∀ p, (shape p).nu (good p) ⟶ E
  incl_map : ∀ {p r : P} (h : p ≤ r), (incl h).functor (good p) (good r) ≫ map r = map p

attribute [instance] Diagram.fin Diagram.ord

namespace Diagram

variable {E : NUCat.{0}} (D : Diagram E)

/-- `x` is a cochain of degree `n` on the nerve of the poset that represents the same class as the
cocycle `z` on the shapes: their difference is the coboundary of `u` in the total complex. A chain
is a strictly increasing `t : Fin (k + 1) → P`; `u k t p b` matters only for `p = t 0`. -/
structure Represents (n : ℕ) (z : ∀ p, (D.shape p).B → ZMod 2)
    (x : ∀ k, (Fin (k + 1) → D.P) → ZMod 2)
    (u : ∀ k, (Fin (k + 1) → D.P) → ∀ p, (D.shape p).B → ZMod 2) : Prop where
  zero : ∀ (t : Fin 1 → D.P) (b : (D.shape (t 0)).B), (D.shape (t 0)).dim b = n →
    z (t 0) b + (if (D.shape (t 0)).dim b = 0 then x 0 t else 0) =
      ∑ a, ((D.shape (t 0)).d b a : ZMod 2) * u 0 t (t 0) a
  succ : ∀ (k : ℕ) (t : Fin (k + 2) → D.P) (ht : StrictMono t) (b : (D.shape (t 0)).B),
    k + 1 + (D.shape (t 0)).dim b = n →
    (if (D.shape (t 0)).dim b = 0 then x (k + 1) t else 0) =
      ∑ a, ((D.shape (t 0)).d b a : ZMod 2) * u (k + 1) t (t 0) a +
      ∑ i : Fin (k + 1), u k (t ∘ i.succ.succAbove) (t 0) b +
      ∑ a, ((D.incl (ht.monotone (Fin.zero_le 1))).c b a : ZMod 2) * u k (t ∘ Fin.succ) (t 1) a

/-- The cup product of `x` and `y` in degree 3 is a coboundary on the nerve of the poset. Only `x 3`
and `y 3` occur. -/
def CupZero (x y : ∀ k, (Fin (k + 1) → D.P) → ZMod 2) : Prop :=
  ∃ w : (Fin 6 → D.P) → ZMod 2, ∀ t : Fin 7 → D.P, StrictMono t →
    x 3 (fun i => t (Fin.castLE (by omega) i)) * y 3 (fun i => t (Fin.natAdd 3 i)) =
      ∑ i : Fin 7, w (t ∘ i.succAbove)

end Diagram

namespace StrictCup

variable (S : StrictCup) (D : Diagram S.E)

/-- The first strict class on the shapes of a diagram; zero outside dimension 3. -/
def fst (p : D.P) (b : (D.shape p).B) : ZMod 2 :=
  if (D.shape p).dim b = 3 then
    (EM.val (S.p.toFun ((D.map p).toFun (DirCx.atom (D.good p) b)))).1 else 0

/-- The second strict class on the shapes of a diagram; zero outside dimension 3. -/
def snd (p : D.P) (b : (D.shape p).B) : ZMod 2 :=
  if (D.shape p).dim b = 3 then
    (EM.val (S.p.toFun ((D.map p).toFun (DirCx.atom (D.good p) b)))).2 else 0

end StrictCup

/-- Proved as `transfer_of_hasNerveMap`, from `hasNerveMap`: on every finite diagram the cup product
of the two classes vanishes, because of the strict cocycle `q`. -/
def Transfer : Prop :=
  ∀ (S : StrictCup) (D : Diagram S.E) (x y : ∀ k, (Fin (k + 1) → D.P) → ZMod 2),
    (∃ u, D.Represents 3 (S.fst D) x u) → (∃ u, D.Represents 3 (S.snd D) y u) → D.CupZero x y

end HenryConjecture641.Lib
