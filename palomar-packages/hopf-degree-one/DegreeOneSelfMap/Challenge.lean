/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Is every self-map of degree one of a closed manifold injective on the fundamental group?

R. Kirby (ed.), *Problems in low-dimensional topology* (1995), Problem 5.26, credited there to Hopf:

> Given a closed, orientable `M^m`, is every map `f : M → M` of degree `±1` a homotopy equivalence?

According to J.-C. Hausmann (*Geometric Hopfian and non-Hopfian situations*, 1987), Hopf raised the
question whether such a map is injective on the fundamental group around 1931.
`smoothDegreeOneAnswer` answers this part with no, in every dimension from 10 on.

The printed question was answered before us, with no, by A. Henriksson (*Degree-one self-maps of
closed manifolds from one-sided inverses*, 26 November 2026, doi 10.5281/zenodo.24571309), with maps
that are isomorphisms on the fundamental group.  `not_kirbyProblem526` states this answer; here it
follows from `smoothDegreeOneAnswer`.

`exists_manifold_of_selfDomination` is the step from complexes to manifolds, for every finite
connected simplicial complex `X`.  It is Henriksson's Proposition 3, there in every dimension from
`2 d + 2` on, where `d` is the dimension of `X`.  If `r, s : X → X` and `r ∘ s` is homotopic to the
identity, then `r` sits inside a self-map `f` of degree `±1` of a closed manifold, here in every
dimension from `2 v + 2` on, where `v` is the number of vertices of `X`.  So if `r` is not a
homotopy equivalence, neither is `f`; and if `r` is not injective on the fundamental group, neither
is `f`.

`exists_selfDomination` is a step of the proof that is of use by itself.  D. Kołodziejczyk
(*Polyhedra for which every homotopy domination over itself is a homotopy equivalence*,
arXiv:1411.1032, 2014) asks:

> Is it true that each homotopy domination of a polyhedron over itself is a homotopy equivalence?

That is: if `r, s : X → X` and `r ∘ s` is homotopic to the identity, is `r` a homotopy equivalence?
That the answer is no follows from the counterexample to Kaplansky's direct finiteness conjecture
(OpenAI, 23 September 2026), by an argument of Henriksson (Proposition 2) that is not formalized
here.  Here `r` moreover is not injective on the fundamental group.

## Vocabulary

Singular homology, the fundamental group, homotopy equivalences, smooth manifolds and simplicial
complexes are Mathlib's.

* *Closed manifold*: compact, Hausdorff, locally homeomorphic to `ℝⁿ`; so there is no boundary.
* *Orientable*: `H_n(M; ℤ)` is isomorphic to `ℤ`.  For closed connected manifolds this is equivalent
  to the usual definition (A. Hatcher, *Algebraic Topology*, Theorem 3.26).
* *Degree one*: `f` is the identity on `H_n(M; ℤ)`.  *Degree `±1`*: `f` is an isomorphism on it.
* *Polyhedron*: `X.space`, the union of the simplices of a finite simplicial complex `X` in
  some `ℝᵈ`.  In Kołodziejczyk's paper too, polyhedra are finite and connected.

## Scope, mismatches and limitations

* We add *connected*, which the printed question on manifolds does not say.  It does not say
  topological or smooth either: `KirbyProblem526` is about topological manifolds, and
  `smoothDegreeOneAnswer` gives smooth ones.
* The number 10 comes from the construction.  Nothing is said about smaller dimensions.  In
  dimensions 0, 1 and 2 every such map is a homotopy equivalence (well known, not proved here).
* Kirby's list splits the problem, after Hausmann: (A) is `f` injective on the fundamental group;
  (B) if so, is `f` an isomorphism on `H_*(M; ℤ[π₁(M)])`.  The maps here fail (A).  For (B) see
  Henriksson.
* The dimension of the simplicial complex in `exists_selfDomination` is not stated.  So nothing is
  said about complexes of dimension 2, the case that the paper is mostly about.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and `formalization.yaml`.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `DegreeOneSelfMap/Challenge.lean` and `DegreeOneSelfMap/Solution.lean`)

set_option autoImplicit false

namespace DegreeOneSelfMap

open CategoryTheory
open scoped Manifold ContDiff

/-- Singular homology in degree `n` with integer coefficients. -/
noncomputable abbrev Homology (n : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X)

/-- The map induced on singular homology by a continuous map. -/
noncomputable abbrev homologyMap (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Homology n X ⟶ Homology n Y :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom f)

/-- `M` is a closed connected orientable topological manifold of dimension `n`. -/
structure IsClosedOrientableManifold (n : ℕ) (M : Type) [TopologicalSpace M] : Prop where
  compact : CompactSpace M
  hausdorff : T2Space M
  connected : ConnectedSpace M
  charts : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
  orientable : Nonempty (Homology n M ≅ ModuleCat.of ℤ ℤ)

/-- `f` is a homotopy equivalence. -/
def IsHomotopyEquivalence {M : Type} [TopologicalSpace M] (f : C(M, M)) : Prop :=
  ∃ e : ContinuousMap.HomotopyEquiv M M, e.toFun = f

/-- The question: is every self-map of degree `±1` of a closed connected orientable manifold a
homotopy equivalence? -/
def KirbyProblem526 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M], IsClosedOrientableManifold n M →
    ∀ f : C(M, M), IsIso (homologyMap n f) → IsHomotopyEquivalence f

-- END SHARED BLOCK

/-- In every dimension `n ≥ 10` there are a closed connected orientable smooth manifold `M` and a
map `f : M → M` of degree one that is not injective on the fundamental group, and so is not a
homotopy equivalence. -/
theorem smoothDegreeOneAnswer (n : ℕ) (hn : 10 ≤ n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)),
      IsClosedOrientableManifold n M ∧
        (∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M) ∧
          homologyMap n f = 𝟙 (Homology n M) ∧
            (∃ x : M, ¬ Function.Injective (FundamentalGroup.map f x)) ∧
              ¬ IsHomotopyEquivalence f := by
  sorry

/-- The answer to Problem 5.26 of Kirby's list, as printed, is no.  This was answered first by
A. Henriksson (26 November 2026). -/
theorem not_kirbyProblem526 : ¬ KirbyProblem526 := by
  sorry

/-- Let `X` be a finite connected simplicial complex with `v` vertices, and let `r, s : X → X` be
maps such that `r ∘ s` is homotopic to the identity.  Then in every dimension `n ≥ 2 v + 2` there
are a closed connected orientable smooth manifold `M` and a map `f : M → M` of degree `±1`, whose
square has degree one, such that `M` contains `X` as a retract up to homotopy (`p ∘ i` is homotopic
to the identity of `X`) and `f` is `r` on `X` (`f ∘ i` is homotopic to `i ∘ r`).  This is
Proposition 3 of A. Henriksson (26 November 2026), with a larger bound on the dimension. -/
theorem exists_manifold_of_selfDomination {d : ℕ}
    (X : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))) (hfin : X.faces.Finite)
    (hconn : ConnectedSpace X.space) (r s : C(X.space, X.space))
    (hrs : (r.comp s).Homotopic (ContinuousMap.id X.space))
    (n : ℕ) (hn : 2 * X.vertices.ncard + 2 ≤ n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)) (i : C(X.space, M)) (p : C(M, X.space)),
      IsClosedOrientableManifold n M ∧
        (∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M) ∧
          IsIso (homologyMap n f) ∧ homologyMap n (f.comp f) = 𝟙 (Homology n M) ∧
            (p.comp i).Homotopic (ContinuousMap.id X.space) ∧
              (f.comp i).Homotopic (i.comp r) := by
  sorry

/-- There are a finite connected simplicial complex `X` and maps `r, s : X → X` such that `r ∘ s` is
homotopic to the identity, but `r` is not injective on the fundamental group, and so is not a
homotopy equivalence. -/
theorem exists_selfDomination :
    ∃ (d : ℕ) (X : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d)))
      (r s : C(X.space, X.space)),
      X.faces.Finite ∧ ConnectedSpace X.space ∧
        (r.comp s).Homotopic (ContinuousMap.id X.space) ∧
          (∃ x : X.space, ¬ Function.Injective (FundamentalGroup.map r x)) ∧
            ¬ IsHomotopyEquivalence r := by
  sorry

end DegreeOneSelfMap
