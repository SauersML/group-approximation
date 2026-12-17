/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Hopf's question on maps of degree one, for aspherical manifolds

C. Neofytidis, *On a problem of Hopf for circle bundles over aspherical manifolds with hyperbolic
fundamental groups*, arXiv:1712.03582 (December 2017), Algebr. Geom. Topol. 23 (2023), 3205-3220,
Problem 1.2:

> (Strong version of Hopf's problem for aspherical manifolds). Is every non-zero degree self-map of
> a closed oriented aspherical manifold either a homotopy equivalence or homotopic to a non-trivial
> covering?

C. Neofytidis, *Geometric structures in topology, geometry, global analysis and dynamics*,
arXiv:2211.06803 (2022), Problems 2.11 and 2.12:

> Is the fundamental group of any aspherical manifold Hopfian?

> Is every self-map of an aspherical manifold either a homotopy equivalence (when the degree is
> `±1`) or homotopic to a non-trivial covering?

C. Neofytidis, *On π1-injectivity of self-maps in low dimensions*, arXiv:2512.07238 (2025),
Problem 1.7, asks Problem 1.2 again, for a "closed oriented connected aspherical manifold" and
"`deg(f) ≠ 0`".

The answer to each of these questions is no; there are examples in every dimension from 630 on.
`exists_degreeOne_onto_not_injective` gives a closed aspherical manifold with a self-map of degree
one that is onto, but not injective, on the fundamental group.  So the fundamental group is not
Hopfian (`exists_not_isHopfian`), and the map is neither a homotopy equivalence nor homotopic to a
covering.  `not_neofytidisProblem12`, `not_neofytidisProblem211` and
`not_asphericalDegreeOneQuestion` state this as answers to the questions.

`AsphericalDegreeOneQuestion` is the part of the questions about degree `±1`.  It is Hopf's question,
Problem 5.26 in R. Kirby (ed.), *Problems in low-dimensional topology* (1995), for aspherical
manifolds: "Given a closed, orientable `M^m`, is every map `f : M → M` of degree `±1` a homotopy
equivalence?"  Without the word aspherical, A. Henriksson answered it with no (26 November 2026, doi
10.5281/zenodo.24571309); the manifolds there are not aspherical.

S. Ivanov asked in 2010 (MathOverflow, question 20827) whether the fundamental groups of closed
smooth aspherical manifolds are Hopfian.  That question is not answered here, because the manifolds
here are topological.

## Vocabulary

Singular homology, homotopy groups, the fundamental group, covering maps and homotopy equivalences
are Mathlib's.

* *Closed manifold*: compact, Hausdorff, connected, and locally homeomorphic to `ℝⁿ`; so there is
  no boundary.  In arXiv:2211.06803 "all manifolds are assumed to be closed, oriented and connected".
* *Orientable*: `H_n(M; ℤ)` is isomorphic to `ℤ`.  For closed connected manifolds this is equivalent
  to the usual definition (A. Hatcher, *Algebraic Topology*, Theorem 3.26).  The questions say
  oriented; the degree of a self-map does not depend on the orientation.
* *Aspherical*: connected, and `π_k(M)` vanishes for every `k ≥ 2`, as in arXiv:2211.06803.
* *Degree*: the map on `H_n(M; ℤ)`.  *Degree one*: it is the identity.  *Degree `±1`*: it is an
  isomorphism.  *Non-zero degree*: it is not zero.
* *Hopfian*: every homomorphism from the group onto itself is injective.
* *Non-trivial covering*: a covering map that is not injective, so with more than one sheet.

## Scope, mismatches and limitations

* The manifolds are topological.  The printed questions do not say topological or smooth.  No smooth
  structure is claimed, so nothing is said here about the same questions for smooth manifolds.
* The number 630 comes from the construction, and it is not claimed to be the best one.  Nothing is
  said here about smaller dimensions.  In dimension at most 3 the answer to Problem 2.11 is yes, as
  arXiv:2211.06803 says (known, not proved here).
* The wording of Problem 2.12 does not exclude degree zero.  It refers to Problem 1.2, which does, and
  so does `NeofytidisProblem12`.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and `formalization.yaml`.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `AsphericalHopfQuestion/Challenge.lean` and `AsphericalHopfQuestion/Solution.lean`)

set_option autoImplicit false

namespace AsphericalHopfQuestion

open CategoryTheory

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

/-- `M` is aspherical: connected, and its homotopy groups in degree at least two vanish. -/
def IsAspherical (M : Type) [TopologicalSpace M] : Prop :=
  ConnectedSpace M ∧ ∀ k : ℕ, 2 ≤ k → ∀ x : M, Subsingleton (HomotopyGroup.Pi k M x)

/-- `G` is Hopfian: every homomorphism from `G` onto `G` is injective. -/
def IsHopfian (G : Type) [Group G] : Prop :=
  ∀ φ : G →* G, Function.Surjective φ → Function.Injective φ

/-- `f` is a homotopy equivalence. -/
def IsHomotopyEquivalence {M : Type} [TopologicalSpace M] (f : C(M, M)) : Prop :=
  ∃ e : ContinuousMap.HomotopyEquiv M M, e.toFun = f

/-- `f` is homotopic to a non-trivial covering: to a covering map that is not injective. -/
def IsHomotopicToNontrivialCovering {M : Type} [TopologicalSpace M] (f : C(M, M)) : Prop :=
  ∃ g : C(M, M), f.Homotopic g ∧ IsCoveringMap g ∧ ¬ Function.Injective g

/-- Problem 1.2 of arXiv:1712.03582: is every self-map of non-zero degree of a closed oriented
aspherical manifold either a homotopy equivalence or homotopic to a non-trivial covering? -/
def NeofytidisProblem12 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M], IsClosedOrientableManifold n M → IsAspherical M →
    ∀ f : C(M, M), homologyMap n f ≠ 0 →
      IsHomotopyEquivalence f ∨ IsHomotopicToNontrivialCovering f

/-- Problem 2.11 of arXiv:2211.06803: is the fundamental group of any aspherical manifold
Hopfian? -/
def NeofytidisProblem211 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M], IsClosedOrientableManifold n M → IsAspherical M →
    ∀ x : M, IsHopfian (FundamentalGroup M x)

/-- Hopf's question for aspherical manifolds: is every self-map of degree `±1` of a closed
orientable aspherical manifold a homotopy equivalence? -/
def AsphericalDegreeOneQuestion : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M], IsClosedOrientableManifold n M → IsAspherical M →
    ∀ f : C(M, M), IsIso (homologyMap n f) → IsHomotopyEquivalence f

-- END SHARED BLOCK

/-- In every dimension `n ≥ 630` there are a closed connected orientable aspherical manifold `M` and
a map `f : M → M` of degree one that is onto on the fundamental group at every base point, but not
injective at some base point.  So `f` is neither a homotopy equivalence nor homotopic to a covering
map. -/
theorem exists_degreeOne_onto_not_injective (n : ℕ) (hn : 630 ≤ n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)),
      IsClosedOrientableManifold n M ∧ IsAspherical M ∧
        homologyMap n f = 𝟙 (Homology n M) ∧
          (∀ x : M, Function.Surjective (FundamentalGroup.map f x)) ∧
            (∃ x : M, ¬ Function.Injective (FundamentalGroup.map f x)) ∧
              ¬ IsHomotopyEquivalence f ∧
                ¬ ∃ g : C(M, M), f.Homotopic g ∧ IsCoveringMap g := by
  sorry

/-- In every dimension `n ≥ 630` there is a closed connected orientable aspherical manifold whose
fundamental group is not Hopfian. -/
theorem exists_not_isHopfian (n : ℕ) (hn : 630 ≤ n) :
    ∃ (M : Type) (_ : TopologicalSpace M),
      IsClosedOrientableManifold n M ∧ IsAspherical M ∧
        ∃ x : M, ¬ IsHopfian (FundamentalGroup M x) := by
  sorry

/-- The answer to Problem 1.2 of arXiv:1712.03582, and so to Problem 2.12 of arXiv:2211.06803, is
no. -/
theorem not_neofytidisProblem12 : ¬ NeofytidisProblem12 := by
  sorry

/-- The answer to Problem 2.11 of arXiv:2211.06803 is no. -/
theorem not_neofytidisProblem211 : ¬ NeofytidisProblem211 := by
  sorry

/-- The answer to Hopf's question for aspherical manifolds is no. -/
theorem not_asphericalDegreeOneQuestion : ¬ AsphericalDegreeOneQuestion := by
  sorry

end AsphericalHopfQuestion
