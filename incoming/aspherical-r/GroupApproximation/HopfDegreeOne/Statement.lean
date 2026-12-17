import Mathlib

/-!
# A self-map of degree one that is not a homotopy equivalence: the statement

Problem 5.26 of Kirby's list (R. Kirby, *Problems in low-dimensional topology*, 1995), credited
there to Hopf: "Given a closed, orientable `M^m`, is every map `f : M → M` of degree `±1` a homotopy
equivalence?"  According to J.-C. Hausmann (*Geometric Hopfian and non-Hopfian situations*, 1987),
Hopf raised the question of injectivity on the fundamental group around 1931.

`KirbyProblem526` is the question, for topological manifolds; the printed text does not say
topological or smooth.  `DegreeOneAnswer` answers it with no, in every sufficiently large dimension:
there is a map of degree one that is not even injective on the fundamental group.  No smooth
structure is claimed there.  `SmoothDegreeOneAnswer` is stronger: it gives such an `M` that is also
a smooth manifold.  So it implies `DegreeOneAnswer`, and it answers the question for smooth
manifolds too, which `DegreeOneAnswer` alone does not.

This file only states these propositions; it proves none of them.

What the words mean here.

* *Closed manifold*: compact, Hausdorff, and locally homeomorphic to `ℝᵐ`; no boundary.  We add
  *connected*, which the printed question does not say.
* *Orientable*: the singular homology group `H_m(M; ℤ)` is isomorphic to `ℤ`.  For closed connected
  manifolds this is equivalent to the usual definition.
* *Degree one*: `f` induces the identity on `H_m(M; ℤ)`.  *Degree `±1`*: it induces an isomorphism.
* *Homotopy equivalence*: Mathlib's `ContinuousMap.HomotopyEquiv`.

What is not stated here.

* The number `N`.  In dimensions 0, 1 and 2 every such map is a homotopy equivalence, so `N` cannot
  be 0.  `N = 10` is enough, see `exists_degreeOne_not_homotopyEquivalence` in the file
  `DimensionTen`.  From dimension four on the answer is also no, but that has only a written proof,
  in `research/degree-one-self-maps-need-not-be-equivalences-proof.md`.
* Kirby's list splits the problem, after Hausmann: (A) is `f` injective on the fundamental group;
  (B) if so, is `f` an isomorphism on `H_*(M; ℤ[π₁(M)])`.  The maps here fail (A), the half that
  Hausmann credits to Hopf.  Nothing is said about (B).
-/

namespace GroupApproximation.HopfDegreeOne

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

/-- A self-map has degree one if it is the identity on `H_n(M; ℤ)`. -/
def HasDegreeOne (n : ℕ) {M : Type} [TopologicalSpace M] (f : C(M, M)) : Prop :=
  homologyMap n f = 𝟙 (Homology n M)

/-- `f` is a homotopy equivalence. -/
def IsHomotopyEquivalence {M : Type} [TopologicalSpace M] (f : C(M, M)) : Prop :=
  ∃ e : ContinuousMap.HomotopyEquiv M M, e.toFun = f

/-- In every sufficiently large dimension there is a closed connected orientable manifold with a
self-map of degree one that is not injective on the fundamental group, and so is not a homotopy
equivalence. -/
def DegreeOneAnswer : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)),
    IsClosedOrientableManifold n M ∧ HasDegreeOne n f ∧
      (∃ x : M, ¬ Function.Injective (FundamentalGroup.map f x)) ∧ ¬ IsHomotopyEquivalence f

/-- The same with a smooth manifold. -/
def SmoothDegreeOneAnswer : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)),
    IsClosedOrientableManifold n M ∧
      (∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M) ∧
        HasDegreeOne n f ∧ (∃ x : M, ¬ Function.Injective (FundamentalGroup.map f x)) ∧
          ¬ IsHomotopyEquivalence f

/-- The question: is every self-map of degree `±1` of a closed connected orientable manifold a
homotopy equivalence?  Each of the two answers above refutes it. -/
def KirbyProblem526 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M], IsClosedOrientableManifold n M →
    ∀ f : C(M, M), IsIso (homologyMap n f) → IsHomotopyEquivalence f

end GroupApproximation.HopfDegreeOne
