/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# A self-map of degree one that is not a homotopy equivalence: the statement

Problem 5.26 of Kirby's list (R. Kirby, *Problems in low-dimensional topology*, 1995), credited
there to Hopf: "Given a closed, orientable `M^m`, is every map `f : M → M` of degree `±1` a homotopy
equivalence?"  According to J.-C. Hausmann (*Geometric Hopfian and non-Hopfian situations*, 1987),
Hopf raised the question of injectivity on the fundamental group around 1931.

`SmoothDegreeOneAnswer` says that in every sufficiently large dimension there are a smooth closed
manifold and a self-map of degree one that is not even injective on the fundamental group.  This
file only states it.  The proof is put together in the file `Main`, and `DegreeOneSelfMap.Solution`
draws the consequences for the printed question.

The definitions are the ones of the Challenge, repeated here because the Challenge may be imported
by no other file.

What the words mean here.

* *Closed manifold*: compact, Hausdorff, and locally homeomorphic to `ℝᵐ`; no boundary.  We add
  *connected*, which the printed question does not say.
* *Orientable*: the singular homology group `H_m(M; ℤ)` is isomorphic to `ℤ`.  For closed connected
  manifolds this is equivalent to the usual definition.
* *Degree one*: `f` induces the identity on `H_m(M; ℤ)`.  *Degree `±1`*: it induces an isomorphism.
* *Homotopy equivalence*: Mathlib's `ContinuousMap.HomotopyEquiv`.

What is not stated here.

* The number `N` is not computed.  In dimensions 0, 1 and 2 every such map is a homotopy
  equivalence, so `N` cannot be 0.  From dimension four on the answer is also no, but that has only
  a written proof, which is not part of this package.
* Kirby's list splits the problem, after Hausmann: (A) is `f` injective on the fundamental group;
  (B) if so, is `f` an isomorphism on `H_*(M; ℤ[π₁(M)])`.  The maps here fail (A), the half that
  Hausmann credits to Hopf.  Nothing is said about (B).
-/

@[expose] public section

set_option autoImplicit false

namespace DegreeOneSelfMap.Construction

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

/-- In every sufficiently large dimension there is a closed connected orientable smooth manifold
with a self-map of degree one that is not injective on the fundamental group, and so is not a
homotopy equivalence. -/
def SmoothDegreeOneAnswer : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)),
    IsClosedOrientableManifold n M ∧
      (∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M) ∧
        HasDegreeOne n f ∧ (∃ x : M, ¬ Function.Injective (FundamentalGroup.map f x)) ∧
          ¬ IsHomotopyEquivalence f

end DegreeOneSelfMap.Construction
