/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft

/-!
# The definitions of the statement

These are the definitions of the Challenge.  They are repeated here because no file may import the
Challenge.

* *Closed manifold*: compact, Hausdorff, and locally homeomorphic to `ℝⁿ`; no boundary.  We add
  *connected*.
* *Orientable*: the singular homology group `H_n(M; ℤ)` is isomorphic to `ℤ`.  For closed connected
  manifolds this is equivalent to the usual definition.
* *Degree one*: `f` induces the identity on `H_n(M; ℤ)`.
* *Homotopy equivalence*: Mathlib's `ContinuousMap.HomotopyEquiv`.
-/

@[expose] public section

namespace AsphericalHopfQuestion.Construction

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

/-- A self-map has degree one if it is the identity on `H_n(M; ℤ)`. -/
def HasDegreeOne (n : ℕ) {M : Type} [TopologicalSpace M] (f : C(M, M)) : Prop :=
  homologyMap n f = 𝟙 (Homology n M)

/-- `f` is a homotopy equivalence. -/
def IsHomotopyEquivalence {M : Type} [TopologicalSpace M] (f : C(M, M)) : Prop :=
  ∃ e : ContinuousMap.HomotopyEquiv M M, e.toFun = f

end AsphericalHopfQuestion.Construction
