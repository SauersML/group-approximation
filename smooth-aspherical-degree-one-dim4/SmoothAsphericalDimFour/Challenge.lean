/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# A degree-one self-map of a closed aspherical smooth manifold that is not injective on `π₁`

C. Neofytidis, *On a problem of Hopf for circle bundles over aspherical manifolds with hyperbolic
fundamental groups*, arXiv:1712.03582, Problem 1.2:

> (Strong version of Hopf's problem for aspherical manifolds). Is every non-zero degree self-map of
> a closed oriented aspherical manifold either a homotopy equivalence or homotopic to a non-trivial
> covering?

The statement below says that the answer is no for **smooth** manifolds, in every dimension from `4`
on.  While the proof is being written, it is stated here as a proposition, `Statement`; it is not yet
proved in this package.

## Vocabulary

* *Closed smooth manifold of dimension `n`*: a compact connected Hausdorff space with a smooth
  (`C^∞`) atlas with values in `ℝⁿ` in Mathlib's sense; the model has no boundary.
* *Orientable*: `H_n(M; ℤ) ≅ ℤ`.
* *Aspherical*: connected, and `π_k(M)` vanishes for every `k ≥ 2`.
* *Degree one*: the identity on `H_n(M; ℤ)`.
-/

@[expose] public section

set_option autoImplicit false

namespace SmoothAsphericalDimFour

open CategoryTheory
open scoped Manifold ContDiff

/-- Singular homology in degree `n` with integer coefficients. -/
noncomputable abbrev IntHomology (n : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X)

/-- The map induced on singular homology by a continuous map. -/
noncomputable abbrev intHomologyMap (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : IntHomology n X ⟶ IntHomology n Y :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom f)

/-- In every dimension `n ≥ 4` there are a closed connected orientable aspherical smooth manifold `M`
and a continuous map `f : M → M` of degree one that is onto on the fundamental group at every base
point and not injective at some base point. -/
def Statement : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (f : C(M, M)),
      IsManifold (𝓡 n) ∞ M ∧ CompactSpace M ∧ T2Space M ∧ ConnectedSpace M ∧
        Nonempty (IntHomology n M ≅ ModuleCat.of ℤ ℤ) ∧
        (∀ k : ℕ, 2 ≤ k → ∀ x : M, Subsingleton (HomotopyGroup.Pi k M x)) ∧
        intHomologyMap n f = 𝟙 (IntHomology n M) ∧
        (∀ x : M, Function.Surjective (FundamentalGroup.map f x)) ∧
        ∃ x : M, ¬ Function.Injective (FundamentalGroup.map f x)

end SmoothAsphericalDimFour
