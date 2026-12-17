/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The statement alone, to see that it compiles

The definitions of the package, and its five theorems written as propositions.  Nothing is proved
here, and no other file imports this one.  It is taken out when the final files come in.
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

/-- The statement of `exists_degreeOne_onto_not_injective`, as a proposition; not proved here. -/
def exists_degreeOne_onto_not_injective_statement : Prop :=
    ∀ (n : ℕ) (hn : 630 ≤ n),
      ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)),
      IsClosedOrientableManifold n M ∧ IsAspherical M ∧
        homologyMap n f = 𝟙 (Homology n M) ∧
          (∀ x : M, Function.Surjective (FundamentalGroup.map f x)) ∧
            (∃ x : M, ¬ Function.Injective (FundamentalGroup.map f x)) ∧
              ¬ IsHomotopyEquivalence f ∧
                ¬ ∃ g : C(M, M), f.Homotopic g ∧ IsCoveringMap g

/-- The statement of `exists_not_isHopfian`, as a proposition; not proved here. -/
def exists_not_isHopfian_statement : Prop :=
    ∀ (n : ℕ) (hn : 630 ≤ n),
      ∃ (M : Type) (_ : TopologicalSpace M),
      IsClosedOrientableManifold n M ∧ IsAspherical M ∧
        ∃ x : M, ¬ IsHopfian (FundamentalGroup M x)

/-- The statement of `not_neofytidisProblem12`, as a proposition; not proved here. -/
def not_neofytidisProblem12_statement : Prop := ¬ NeofytidisProblem12

/-- The statement of `not_neofytidisProblem211`, as a proposition; not proved here. -/
def not_neofytidisProblem211_statement : Prop := ¬ NeofytidisProblem211

/-- The statement of `not_asphericalDegreeOneQuestion`, as a proposition; not proved here. -/
def not_asphericalDegreeOneQuestion_statement : Prop := ¬ AsphericalDegreeOneQuestion

end AsphericalHopfQuestion
