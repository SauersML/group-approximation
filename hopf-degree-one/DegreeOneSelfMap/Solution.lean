/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DegreeOneSelfMap.Construction.SelfDomination

/-!
# The answers to Problem 5.26 of Kirby's list and to Kołodziejczyk's question

This file proves the three theorems of the Challenge.  The shared block repeats the definitions of
the Challenge byte for byte, because no file may import the Challenge.

`smoothDegreeOneAnswer` is `Construction.smoothDegreeOneAnswer`, written with these definitions.
The parts of the proof are, in the order in which they are used:

* `Group`, `CommutingSphere`, `Domination`, `Tietze`, `Triangulate`: a finite complex that dominates
  itself by a map that kills a loop;
* `Domain`: a compact domain in Euclidean space with the same homotopy type;
* `SelfMap`: a self-map of the double of a thicker domain, which covers an open set once;
* `Double`, `Boxes`, `Degree`: the double is a closed manifold, and the square of the map has degree
  one;
* `Smooth`: the double is a smooth manifold.

`exists_selfDomination` is the first of these steps, carried over to a simplicial complex in `ℝᵈ` by
`Realization`.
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

/-- In every sufficiently large dimension `n` there are a closed connected orientable smooth
manifold `M` and a map `f : M → M` of degree one that is not injective on the fundamental group, and
so is not a homotopy equivalence. -/
theorem smoothDegreeOneAnswer :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)),
      IsClosedOrientableManifold n M ∧
        (∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M) ∧
          homologyMap n f = 𝟙 (Homology n M) ∧
            (∃ x : M, ¬ Function.Injective (FundamentalGroup.map f x)) ∧
              ¬ IsHomotopyEquivalence f := by
  obtain ⟨N, hN⟩ := Construction.smoothDegreeOneAnswer
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨M, t, f, hM, hs, hf, hx, he⟩ := hN n hn
  exact ⟨M, t, f, ⟨hM.compact, hM.hausdorff, hM.connected, hM.charts, hM.orientable⟩, hs, hf, hx,
    he⟩

/-- The answer to Problem 5.26 of Kirby's list is no. -/
theorem not_kirbyProblem526 : ¬ KirbyProblem526 := by
  obtain ⟨N, hN⟩ := smoothDegreeOneAnswer
  obtain ⟨M, t, f, hM, -, hf, -, he⟩ := hN N le_rfl
  intro q
  refine he (q N M hM f ?_)
  rw [hf]
  infer_instance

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
  obtain ⟨d, X, r, s, hX, hc, hrs, hr, he⟩ := Construction.exists_selfDomination
  exact ⟨d, X, r, s, hX, hc, hrs, hr, he⟩

end DegreeOneSelfMap
