/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DegreeOneSelfMap.Construction.DimensionTen
public import DegreeOneSelfMap.Construction.FiniteComplex
public import DegreeOneSelfMap.Construction.SelfDomination

/-!
# Self-maps of degree one that are not injective on the fundamental group

This file proves the four theorems of the Challenge.  The shared block repeats the definitions of
the Challenge byte for byte, because no file may import the Challenge.

The parts of the proof are, in the order in which they are used:

* `Group`, `CommutingSphere`, `Spheres`, `Tietze`, `Detect`, `Domination`: the complex of a finite
  presentation that dominates itself by a map that kills a loop;
* `Triangulate`, `Cells`, `PiecesOfComplex`, `BoxPicture`, `ConvexMaps`: the complex of a finite
  presentation is, up to homotopy, a finite union of boxes in `ℝ⁵`;
* `BoxFunction`, `BoxDomain`: such a union is, up to homotopy, a compact domain;
* `SelfMap`: a self-map of the double of a thicker domain, which covers an open set once;
* `Double`, `Smooth`: the double is a closed manifold, and a smooth one;
* `Boxes`, `BoxHomology`, `Degree`, `CubeDegree`: its top homology is `ℤ`, and the square of the map
  has degree one;
* `General`, `DimensionTen`: the parts are put together.

`exists_manifold_of_selfDomination` is the general theorem of `General`, carried over by
`FiniteComplex` to the simplicial complexes of Mathlib.  `exists_selfDomination` is the first of the
steps above, carried over to a simplicial complex in `ℝᵈ` by `Triangulate` and `Realization`.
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
  obtain ⟨M, t, f, hM, hs, hf, hx, he⟩ :=
    Construction.exists_degreeOne_not_homotopyEquivalence hn
  exact ⟨M, t, f, ⟨hM.compact, hM.hausdorff, hM.connected, hM.charts, hM.orientable⟩, hs, hf, hx,
    he⟩

/-- The answer to Problem 5.26 of Kirby's list, as printed, is no.  This was answered first by
A. Henriksson (26 November 2026). -/
theorem not_kirbyProblem526 : ¬ KirbyProblem526 := by
  obtain ⟨M, t, f, hM, -, hf, -, he⟩ := smoothDegreeOneAnswer 10 le_rfl
  intro q
  refine he (q 10 M hM f ?_)
  rw [hf]
  infer_instance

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
  obtain ⟨M, t, f, hM, hs, hiso, hdeg, i, p, hp, hi⟩ :=
    Construction.exists_manifold_of_finiteComplex X hfin hconn r s hrs hn
  exact ⟨M, t, f, i, p, ⟨hM.compact, hM.hausdorff, hM.connected, hM.charts, hM.orientable⟩, hs,
    hiso, hdeg, hp, hi⟩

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
