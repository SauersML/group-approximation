/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AsphericalHopfQuestion.Aspherical.CoveringAnswer

/-!
# Closed aspherical manifolds whose fundamental group is not Hopfian

This file proves the theorems of the Challenge.  The shared block repeats the definitions of the
Challenge byte for byte, because no file may import the Challenge.

The proof, in the order of its steps:

* `RowGroup`, `MatchHNN`, `RowTower`: a group in which killing one copy of a subgroup `A` kills all later
  copies, but not all of the one before;
* `RowGraph`, `RowIso`, `RowCount`: a finite graph with 314 vertices whose complex of cliques is aspherical
  with this group;
* `ThetaCover`, `WCover`, `PartF`: a compact aspherical manifold with corners, made of tori over pairs of
  points of a sphere, and a homeomorphism that moves `A` to its next copy;
* `Conical`, `ReflectedExchange`, `ExchangeAnswer`: one piece is exchanged, and the homeomorphism becomes a
  self-map that forgets a loop;
* `Davis`, `MirrorAnswer`: M. Davis' reflection trick makes a closed aspherical manifold;
* `TopClass`, `TopReflected`: its top homology is `ℤ`, and the square of the self-map has degree one;
* `CoverOfSubgroup`, `CoversOnceOnto`: a map that covers an open set exactly once is onto on the fundamental
  group;
* `LargeAnswer`, `CoveringAnswer`: the parts are put together, and the map is not homotopic to a covering.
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

/-- The identity of `H_n(M; ℤ)` is not zero, because this group is isomorphic to `ℤ`. -/
theorem id_homology_ne_zero {n : ℕ} {M : Type} [TopologicalSpace M]
    (hM : IsClosedOrientableManifold n M) : 𝟙 (Homology n M) ≠ 0 := by
  intro h
  obtain ⟨e⟩ := hM.orientable
  have h1 : Limits.IsZero (ModuleCat.of ℤ ℤ) :=
    ((Limits.IsZero.iff_id_eq_zero _).2 h).of_iso e.symm
  have h2 : Subsingleton ℤ := ModuleCat.subsingleton_of_isZero h1
  exact one_ne_zero (h2.elim (1 : ℤ) 0)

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
  obtain ⟨M, t, f, hM, hA, hf, hs⟩ := Aspherical.ontoAnswerIn_of_le hn
  obtain ⟨x, hx⟩ := hf.notInjective
  exact ⟨M, t, f, ⟨hM.compact, hM.hausdorff, hM.connected, hM.charts, hM.orientable⟩,
    ⟨hA.1, hA.2⟩, hf.degree, hs, ⟨x, hx⟩, hf.notEquivalence, fun ⟨_, h, hg⟩ ↦
      hx (Aspherical.injective_map_of_homotopic_isCoveringMap h hg x)⟩

/-- In every dimension `n ≥ 630` there is a closed connected orientable aspherical manifold whose
fundamental group is not Hopfian. -/
theorem exists_not_isHopfian (n : ℕ) (hn : 630 ≤ n) :
    ∃ (M : Type) (_ : TopologicalSpace M),
      IsClosedOrientableManifold n M ∧ IsAspherical M ∧
        ∃ x : M, ¬ IsHopfian (FundamentalGroup M x) := by
  obtain ⟨M, t, -, hM, hA, -, x, φ, hs, hi⟩ := Aspherical.nonHopfAnswerIn_of_le hn
  exact ⟨M, t, ⟨hM.compact, hM.hausdorff, hM.connected, hM.charts, hM.orientable⟩,
    ⟨hA.1, hA.2⟩, x, fun h ↦ hi (h φ hs)⟩

/-- The answer to Problem 1.2 of arXiv:1712.03582, and so to Problem 2.12 of arXiv:2211.06803, is
no. -/
theorem not_neofytidisProblem12 : ¬ NeofytidisProblem12 := by
  obtain ⟨M, t, f, hM, hA, hf, -, -, he, hc⟩ := exists_degreeOne_onto_not_injective 630 le_rfl
  intro q
  have h0 : homologyMap 630 f ≠ 0 := by
    rw [hf]
    exact id_homology_ne_zero hM
  rcases q 630 M hM hA f h0 with h | ⟨g, h, hg, -⟩
  · exact he h
  · exact hc ⟨g, h, hg⟩

/-- The answer to Problem 2.11 of arXiv:2211.06803 is no. -/
theorem not_neofytidisProblem211 : ¬ NeofytidisProblem211 := by
  obtain ⟨M, t, hM, hA, x, hx⟩ := exists_not_isHopfian 630 le_rfl
  exact fun q ↦ hx (q 630 M hM hA x)

/-- The answer to Hopf's question for aspherical manifolds is no. -/
theorem not_asphericalDegreeOneQuestion : ¬ AsphericalDegreeOneQuestion := by
  obtain ⟨M, t, f, hM, hA, hf, -, -, he, -⟩ := exists_degreeOne_onto_not_injective 630 le_rfl
  intro q
  refine he (q 630 M hM hA f ?_)
  rw [hf]
  infer_instance

end AsphericalHopfQuestion
