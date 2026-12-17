import GroupApproximation.SmoothCAT.Statement

/-!
# The theorem in dimension 4 and the two published theorems that it assumes

`MainTheorem` says: if two published theorems hold, then there is an example in dimension 4, so the
question of Davis, Januszkiewicz and Lafont has the answer yes. This file only STATES it.

The two theorems are hypotheses. They are not proved in Lean, here or in Mathlib:

* `SmoothingOfPLFourManifolds`. J. Milnor, *Differential topology forty-six years later*, Notices
  Amer. Math. Soc. 58 (2011), 804-809, Theorem 2.2: "Every PL-manifold of dimension `n ≤ 7` possesses
  a compatible differentiable structure; and this structure is unique up to diffeomorphism whenever
  `n < 7`." (Words and number from the draft of 10 February 2011 on the author's page. The proof is by
  the obstruction theory of Munkres and of Hirsch and Mazur: the obstructions to the existence of a
  smooth structure lie in the groups `H^k(M; Γ_{k-1})`. In dimension 4 only `Γ₁`, `Γ₂` and `Γ₃` occur,
  and they are zero; `Γ₃ = 0` is due to Smale. Cerf's theorem `Γ₄ = 0` is needed for uniqueness only.)
  We assume less: only for closed manifolds of dimension 4, and only that there is some smooth
  structure, not that it is compatible.
* `BoundaryOfCATZeroFourManifold`. A. Lytchak, K. Nagano and S. Stadler, *CAT(0) 4-manifolds are
  Euclidean*, Geom. Topol. 28 (2024), 3285-3308, arXiv:2109.09438, Corollary 1.6: "Let `X` be a
  4-dimensional topological manifold with a CAT(0) metric. Then the ideal boundary `∂_∞ X` of `X` is
  homeomorphic to `S³` and the canonical compactification `X ∪ ∂_∞ X` is homeomorphic to the closed
  unit ball in `ℝ⁴`." In that paper CAT(0) spaces are complete (Section 2.2), and the ideal boundary
  is that of Bridson and Haefliger, Section II.8.
  We assume only the first half. The ideal boundary is written as the space of rays from a point `x`;
  this is the same space, because a complete locally compact geodesic space is proper (Bridson and
  Haefliger, I.3.7 and II.8.6-8.8).
-/

open scoped Manifold ContDiff Topology UpperHalfPlane

namespace SmoothCAT

/-! ### Piecewise linear manifolds -/

/-- `f` is continuous on `s`, and near every point of `s` each value of `f` is the value of one of
finitely many affine maps. For an open set `s`, or a polyhedron `s`, of finite dimension this is the
usual notion of a piecewise linear map: the finitely many affine maps can only change on the
hyperplanes on which two of their coordinate functions agree. -/
def IsPiecewiseAffineOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (s : Set E) : Prop :=
  ContinuousOn f s ∧ ∀ x ∈ s, ∃ N ∈ 𝓝 x, ∃ A : Finset (E →ᵃ[ℝ] F), ∀ y ∈ N ∩ s, ∃ a ∈ A, f y = a y

/-- All changes of charts of the `n`-manifold `M` are piecewise linear. -/
def IsPLManifold (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ e' ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
    IsPiecewiseAffineOn (e.symm.trans e') (e.symm.trans e').source

/-- The space `M` has the structure of a piecewise linear manifold of dimension `n`. -/
def HasPLStructure (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsPLManifold n M

/-- The space `M` has the structure of a smooth manifold of dimension `n`. -/
def HasSmoothStructure (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M

/-! ### The two assumed theorems -/

/-- **Assumed theorem A** (Munkres; Hirsch and Mazur): every closed piecewise linear manifold of
dimension 4 has a smooth structure. See the head of this file for the source. -/
def SmoothingOfPLFourManifolds : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M],
    HasPLStructure 4 M → HasSmoothStructure 4 M

/-- **Assumed theorem B** (Lytchak, Nagano and Stadler, Corollary 1.6): the boundary at infinity of a
complete CAT(0) space that is a topological manifold of dimension 4 is homeomorphic to the sphere of
dimension 3. See the head of this file for the source. -/
def BoundaryOfCATZeroFourManifold : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X],
    IsCAT (EuclideanSpace ℝ (Fin 2)) X →
      ∀ x : X, Nonempty (Rays x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-! ### The theorem -/

/-- The theorem: the two published theorems imply that there is a closed smooth manifold of dimension
4 with a locally CAT(-1) metric and with the sphere of dimension 3 as boundary at infinity, on which
no Riemannian metric has nonpositive sectional curvature. Proved in `Main.lean`: `mainTheorem`. -/
def MainTheorem : Prop :=
  SmoothingOfPLFourManifolds → BoundaryOfCATZeroFourManifold → HasExample 4

theorem question_of_mainTheorem (h : MainTheorem) (hA : SmoothingOfPLFourManifolds)
    (hB : BoundaryOfCATZeroFourManifold) : Question := ⟨4, h hA hB⟩

end SmoothCAT
