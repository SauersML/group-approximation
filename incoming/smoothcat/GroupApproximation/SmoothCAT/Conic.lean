import GroupApproximation.SmoothCAT.HypLaw
import GroupApproximation.SmoothCAT.MetricParts
import GroupApproximation.SmoothCAT.SmoothStatement
import GroupApproximation.SmoothCAT.SphericalLaw

/-!
# The sphere at infinity without the theorem of Lytchak, Nagano and Stadler: the two halves

A space is CONIC of dimension `m` if near every point it is a cone over a compact CAT(1) space that is a sphere
and is itself conic of dimension `m - 1`. This holds for complexes of hyperbolic or spherical cells in which all
links are CAT(1) and spheres.

* `ConicBoundary`: the boundary at infinity of a proper CAT(-1) space that is conic of dimension 4 is the sphere
  of dimension 3.
* `ConicConstruction`: the closed manifold of `SmoothConstruction` is conic of dimension 4.

Together they give `HasGroupExample 4`, without any assumed theorem.
-/

open scoped Manifold ContDiff Topology UpperHalfPlane

namespace SmoothCAT

/-- The ball of radius `R` around `z` is the cone over `L` for the law of cosines `D`: the point `u` has the
distance `dist z u` from the apex `z` and the direction `dir u`. -/
structure IsConeAt {Y L : Type*} [MetricSpace Y] [MetricSpace L] (D : ℝ → ℝ → ℝ → ℝ) (z : Y) (R : ℝ)
    (dir : Y → L) : Prop where
  pos : 0 < R
  dist_eq : ∀ u v, dist z u < R → dist z v < R →
    dist u v = D (dist z u) (dist z v) (dist (dir u) (dir v))
  point : ∀ ξ t, 0 < t → t < R → ∃ u, dist z u = t ∧ dir u = ξ

/-- Conic spaces of dimension `m`, for the law of cosines `D`. In dimension 0 these are two points at the
distance `π`. The links are conic for the spherical law. -/
def IsConic : ℕ → (ℝ → ℝ → ℝ → ℝ) → (Y : Type) → [MetricSpace Y] → Prop
  | 0, _, Y, _ => ∃ a b : Y, dist a b = Real.pi ∧ ∀ y, y = a ∨ y = b
  | m + 1, D, Y, _ => ∀ z : Y, ∃ (L : Type) (_ : MetricSpace L) (R : ℝ) (dir : Y → L),
      CompactSpace L ∧ IsSpherical L ∧ IsConic m sphLaw L ∧
      Nonempty (L ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ∧ IsConeAt D z R dir

/-- FIRST HALF. The boundary at infinity of a conic CAT(-1) space of dimension 4. -/
def ConicBoundary : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [ProperSpace Y], IsHyperbolic Y → IsConic 4 hypLaw Y →
    ∀ o : Y, Nonempty (Rays o ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- SECOND HALF. As `SmoothConstruction`, and the manifold is conic. -/
def ConicConstruction : Prop :=
  ∃ (P : Type) (_ : MetricSpace P), CompactSpace P ∧ ConnectedSpace P ∧ IsGeodesicSpace P ∧
    IsLocallyCATMinusOne P ∧ HasSmoothStructure 4 P ∧ IsConic 4 hypLaw P ∧
    ∃ (i : C(ExplicitSpace, P)) (r : C(P, ExplicitSpace)), ∀ x, r (i x) = x

end SmoothCAT
