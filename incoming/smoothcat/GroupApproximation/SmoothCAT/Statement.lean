import Mathlib

/-!
# Smooth locally CAT(-1) manifolds without Riemannian metrics of nonpositive curvature: the question

M. Davis, T. Januszkiewicz and J.-F. Lafont, *4-dimensional locally CAT(0)-manifolds with no
Riemannian smoothings*, Duke Math. J. 161 (2012), 1-28, arXiv:1002.4235, end with this question:

> Can one construct examples of smooth, locally CAT(-1)-manifolds `M^n` with the property that
> `∂^∞ M̃` is homeomorphic to `S^{n-1}`, but which do not support any Riemannian metric of
> nonpositive sectional curvature?

This file only STATES the question. The answer is yes for closed manifolds of every dimension
`n ≥ 4`, by a written proof in this repository (research page
`smooth-cat-minus-one-n-manifolds-not-riemannian`). In Lean, dimension 4 is proved from two
published theorems as hypotheses (`mainTheorem` in `Main.lean`); the other dimensions are not
formalized.

All notions are defined in full from Mathlib:

* `IsCAT P X`: `X` is a geodesic space and its geodesic triangles are at most as fat as the
  triangles with the same side lengths in the model plane `P`. For `P = ℍ`, the hyperbolic plane of
  curvature `-1`, this is CAT(-1); for the Euclidean plane it is CAT(0). (M. Bridson and
  A. Haefliger, *Metric spaces of non-positive curvature*, Definition II.1.1.)
* `Rays x`: the geodesic rays from `x`, with uniform convergence on compact sets. For a proper
  CAT(0) space this is the boundary at infinity with its usual topology (same book, II.8.6-8.8).
* `NonposSectional g`: the inequality `⟨R(X, Y) Y, X⟩ ≤ 0` for the curvature tensor of the
  Levi-Civita connection of `g`.

The manifolds are closed (compact, without boundary): on page 1 of arXiv:1002.4235v2 a locally
CAT(0)-manifold is a closed manifold with a locally CAT(0) metric. For open manifolds and metrics
that need not be complete the question would be another one.

"Do not support any Riemannian metric" is read in the strongest way: NO smooth structure on the
topological manifold `M`, neither the given one nor another one, has a Riemannian metric of
nonpositive sectional curvature (`AdmitsNonpositiveCurvature`).
-/

open scoped Manifold ContDiff UpperHalfPlane NNReal
open Bundle

namespace SmoothCAT

/-! ### Metric geometry -/

/-- In a geodesic space: `p` lies on some geodesic segment from `x` to `y`. -/
def Between {X : Type*} [MetricSpace X] (x p y : X) : Prop :=
  dist x p + dist p y = dist x y

/-- Any two points are joined by a geodesic segment, that is, by an isometric copy of the interval
from `0` to their distance. -/
def IsGeodesicSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|

/-- `X` is a geodesic space, and for every geodesic triangle `x y z` in `X`, every `p` on the side
`x y` and every `q` on the side `x z`, the distance from `p` to `q` is at most the distance of the
corresponding points of a triangle with the same side lengths in the model plane `P`. -/
structure IsCAT (P X : Type*) [MetricSpace P] [MetricSpace X] : Prop where
  geodesic : IsGeodesicSpace X
  thin : ∀ (x y z p q : X) (x' y' z' p' q' : P), Between x p y → Between x q z →
    dist x' y' = dist x y → dist y' z' = dist y z → dist x' z' = dist x z →
    dist x' p' = dist x p → dist p' y' = dist p y →
    dist x' q' = dist x q → dist q' z' = dist q z → dist p q ≤ dist p' q'

/-- Every point has a ball that is a CAT(-1) space with the induced metric. -/
def IsLocallyCATMinusOne (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : X, ∃ r > 0, IsCAT ℍ (Metric.ball x r)

/-- The geodesic rays that start at `x`. As a subspace of the space of continuous maps with the
compact-open topology this is the boundary at infinity, if `X` is a proper CAT(0) space. -/
def Rays {X : Type*} [MetricSpace X] (x : X) : Type _ :=
  {γ : C(ℝ≥0, X) // Isometry γ ∧ γ 0 = x}

instance {X : Type*} [MetricSpace X] (x : X) : TopologicalSpace (Rays x) :=
  inferInstanceAs (TopologicalSpace {γ : C(ℝ≥0, X) // Isometry γ ∧ γ 0 = x})

/-- `cov : X → M` is the universal cover of `M`, and near every point it preserves distances. -/
structure IsMetricUniversalCover {X M : Type*} [MetricSpace X] [MetricSpace M] (cov : X → M) :
    Prop where
  simplyConnected : SimplyConnectedSpace X
  isCoveringMap : IsCoveringMap cov
  surjective : Function.Surjective cov
  localIsometry : ∀ x : X, ∃ r > 0, ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
    dist (cov y) (cov z) = dist y z

/-! ### Riemannian geometry -/

section Riemannian

variable {n : ℕ} (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A smooth Riemannian metric on the smooth `n`-manifold `M`. -/
abbrev SmoothMetric : Type _ :=
  ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)

variable {M}

/-- The vector field `X` is smooth. -/
def IsSmoothField (X : Π x : M, TangentSpace (𝓡 n) x) : Prop :=
  ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))

/-- `D` is the Levi-Civita connection of `g`: it is compatible with the metric,
`Z⟨X, Y⟩ = ⟨∇_Z X, Y⟩ + ⟨X, ∇_Z Y⟩`, and has no torsion, `∇_X Y - ∇_Y X = [X, Y]`.
In Mathlib `∇_Z X` at the point `x` is `D X x (Z x)`. -/
structure IsLeviCivita (g : SmoothMetric (n := n) M)
    (D : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)) : Prop where
  metric : ∀ X Y Z : Π x : M, TangentSpace (𝓡 n) x,
    IsSmoothField X → IsSmoothField Y → IsSmoothField Z → ∀ x : M,
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => g.inner y (X y) (Y y)) x (Z x) : ℝ) =
        g.inner x (D.toFun X x (Z x)) (Y x) + g.inner x (X x) (D.toFun Y x (Z x))
  torsion : ∀ X Y : Π x : M, TangentSpace (𝓡 n) x, IsSmoothField X → IsSmoothField Y →
    ∀ x : M, D.toFun Y x (X x) - D.toFun X x (Y x) = VectorField.mlieBracket (𝓡 n) X Y x

/-- `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z`, the curvature tensor of a connection. -/
noncomputable def curvature
    (D : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _))
    (X Y Z : Π x : M, TangentSpace (𝓡 n) x) (x : M) : TangentSpace (𝓡 n) x :=
  D.toFun (fun y => D.toFun Z y (Y y)) x (X x) - D.toFun (fun y => D.toFun Z y (X y)) x (Y x) -
    D.toFun Z x (VectorField.mlieBracket (𝓡 n) X Y x)

/-- The sectional curvature of `g` is nonpositive: `⟨R(X, Y) Y, X⟩ ≤ 0` for the curvature tensor of
the Levi-Civita connection. (The sectional curvature of the plane spanned by `X` and `Y` is this
number divided by the positive number `|X|² |Y|² - ⟨X, Y⟩²`.) The Levi-Civita connection exists and
is unique, so "for all `D`" means "for the Levi-Civita connection `D`". -/
def NonposSectional (g : SmoothMetric (n := n) M) : Prop :=
  ∀ D, IsLeviCivita g D → ∀ X Y : Π x : M, TangentSpace (𝓡 n) x,
    IsSmoothField X → IsSmoothField Y → ∀ x : M,
      g.inner x (curvature D X Y Y x) (X x) ≤ 0

end Riemannian

/-- Some smooth structure on the topological `n`-manifold `M` has a smooth Riemannian metric of
nonpositive sectional curvature. -/
def AdmitsNonpositiveCurvature (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M)
    (g : SmoothMetric (n := n) M), NonposSectional g

/-! ### The question -/

/-- There is an example in dimension `n`: a closed connected smooth `n`-manifold `M` with a metric
that induces its topology and is locally CAT(-1), such that the universal cover with the lifted
metric is CAT(-1) with boundary at infinity homeomorphic to the sphere of dimension `n - 1`, and
such that no smooth Riemannian metric on `M`, for the given or for any other smooth structure, has
nonpositive sectional curvature. -/
def HasExample (n : ℕ) : Prop :=
  ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
    (_ : IsManifold (𝓡 n) ∞ M),
    CompactSpace M ∧ ConnectedSpace M ∧ IsLocallyCATMinusOne M ∧
    (∃ (X : Type) (_ : MetricSpace X) (cov : X → M) (x : X), IsMetricUniversalCover cov ∧
      IsCAT ℍ X ∧ Nonempty (Rays x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ∧
    ¬ AdmitsNonpositiveCurvature n M

/-- The question of Davis, Januszkiewicz and Lafont, for closed manifolds. -/
def Question : Prop := ∃ n : ℕ, HasExample n

/-- The full answer that the written proof gives. NOT PROVED IN LEAN. -/
def FullAnswer : Prop := ∀ n : ℕ, 4 ≤ n → HasExample n

theorem question_of_fullAnswer (h : FullAnswer) : Question := ⟨4, h 4 le_rfl⟩

end SmoothCAT
