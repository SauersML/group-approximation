import GroupApproximation.SmoothCAT.Assumed

/-!
# The statement about the fundamental group

`HasExample` says that a certain closed manifold `M` has no Riemannian metric of nonpositive sectional
curvature, for any smooth structure. Here is the stronger statement: the fundamental group of `M` forbids
such a metric, also on every other closed manifold with this group, of every dimension, and even if the
group is only a subgroup.

This is more than the printed question asks. If one keeps the given smooth structure, the printed question
also has a short answer in dimension 4 from other work: the connected sum of a closed hyperbolic manifold
`X` and one of the exotic spheres of OpenAI's preprint of December 2026 (A. Verjovsky, arXiv:2612.09805,
Corollary 25). That manifold is homeomorphic to `X`, so it satisfies neither `HasExample`, which speaks of
all smooth structures, nor `HasGroupExample`.

Here `N` is closed; complete `N` that are not compact are not covered. This file only states.
-/

open scoped Manifold ContDiff Topology UpperHalfPlane

namespace SmoothCAT

/-- The fundamental group of `M` is not isomorphic to a subgroup of the fundamental group of any closed
connected smooth manifold `N`, of any dimension, that has a Riemannian metric of nonpositive sectional
curvature. -/
def GroupForbidsNonpositiveCurvature (M : Type) [TopologicalSpace M] : Prop :=
  ∀ (m : ℕ) (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N],
    AdmitsNonpositiveCurvature m N → ∀ (p : M) (q : N)
      (θ : FundamentalGroup M p →* FundamentalGroup N q), ¬ Function.Injective θ

/-- As `HasExample`, but it is the fundamental group that forbids nonpositive curvature. -/
def HasGroupExample (n : ℕ) : Prop :=
  ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
    (_ : IsManifold (𝓡 n) ∞ M),
    CompactSpace M ∧ ConnectedSpace M ∧ IsLocallyCATMinusOne M ∧
    (∃ (X : Type) (_ : MetricSpace X) (cov : X → M) (x : X), IsMetricUniversalCover cov ∧
      IsCAT ℍ X ∧ Nonempty (Rays x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ∧
    GroupForbidsNonpositiveCurvature M

/-- The stronger statement implies the printed one. -/
theorem HasGroupExample.hasExample {n : ℕ} (h : HasGroupExample n) : HasExample n := by
  obtain ⟨M, mM, cM, sM, k1, k2, k3, k4, k5⟩ := h
  refine ⟨M, mM, cM, sM, k1, k2, k3, k4, fun hM => ?_⟩
  obtain ⟨p⟩ : Nonempty M := inferInstance
  exact k5 n M hM p p (MonoidHom.id _) Function.injective_id

/-- Proved for `n = 4` without any hypothesis (`plGroupTheorem`): there is a closed piecewise linear manifold
`M` of dimension `n` with a locally CAT(-1) metric, whose universal cover is a complete CAT(-1) space, and the
fundamental group of `M` forbids nonpositive curvature. Compared with `HasGroupExample`, two things are missing:
a smooth structure on `M`, and that the boundary at infinity is a sphere. -/
def HasPLGroupExample (n : ℕ) : Prop :=
  ∃ (M : Type) (_ : MetricSpace M), HasPLStructure n M ∧
    CompactSpace M ∧ ConnectedSpace M ∧ IsLocallyCATMinusOne M ∧
    (∃ (X : Type) (_ : MetricSpace X) (cov : X → M), IsMetricUniversalCover cov ∧
      IsCAT ℍ X ∧ CompleteSpace X) ∧
    GroupForbidsNonpositiveCurvature M

/-- The theorem in dimension 4, with the two published theorems of `Assumed.lean` as hypotheses. -/
def GroupTheorem : Prop :=
  SmoothingOfPLFourManifolds → BoundaryOfCATZeroFourManifold → HasGroupExample 4

end SmoothCAT
