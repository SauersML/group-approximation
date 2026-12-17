import GroupApproximation.SmoothCAT.Body
import GroupApproximation.SmoothCAT.BodyLink
import GroupApproximation.SmoothCAT.CartanHadamard
import GroupApproximation.SmoothCAT.Comparison
import GroupApproximation.SmoothCAT.ExplicitLinks
import GroupApproximation.SmoothCAT.HadamardCover
import GroupApproximation.SmoothCAT.Links
import GroupApproximation.SmoothCAT.NoCircles
import GroupApproximation.SmoothCAT.NoMetric
import GroupApproximation.SmoothCAT.SmallBalls
import GroupApproximation.SmoothCAT.SphericalComplex
import GroupApproximation.SmoothCAT.SphericalGlobal
import GroupApproximation.SmoothCAT.SphericalNearby
import GroupApproximation.SmoothCAT.Subdivision
import GroupApproximation.SmoothCAT.Thickening

/-!
# All parts together

`plGroupTheorem : HasPLGroupExample 4` has no hypotheses. `groupTheorem : GroupTheorem` follows from it and has
two published theorems as hypotheses: closed PL 4-manifolds are smoothable, and the theorem of Lytchak, Nagano
and Stadler on CAT(0) 4-manifolds. The statements are in `GroupStatement.lean`. Everything else is proved in
this folder. `mainTheorem` is the answer yes to the printed question in dimension 4, from the two published
theorems.
-/

open scoped Manifold ContDiff Topology UpperHalfPlane

namespace SmoothCAT

/-- The metric of the closed manifold. -/
theorem bodyMetric : BodyMetric := by
  refine bodyMetric_of_parts goodLinksHaveNoCircles
    (sphericalNearby linkMetricExists sphericalOfLocal) (bodyMetricExists ?_)
    (bodyLinkCondition linkMetricExists)
  classical
  intro V W _ _ K X
  exact isCompact_iff_compactSpace.1 (Body.isCompact_body K X)

/-- **The theorem without hypotheses**, in dimension 4: a closed piecewise linear manifold with a locally
CAT(-1) metric, whose fundamental group forbids nonpositive curvature. -/
theorem plGroupTheorem : HasPLGroupExample 4 := by
  obtain ⟨P, mP, c1, c2, c3, c4, ⟨cP, pl⟩, i, r, hri⟩ :=
    construction_of_parts subdivisionExists thickeningExists linksAfterSubdivision bodyTopology
      bodyIsManifold bodyMetric explicitGirth explicitConnected
  obtain ⟨X, mX, cov, hcov, hcat, hcomp⟩ := cartanHadamard P c3 c4
  haveI : SimplyConnectedSpace X := hcov.simplyConnected
  obtain ⟨cX⟩ : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 4)) X) :=
    nonempty_chartedSpace hcov.isCoveringMap.isLocalHomeomorph
  haveI : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) X
  exact ⟨P, mP, ⟨cP, pl⟩, c1, c2, c4, ⟨X, mX, cov, hcov, hcat, hcomp⟩,
    groupForbids (hadamardCover_of_locallyHadamard locallyHadamard cartanHadamardZero)
      locallyHadamard cartanHadamardZero hcov.isCoveringMap hcov.surjective i r hri⟩

/-- **The main theorem**, in dimension 4, from `plGroupTheorem` and the two published theorems: the first
gives the smooth structure, the second the sphere at infinity. -/
theorem groupTheorem : GroupTheorem := by
  intro hA hB
  obtain ⟨P, mP, pl, c1, c2, c4, ⟨X, mX, cov, hcov, hcat, hcomp⟩, hf⟩ := plGroupTheorem
  obtain ⟨cs, im⟩ := hA P pl
  haveI : SimplyConnectedSpace X := hcov.simplyConnected
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨cX⟩ : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 4)) X) :=
    nonempty_chartedSpace hcov.isCoveringMap.isLocalHomeomorph
  exact ⟨P, mP, cs, im, c1, c2, c4,
    ⟨X, mX, cov, x, hcov, hcat, hB X (catMinusOneIsCATZero X hcat) x⟩, hf⟩

/-- The answer yes to the printed question of Davis, Januszkiewicz and Lafont in dimension 4, from the two
published theorems. -/
theorem mainTheorem : MainTheorem := fun hA hB => (groupTheorem hA hB).hasExample

end SmoothCAT
