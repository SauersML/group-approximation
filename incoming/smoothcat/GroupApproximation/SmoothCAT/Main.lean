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

`groupTheorem : GroupTheorem`. The statement is in `GroupStatement.lean`. It has two published theorems as
hypotheses: closed PL 4-manifolds are smoothable, and the theorem of Lytchak, Nagano and Stadler on CAT(0)
4-manifolds. Everything else is proved in this folder. `mainTheorem` is the printed question.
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

/-- **The main theorem**, in dimension 4: the fundamental group forbids nonpositive curvature. -/
theorem groupTheorem : GroupTheorem := by
  intro hA hB
  obtain ⟨P, mP, c1, c2, c3, c4, ⟨cP, pl⟩, i, r, hri⟩ :=
    construction_of_parts subdivisionExists thickeningExists linksAfterSubdivision bodyTopology
      bodyIsManifold bodyMetric explicitGirth explicitConnected
  obtain ⟨cs, im⟩ := hA P ⟨cP, pl⟩
  obtain ⟨X, mX, cov, hcov, hcat, hcomp⟩ := cartanHadamard P c3 c4
  haveI : SimplyConnectedSpace X := hcov.simplyConnected
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨cX⟩ : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 4)) X) :=
    nonempty_chartedSpace hcov.isCoveringMap.isLocalHomeomorph
  haveI : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) X
  exact ⟨P, mP, cs, im, c1, c2, c4,
    ⟨X, mX, cov, x, hcov, hcat, hB X (catMinusOneIsCATZero X hcat) x⟩,
    groupForbids (hadamardCover_of_locallyHadamard locallyHadamard cartanHadamardZero)
      locallyHadamard cartanHadamardZero hcov.isCoveringMap hcov.surjective i r hri⟩

/-- The printed question of Davis, Januszkiewicz and Lafont, in dimension 4. -/
theorem mainTheorem : MainTheorem := fun hA hB => (groupTheorem hA hB).hasExample

end SmoothCAT
