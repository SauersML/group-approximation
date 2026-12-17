import GroupApproximation.SmoothCAT.ChartGeodesic
import GroupApproximation.SmoothCAT.GeodesicOfCompact
import GroupApproximation.SmoothCAT.RiemannianLocal

/-!
# Small balls of a manifold of nonpositive curvature are Hadamard spaces

The end of PART 10A. In the chart at `p` the metric satisfies `ChartData`
(`chartData_chartMetric`), so there is an exponential map in the chart
(`ChartData.exists_isChartExp`), so there are exponential maps
on the manifold that do not shrink distances (`exists_hasExpMaps`), so small balls about `p` are
Hadamard spaces (`HasExpMaps.isHadamard_ball`).
-/

open Bundle Set Manifold Metric
open scoped ContDiff Topology

namespace SmoothCAT

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- **In a closed Riemannian manifold of nonpositive sectional curvature small balls are Hadamard
spaces.** -/
theorem smallBallsHadamard : SmallBallsHadamard := by
  intro n N _ _ _ _ _ g hd hK p
  letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  haveI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x) := ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  haveI : IsRiemannianManifold (𝓡 n) N := hd
  obtain ⟨_, _, _, _, H⟩ :=
    (chartData_chartMetric g p hK).exists_isChartExp (mem_extChartAt_target (I := 𝓡 n) p)
  obtain ⟨r, r0, h⟩ := exists_hasExpMaps p g (fun _ _ _ => rfl) H
  exact ⟨r, r0, h.isHadamard_ball⟩

/-- **PART 10A**: a closed manifold with a metric of nonpositive sectional curvature is homeomorphic
to a geodesic space whose small balls are Hadamard spaces. -/
theorem locallyHadamard : LocallyHadamard :=
  locallyHadamard_of_smallBalls smallBallsHadamard

end

end SmoothCAT
