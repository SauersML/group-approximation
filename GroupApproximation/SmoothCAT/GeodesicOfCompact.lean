import GroupApproximation.SmoothCAT.Geodesics
import GroupApproximation.SmoothCAT.Parts

/-!
# A closed Riemannian manifold is a geodesic metric space

Mathlib defines the distance of a Riemannian metric as an infimum of lengths of paths, with values
in `[0, ∞]`, and shows that it induces the old topology. For a compact connected manifold we add:

* `riemannianEDist_lt_top`: the distance of any two points is finite;
* `exists_metricSpace`: so there is a metric in the sense of `MetricSpace`, with the old topology
  and with this distance;
* `isGeodesicSpace_of_isRiemannianManifold`: any two points are joined by a shortest path. Take a
  path that is almost shortest, and cut it at the right moment. By compactness this gives points
  that divide the distance exactly, and `isGeodesicSpace_of_seg` does the rest.

`exists_riemannian_metricSpace` puts this together: a compact connected manifold which admits a
metric of nonpositive sectional curvature is homeomorphic to a metric space `N` that is itself a
smooth manifold with such a metric `g`, and the distance of `N` is the distance of `g`
(`IsDistanceOf g`). Hence `LocallyHadamard` follows from `SmallBallsHadamard`, a statement about
small balls only (`locallyHadamard_of_smallBalls`).
-/

open Bundle Set Manifold Filter
open scoped ContDiff Topology

namespace SmoothCAT

noncomputable section

/-! ### The distance is finite -/

section Finite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- In a connected manifold any two points have finite distance. -/
theorem riemannianEDist_lt_top [PreconnectedSpace M] (x y : M) : riemannianEDist I x y < ⊤ := by
  have near : ∀ z : M, ∀ᶠ w in 𝓝 z, riemannianEDist I z w < ⊤ := fun z =>
    (eventually_riemannianEDist_lt I z zero_lt_one).mono fun w hw => hw.trans ENNReal.one_lt_top
  have op : IsOpen {z : M | riemannianEDist I x z < ⊤} := by
    rw [isOpen_iff_eventually]
    intro z hz
    filter_upwards [near z] with w hw
    have hz' : riemannianEDist I x z < ⊤ := hz
    have t : riemannianEDist I x w ≤ riemannianEDist I x z + riemannianEDist I z w :=
      riemannianEDist_triangle
    exact t.trans_lt (ENNReal.add_lt_top.2 ⟨hz', hw⟩)
  have cl : IsClosed {z : M | riemannianEDist I x z < ⊤} := by
    rw [← isOpen_compl_iff, isOpen_iff_eventually]
    intro z hz
    filter_upwards [near z] with w hw
    intro hw'
    have hw2 : riemannianEDist I x w < ⊤ := hw'
    have hw3 : riemannianEDist I w z < ⊤ := by
      rw [riemannianEDist_comm]
      exact hw
    have t : riemannianEDist I x z ≤ riemannianEDist I x w + riemannianEDist I w z :=
      riemannianEDist_triangle
    exact hz (t.trans_lt (ENNReal.add_lt_top.2 ⟨hw2, hw3⟩))
  have self : riemannianEDist I x x < ⊤ := by
    rw [riemannianEDist_self]
    exact ENNReal.zero_lt_top
  have e : {z : M | riemannianEDist I x z < ⊤} = Set.univ := IsClopen.eq_univ ⟨cl, op⟩ ⟨x, self⟩
  have k : y ∈ {z : M | riemannianEDist I x z < ⊤} := by
    rw [e]
    exact Set.mem_univ y
  exact k

end Finite

set_option backward.isDefEq.respectTransparency false in
/-- The distance of a Riemannian metric on a connected manifold is a metric with the old
topology. -/
theorem exists_metricSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [t : TopologicalSpace M]
    [T3Space M] [PreconnectedSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] :
    ∃ m : MetricSpace M, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t ∧
      ∀ x y : M, m.toPseudoMetricSpace.edist x y = riemannianEDist I x y :=
  ⟨@EMetricSpace.toMetricSpace M (EMetricSpace.ofRiemannianMetric I M)
    fun x y => (riemannianEDist_lt_top I x y).ne, rfl, fun _ _ => rfl⟩

/-! ### Shortest paths -/

section Geodesic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

include I

/-- On the way from `x` to `y` there is a point at distance `s` from `x`, whose distance from `y` is
as small as possible, up to `ε`. -/
theorem exists_almost_between (x y : M) {s : ℝ} (hs : s ∈ Icc 0 (dist x y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, dist x p = s ∧ dist p y < dist x y - s + ε := by
  have d0 : 0 ≤ dist x y := dist_nonneg
  have pos : 0 < dist x y + ε := by linarith
  have lt : riemannianEDist I x y < ENNReal.ofReal (dist x y + ε) := by
    rw [riemannianEDist_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff pos).2 (by linarith)
  obtain ⟨γ, g0, g1, gs, gl⟩ := exists_lt_of_riemannianEDist_lt lt
  -- the moment at which the path has distance `s` from `x`
  have c : ContinuousOn (fun t => dist x (γ t)) (Icc (0 : ℝ) 1) :=
    continuous_dist.comp_continuousOn (continuousOn_const.prodMk gs.continuousOn)
  have hs' : s ∈ Icc (dist x (γ 0)) (dist x (γ 1)) := by
    rw [g0, g1, dist_self]
    exact hs
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one c hs'
  have e' : dist x (γ t) = s := e
  have k1 : riemannianEDist I x (γ t) ≤ pathELength I γ 0 t :=
    riemannianEDist_le_pathELength (gs.mono (Icc_subset_Icc le_rfl ht.2)) g0 rfl ht.1
  have k2 : riemannianEDist I (γ t) y ≤ pathELength I γ t 1 :=
    riemannianEDist_le_pathELength (gs.mono (Icc_subset_Icc ht.1 le_rfl)) rfl g1 ht.2
  rw [riemannianEDist_eq, e'] at k1
  rw [riemannianEDist_eq] at k2
  have k3 : ENNReal.ofReal (s + dist (γ t) y) < ENNReal.ofReal (dist x y + ε) := by
    rw [ENNReal.ofReal_add hs.1 dist_nonneg]
    refine (add_le_add k1 k2).trans_lt ?_
    rw [pathELength_add ht.1 ht.2]
    exact gl
  have k4 := (ENNReal.ofReal_lt_ofReal_iff pos).1 k3
  exact ⟨γ t, e', by linarith⟩

/-- **A compact Riemannian manifold is a geodesic space.** -/
theorem isGeodesicSpace_of_isRiemannianManifold [CompactSpace M] : IsGeodesicSpace M := by
  refine isGeodesicSpace_of_seg fun x y s hs => exists_between_of_approx fun ε hε => ?_
  obtain ⟨p, h1, h2⟩ := exists_almost_between I x y hs hε
  exact ⟨p, by linarith, h2.le⟩

end Geodesic

/-! ### Closed manifolds of nonpositive curvature -/

/-- The distance of the metric space `N` is the one of the Riemannian metric `g`: the infimum of the
lengths of paths. -/
def IsDistanceOf {n : ℕ} {N : Type*} [MetricSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] (g : SmoothMetric (n := n) N) : Prop :=
  letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  IsRiemannianManifold (𝓡 n) N

set_option backward.isDefEq.respectTransparency false in
/-- A compact connected manifold with a metric of nonpositive sectional curvature is homeomorphic
to a metric space whose distance comes from such a metric. -/
theorem exists_riemannian_metricSpace {n : ℕ} {M : Type} [t : TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (hM : AdmitsNonpositiveCurvature n M) :
    ∃ (N : Type) (_ : MetricSpace N) (_ : M ≃ₜ N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N)
      (g : SmoothMetric (n := n) N), NonposSectional g ∧ IsDistanceOf g := by
  obtain ⟨c, i, g, hg⟩ := hM
  obtain ⟨m, hm, he⟩ : ∃ m : MetricSpace M,
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t ∧
        (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
         ∀ x y : M, m.toPseudoMetricSpace.edist x y = riemannianEDist (𝓡 n) x y) := by
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    haveI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
    exact exists_metricSpace (𝓡 n) M
  subst hm
  have d : IsDistanceOf g := by
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    have h : IsRiemannianManifold (𝓡 n) M := ⟨he⟩
    exact h
  exact ⟨M, m, Homeomorph.refl M, c, i, g, hg, d⟩

/-- What remains of PART 10A: in a closed Riemannian manifold of nonpositive sectional curvature
small balls are Hadamard spaces. -/
def SmallBallsHadamard : Prop :=
  ∀ (n : ℕ) (N : Type) [MetricSpace N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (g : SmoothMetric (n := n) N), IsDistanceOf g → NonposSectional g →
      ∀ b : N, ∃ r > 0, IsHadamard (Metric.ball b r)

set_option backward.isDefEq.respectTransparency false in
/-- **PART 10A from its statement about small balls.** -/
theorem locallyHadamard_of_smallBalls (h : SmallBallsHadamard) : LocallyHadamard := by
  intro n M _ _ _ _ hM
  obtain ⟨N, mN, e, cN, iN, g, hg, hd⟩ := exists_riemannian_metricSpace hM
  haveI : CompactSpace N := e.compactSpace
  haveI : ConnectedSpace N := e.surjective.connectedSpace e.continuous
  have hb := h n N g hd hg
  letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  haveI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x) := ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  haveI : IsRiemannianManifold (𝓡 n) N := hd
  exact ⟨N, mN, e, isGeodesicSpace_of_isRiemannianManifold (𝓡 n),
    fun b => hasEuclideanTangent (𝓡 n) b, hb⟩

end

end SmoothCAT
