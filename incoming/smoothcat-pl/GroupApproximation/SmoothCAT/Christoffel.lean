import GroupApproximation.SmoothCAT.ChartData

/-!
# The Christoffel symbols of a metric on an open set

`G` is a smooth Riemannian metric on an open set `U` of a vector space of finite dimension.
`christoffel G z a b` is the vector `∇_a b` at `z`, defined by Koszul's formula for constant fields.
Here: it is smooth in `z`, symmetric, and compatible with `G`. So all conditions of `ChartData`
except the one on the curvature hold for each metric (`chartData_of_curv`).
-/

open Set
open scoped ContDiff Topology

namespace SmoothCAT

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `B ↦ B.flip`, as a linear map. -/
noncomputable def flipL (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
  ((ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).toContinuousLinearEquiv :
    (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)

/-- `(A + B - C) / 2` for linear maps into any normed space. (For maps into bilinear forms the
instances are not found on their own, so they are given by hand in `lowerChristoffel`.) -/
noncomputable def halfSum {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A B C : V →L[ℝ] W) : V →L[ℝ] W :=
  (1 / 2 : ℝ) • (A + B - C)

/-- Half the sum `DG(c)(a, b) + DG(a)(c, b) - DG(b)(c, a)`, as a linear form in `b`. -/
noncomputable def lowerChristoffel (G : V → V →L[ℝ] V →L[ℝ] ℝ) (z : V) :
    V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
  @halfSum V _ _ (V →L[ℝ] V →L[ℝ] ℝ) inferInstance inferInstance (fderiv ℝ G z)
    (fderiv ℝ G z).flip ((flipL V).comp (fderiv ℝ G z).flip)

theorem lowerChristoffel_apply (G : V → V →L[ℝ] V →L[ℝ] ℝ) (z c a b : V) :
    lowerChristoffel G z c a b =
      1 / 2 * (fderiv ℝ G z c a b + fderiv ℝ G z a c b - fderiv ℝ G z b c a) :=
  rfl

/-- The vector `∇_c a` at `z`, for constant fields `c` and `a`. -/
noncomputable def christoffel (G : V → V →L[ℝ] V →L[ℝ] ℝ) (z : V) : V →L[ℝ] V →L[ℝ] V :=
  (ContinuousLinearMap.compL ℝ V (V →L[ℝ] ℝ) V (G z).inverse).comp (lowerChristoffel G z)

theorem christoffel_eq (G : V → V →L[ℝ] V →L[ℝ] ℝ) (z c a : V) :
    christoffel G z c a = (G z).inverse (lowerChristoffel G z c a) :=
  rfl

/-- The derivative of a smooth map in a fixed direction is smooth. -/
theorem contDiffOn_fderiv_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set V}
    {B : V → W} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) (c : V) :
    ContDiffOn ℝ 2 (fun z => fderiv ℝ B z c) U :=
  (hB.fderiv_of_isOpen hU two_add_one_le_infty).clm_apply contDiffOn_const

variable [FiniteDimensional ℝ V]

/-- A positive form gives an invertible map to the dual space. -/
theorem isInvertible_of_pos (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : ∀ v, v ≠ 0 → 0 < B v v) :
    B.IsInvertible := by
  obtain ⟨S, hS⟩ := exists_sharp B hB
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := S) ?_ ?_
  · exact ContinuousLinearMap.ext fun φ => ContinuousLinearMap.ext fun v => hS φ v
  · refine ContinuousLinearMap.ext fun u => ?_
    exact eq_of_metric_eq hB fun w => hS (B u) w

section Metric

variable {U : Set V} {G : V → V →L[ℝ] V →L[ℝ] ℝ} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
  (sym : ∀ z ∈ U, ∀ a b, G z a b = G z b a) (pos : ∀ z ∈ U, ∀ a, a ≠ 0 → 0 < G z a a)

include pos in
theorem christoffel_spec {z : V} (hz : z ∈ U) (c a b : V) :
    G z (christoffel G z c a) b =
      1 / 2 * (fderiv ℝ G z c a b + fderiv ℝ G z a c b - fderiv ℝ G z b c a) := by
  have k := (isInvertible_of_pos (G z) (pos z hz)).self_apply_inverse (lowerChristoffel G z c a)
  rw [← lowerChristoffel_apply, christoffel_eq, k]

include hU hG sym in
omit [FiniteDimensional ℝ V] in
/-- The derivative of a symmetric form is symmetric. -/
theorem fderiv_metric_symm {z : V} (hz : z ∈ U) (c a b : V) :
    fderiv ℝ G z c a b = fderiv ℝ G z c b a := by
  have d : HasFDerivAt G (fderiv ℝ G z) z :=
    ((hG.contDiffAt (hU.mem_nhds hz)).differentiableAt infty_ne_zero).hasFDerivAt
  have d1 : ∀ v w : V, HasFDerivAt (fun y => G y v w) (((fderiv ℝ G z).flip v).flip w) z := by
    intro v w
    have k := (d.clm_apply (hasFDerivAt_const v z)).clm_apply (hasFDerivAt_const w z)
    refine k.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
    simp
  have e : (fun y => G y a b) =ᶠ[𝓝 z] fun y => G y b a := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact sym y hy a b
  have k := (d1 a b).unique ((d1 b a).congr_of_eventuallyEq e)
  exact congrArg (fun L : V →L[ℝ] ℝ => L c) k

include hU hG pos in
theorem contDiffOn_christoffel : ContDiffOn ℝ 2 (christoffel G) U := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hG2 : ContDiffOn ℝ 2 G U := hG.of_le two_le_infty
  have hD3 : ∀ c a b : V, ContDiffOn ℝ 2 (fun z => fderiv ℝ G z c a b) U := fun c a b =>
    ((contDiffOn_fderiv_apply hU hG c).clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hL : ∀ c a : V, ContDiffOn ℝ 2 (fun z => lowerChristoffel G z c a) U := by
    intro c a
    rw [contDiffOn_clm_apply]
    intro b
    simp only [lowerChristoffel_apply]
    exact (contDiffOn_const (c := (1 / 2 : ℝ))).mul
      (((hD3 c a b).add (hD3 a c b)).sub (hD3 b c a))
  have hI : ContDiffOn ℝ 2 (fun z => (G z).inverse) U := fun z hz =>
    ((isInvertible_of_pos (G z) (pos z hz)).contDiffAt_map_inverse).comp_contDiffWithinAt z
      (hG2 z hz)
  rw [contDiffOn_clm_apply]
  intro c
  rw [contDiffOn_clm_apply]
  intro a
  exact hI.clm_apply (hL c a)

include hU hG sym pos in
/-- A smooth metric with its Christoffel symbols satisfies all conditions of `ChartData`, if the
curvature is nonpositive. -/
theorem chartData_of_curv
    (curv : ∀ z ∈ U, ∀ a b, G z (chartCurv (christoffel G) z a b b) a ≤ 0) :
    ChartData U G (christoffel G) where
  isOpen := hU
  smooth_G := hG.of_le one_le_infty
  smooth_Γ := contDiffOn_christoffel hU hG pos
  symm_G := sym
  pos := pos
  symm_Γ := by
    intro z hz a b
    refine eq_of_metric_eq (pos z hz) fun w => ?_
    rw [christoffel_spec pos hz, christoffel_spec pos hz, fderiv_metric_symm hU hG sym hz w a b]
    ring
  compat := by
    intro z hz c a b
    rw [sym z hz a, christoffel_spec pos hz, christoffel_spec pos hz,
      fderiv_metric_symm hU hG sym hz c b a, fderiv_metric_symm hU hG sym hz b c a,
      fderiv_metric_symm hU hG sym hz a c b]
    ring
  curv := curv

end Metric

end SmoothCAT
