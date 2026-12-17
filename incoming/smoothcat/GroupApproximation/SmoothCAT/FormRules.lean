import GroupApproximation.SmoothCAT.ChartData

/-!
# Two rules for derivatives of families of bilinear maps

The product rule for `y ↦ G y (a y) (b y)` (`fderiv_form_apply`), and the derivative of
`y ↦ Γ y a b` for constant vectors `a` and `b` (`fderiv_symbol_apply`).
They serve `ChartOfMetric`. They have their own file because Lean finds the
instances on the spaces of bilinear maps in time only if few namespaces are open.
-/

open Set
open scoped ContDiff Topology

namespace SmoothCAT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {z : E}

/-- The product rule for `y ↦ G y (a y) (b y)`. -/
theorem fderiv_form_apply {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hz : z ∈ U) {a b : E → E} (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (c : E) :
    fderiv ℝ (fun y => G y (a y) (b y)) z c =
      fderiv ℝ G z c (a z) (b z) + G z (fderiv ℝ a z c) (b z) + G z (a z) (fderiv ℝ b z c) := by
  have dG : HasFDerivAt G (fderiv ℝ G z) z :=
    ((hG.contDiffAt (hU.mem_nhds hz)).differentiableAt infty_ne_zero).hasFDerivAt
  have d : HasFDerivAt (fun y => G y (a y) (b y)) _ z :=
    (dG.clm_apply ha.hasFDerivAt).clm_apply hb.hasFDerivAt
  rw [d.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  ring

/-- The derivative of `y ↦ Γ y a b`, for constant vectors `a` and `b`. -/
theorem fderiv_symbol_apply {Γ : E → E →L[ℝ] E →L[ℝ] E} (hU : IsOpen U) (hΓ : ContDiffOn ℝ 2 Γ U)
    (hz : z ∈ U) (a b c : E) : fderiv ℝ (fun y => Γ y a b) z c = fderiv ℝ Γ z c a b := by
  have dΓ : HasFDerivAt Γ (fderiv ℝ Γ z) z :=
    ((hΓ.contDiffAt (hU.mem_nhds hz)).differentiableAt two_ne_zero).hasFDerivAt
  have d : HasFDerivAt (fun y => Γ y a b) (((fderiv ℝ Γ z).flip a).flip b) z := by
    have k := (dΓ.clm_apply (hasFDerivAt_const a z)).clm_apply (hasFDerivAt_const b z)
    refine k.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
  exact congrArg (fun L : E →L[ℝ] E => L c) d.fderiv

end SmoothCAT
