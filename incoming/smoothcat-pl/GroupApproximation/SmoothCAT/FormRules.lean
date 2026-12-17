import GroupApproximation.SmoothCAT.ChartData

/-!
# Two rules for derivatives of families of bilinear maps

The product rule for `y ↦ G y (a y) (b y)` (`fderiv_form_apply`), and the derivative of
`y ↦ Γ y a b` for constant vectors `a` and `b` (`fderiv_symbol_apply`).

Both come from the rule for one variable, `y ↦ T y (a y)`, for a family of linear maps into any
normed space `W`, used twice. So no proof here has to look for the structure of a normed space on
the bilinear maps. These rules serve `ChartOfMetric`. They have their own file because that file
sets an option which makes such a search very slow.
-/

open Set
open scoped ContDiff Topology

namespace SmoothCAT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {z : E}

section Family

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T : E → E →L[ℝ] W}

/-- The product rule for `y ↦ T y (a y)`. -/
theorem fderiv_family_apply {a : E → E} (hT : DifferentiableAt ℝ T z)
    (ha : DifferentiableAt ℝ a z) (c : E) :
    fderiv ℝ (fun y => T y (a y)) z c = fderiv ℝ T z c (a z) + T z (fderiv ℝ a z c) := by
  have d : HasFDerivAt (fun y => T y (a y))
      ((T z).comp (fderiv ℝ a z) + (fderiv ℝ T z).flip (a z)) z :=
    hT.hasFDerivAt.clm_apply ha.hasFDerivAt
  rw [d.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  exact add_comm _ _

/-- The derivative of `y ↦ T y a`, for a constant vector `a`. -/
theorem fderiv_family_const (hT : DifferentiableAt ℝ T z) (a c : E) :
    fderiv ℝ (fun y => T y a) z c = fderiv ℝ T z c a := by
  have k : fderiv ℝ (fun y => T y a) z c =
      fderiv ℝ T z c a + T z (fderiv ℝ (fun _ : E => a) z c) :=
    fderiv_family_apply (a := fun _ => a) hT (differentiableAt_const a) c
  have e : fderiv ℝ (fun _ : E => a) z = 0 := by simp
  rw [k, e, zero_apply, map_zero, add_zero]

variable {m : WithTop ℕ∞}

theorem differentiableAt_family (hU : IsOpen U) (hT : ContDiffOn ℝ m T U) (hm : m ≠ 0)
    (hz : z ∈ U) {a : E → E} (ha : DifferentiableAt ℝ a z) :
    DifferentiableAt ℝ (fun y => T y (a y)) z :=
  ((hT.contDiffAt (hU.mem_nhds hz)).differentiableAt hm).clm_apply ha

theorem fderiv_family_apply_of_contDiffOn (hU : IsOpen U) (hT : ContDiffOn ℝ m T U) (hm : m ≠ 0)
    (hz : z ∈ U) {a : E → E} (ha : DifferentiableAt ℝ a z) (c : E) :
    fderiv ℝ (fun y => T y (a y)) z c = fderiv ℝ T z c (a z) + T z (fderiv ℝ a z c) :=
  fderiv_family_apply ((hT.contDiffAt (hU.mem_nhds hz)).differentiableAt hm) ha c

theorem fderiv_family_const_of_contDiffOn (hU : IsOpen U) (hT : ContDiffOn ℝ m T U) (hm : m ≠ 0)
    (hz : z ∈ U) (a c : E) : fderiv ℝ (fun y => T y a) z c = fderiv ℝ T z c a :=
  fderiv_family_const ((hT.contDiffAt (hU.mem_nhds hz)).differentiableAt hm) a c

end Family

/-- The product rule for `y ↦ G y (a y) (b y)`. -/
theorem fderiv_form_apply {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hz : z ∈ U) {a b : E → E} (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (c : E) :
    fderiv ℝ (fun y => G y (a y) (b y)) z c =
      fderiv ℝ G z c (a z) (b z) + G z (fderiv ℝ a z c) (b z) + G z (a z) (fderiv ℝ b z c) := by
  have d : DifferentiableAt ℝ (fun y => G y (a y)) z :=
    differentiableAt_family (W := E →L[ℝ] ℝ) hU hG infty_ne_zero hz ha
  have s1 : fderiv ℝ (fun y => G y (a y)) z c = fderiv ℝ G z c (a z) + G z (fderiv ℝ a z c) :=
    fderiv_family_apply_of_contDiffOn (W := E →L[ℝ] ℝ) hU hG infty_ne_zero hz ha c
  have s2 : fderiv ℝ (fun y => G y (a y) (b y)) z c =
      fderiv ℝ (fun y => G y (a y)) z c (b z) + G z (a z) (fderiv ℝ b z c) :=
    fderiv_family_apply (W := ℝ) (T := fun y => G y (a y)) d hb c
  rw [s2, s1, add_apply]

/-- The derivative of `y ↦ Γ y a b`, for constant vectors `a` and `b`. -/
theorem fderiv_symbol_apply {Γ : E → E →L[ℝ] E →L[ℝ] E} (hU : IsOpen U) (hΓ : ContDiffOn ℝ 2 Γ U)
    (hz : z ∈ U) (a b c : E) : fderiv ℝ (fun y => Γ y a b) z c = fderiv ℝ Γ z c a b := by
  have d : DifferentiableAt ℝ (fun y => Γ y a) z :=
    differentiableAt_family (W := E →L[ℝ] E) (a := fun _ => a) hU hΓ two_ne_zero hz
      (differentiableAt_const a)
  have s1 : fderiv ℝ (fun y => Γ y a) z c = fderiv ℝ Γ z c a :=
    fderiv_family_const_of_contDiffOn (W := E →L[ℝ] E) hU hΓ two_ne_zero hz a c
  have s2 : fderiv ℝ (fun y => Γ y a b) z c = fderiv ℝ (fun y => Γ y a) z c b :=
    fderiv_family_const (W := E) (T := fun y => Γ y a) d b c
  rw [s2, s1]

end SmoothCAT
