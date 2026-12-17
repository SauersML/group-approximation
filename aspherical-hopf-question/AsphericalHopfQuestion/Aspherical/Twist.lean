/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft

/-!
# Turning the circle over a space, and directions of vectors

* `twist C`: for a map `C` from an open set `U` of `X` to the circle, `(t, x) ↦ (C x · exp (i t), x)`
  is a homeomorphism from the pairs with `|t| < π` and `x ∈ U` to an open subset of `Circle × X`.
* `direction`: the direction `v / ‖v‖` of a vector, as a point of the unit sphere.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology

noncomputable section

/-! ## 1. The angle -/

theorem continuous_circle_coe : Continuous fun z : Circle ↦ (z : ℂ) := continuous_subtypeVal

/-- The direction of a complex number is continuous away from zero. -/
theorem continuousOn_exp_arg :
    ContinuousOn (fun z : ℂ ↦ Circle.exp (Complex.arg z)) {z | z ≠ 0} := by
  have hi : IsInducing fun z : Circle ↦ (z : ℂ) :=
    (continuous_circle_coe.isClosedEmbedding Circle.coe_injective).isInducing
  refine hi.continuousOn_iff.2 ?_
  have h1 : ContinuousOn (fun z : ℂ ↦ z / ((‖z‖ : ℝ) : ℂ)) {z | z ≠ 0} :=
    continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
      fun z hz ↦ Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  refine h1.congr fun z hz ↦ ?_
  have h2 : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  change Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z / ((‖z‖ : ℝ) : ℂ)
  rw [eq_div_iff h2, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

section Twist

variable {X : Type*} [TopologicalSpace X] {C : X → Circle} {U : Set X}

theorem continuousOn_untwist (hC : ContinuousOn C U) :
    ContinuousOn (fun q : Circle × X ↦ (((C q.2)⁻¹ * q.1 : Circle) : ℂ)) {q | q.2 ∈ U} := by
  have h1 : ContinuousOn (fun q : Circle × X ↦ C q.2) {q | q.2 ∈ U} :=
    hC.comp continuous_snd.continuousOn fun _ hq ↦ hq
  exact continuous_circle_coe.comp_continuousOn (h1.inv.mul continuous_fst.continuousOn)

/-- **Turning the circle over an open set.** -/
def twist (hU : IsOpen U) (hC : ContinuousOn C U) :
    OpenPartialHomeomorph (ℝ × X) (Circle × X) where
  toFun p := (C p.2 * Circle.exp p.1, p.2)
  invFun q := (Complex.arg (((C q.2)⁻¹ * q.1 : Circle) : ℂ), q.2)
  source := {p | p.1 ∈ Ioo (-Real.pi) Real.pi ∧ p.2 ∈ U}
  target := {q | q.2 ∈ U ∧ (((C q.2)⁻¹ * q.1 : Circle) : ℂ) ∈ Complex.slitPlane}
  map_source' p hp := by
    refine ⟨hp.2, ?_⟩
    change (((C p.2)⁻¹ * (C p.2 * Circle.exp p.1) : Circle) : ℂ) ∈ Complex.slitPlane
    rw [inv_mul_cancel_left, Complex.mem_slitPlane_iff_arg, Circle.arg_exp hp.1.1 hp.1.2.le]
    exact ⟨hp.1.2.ne, Circle.coe_ne_zero _⟩
  map_target' q hq := ⟨⟨Complex.neg_pi_lt_arg _,
    lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.1 hq.2).1⟩, hq.1⟩
  left_inv' p hp := by
    refine Prod.ext ?_ rfl
    change Complex.arg (((C p.2)⁻¹ * (C p.2 * Circle.exp p.1) : Circle) : ℂ) = p.1
    rw [inv_mul_cancel_left, Circle.arg_exp hp.1.1 hp.1.2.le]
  right_inv' q _ := by
    refine Prod.ext ?_ rfl
    change C q.2 * Circle.exp (Complex.arg (((C q.2)⁻¹ * q.1 : Circle) : ℂ)) = q.1
    rw [Circle.exp_arg, mul_inv_cancel_left]
  open_source := (isOpen_Ioo.preimage continuous_fst).inter (hU.preimage continuous_snd)
  open_target := (continuousOn_untwist hC).isOpen_inter_preimage (hU.preimage continuous_snd)
    Complex.isOpen_slitPlane
  continuousOn_toFun := by
    have h1 : ContinuousOn (fun p : ℝ × X ↦ C p.2)
        {p | p.1 ∈ Ioo (-Real.pi) Real.pi ∧ p.2 ∈ U} :=
      hC.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    exact (h1.mul (Circle.exp.continuous.comp continuous_fst).continuousOn).prodMk
      continuous_snd.continuousOn
  continuousOn_invFun := by
    have h1 : ContinuousOn (fun q : Circle × X ↦ Complex.arg (((C q.2)⁻¹ * q.1 : Circle) : ℂ))
        {q | q.2 ∈ U ∧ (((C q.2)⁻¹ * q.1 : Circle) : ℂ) ∈ Complex.slitPlane} :=
      Complex.continuousOn_arg.comp ((continuousOn_untwist hC).mono fun _ hq ↦ hq.1)
        fun _ hq ↦ hq.2
    exact h1.prodMk continuous_snd.continuousOn

end Twist

/-! ## 2. Directions -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalized_mem {v : E} (h : v ≠ 0) : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

open scoped Classical in
/-- The direction of a vector.  At zero it is a given point `s₀`. -/
def direction (s₀ : Metric.sphere (0 : E) 1) (v : E) : Metric.sphere (0 : E) 1 :=
  if h : v = 0 then s₀ else ⟨‖v‖⁻¹ • v, normalized_mem h⟩

variable (s₀ : Metric.sphere (0 : E) 1)

theorem direction_val {v : E} (h : v ≠ 0) : (direction s₀ v : E) = ‖v‖⁻¹ • v := by
  unfold direction
  rw [dif_neg h]

theorem continuousOn_direction : ContinuousOn (direction s₀) {v : E | v ≠ 0} := by
  refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
  have h1 : ContinuousOn (fun v : E ↦ ‖v‖⁻¹ • v) {v | v ≠ 0} :=
    (continuous_norm.continuousOn.inv₀ fun v hv ↦ norm_ne_zero_iff.2 hv).smul continuousOn_id
  exact h1.congr fun v hv ↦ direction_val s₀ hv

end

end AsphericalHopfQuestion.Aspherical
