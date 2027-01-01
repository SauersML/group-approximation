/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Deform.Natural
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# A natural map that preserves volume is an isometry

The natural map carries the Busemann function of `b` to that of `Ψ b`, up to a constant, for almost
all `b`. The distance of two points is the largest difference of the values of a Busemann function.
So distances do not become smaller; they do not become larger either, since the derivative is an
isometry at every point. No theorem on coverings or on local isometries is needed.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Deform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {B : Type*} [MeasurableSpace B] {𝓗 : Space E B}

/-- The natural map carries Busemann functions to Busemann functions, up to constants. -/
theorem busemann_natural (𝓑 : Barycentre 𝓗) {Ψ : B → B} (hΨ : Admissible 𝓗 Ψ)
    (hiso : ∀ y v, ‖frameDeriv 𝓗.L (natural 𝓑 Ψ) y v‖ = ‖v‖) : ∀ᵐ b ∂𝓗.ν 0, ∀ y z,
    𝓗.β (Ψ b) (natural 𝓑 Ψ y) - 𝓗.β (Ψ b) (natural 𝓑 Ψ z) = 𝓗.β b y - 𝓗.β b z := by
  have hF : ∀ y, HasFDerivAt (natural 𝓑 Ψ) (fderiv ℝ (natural 𝓑 Ψ) y) y := fun y =>
    ((contDiff_natural 𝓑 hΨ).differentiable one_ne_zero y).hasFDerivAt
  filter_upwards [transport 𝓑 hΨ hiso] with b hb y z
  have h1 : ∀ y, HasFDerivAt (fun y => 𝓗.β (Ψ b) (natural 𝓑 Ψ y) - 𝓗.β b y)
      (0 : E →L[ℝ] ℝ) y := fun y => by
    have h2 := (HasFDerivAt.comp y (𝓗.deriv_β (Ψ b) (natural 𝓑 Ψ y)) (hF y)).sub (𝓗.deriv_β b y)
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have h3 := hb y v
    change ⟪𝓗.u (Ψ b) (natural 𝓑 Ψ y), 𝓗.L (natural 𝓑 Ψ y) (fderiv ℝ (natural 𝓑 Ψ) y v)⟫ -
      ⟪𝓗.u b y, 𝓗.L y v⟫ = 0
    rw [h3, sub_self]
  have h4 : 𝓗.β (Ψ b) (natural 𝓑 Ψ y) - 𝓗.β b y = 𝓗.β (Ψ b) (natural 𝓑 Ψ z) - 𝓗.β b z :=
    is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun y => (h1 y).differentiableAt)
      (fun y => (h1 y).fderiv) y z
  linarith

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem norm_L_fderiv_natural (𝓑 : Barycentre 𝓗) {Ψ : B → B}
    (hiso : ∀ y v, ‖frameDeriv 𝓗.L (natural 𝓑 Ψ) y v‖ = ‖v‖) (y v : E) :
    ‖𝓗.L (natural 𝓑 Ψ y) (fderiv ℝ (natural 𝓑 Ψ) y v)‖ = ‖𝓗.L y v‖ := by
  have h := hiso y (𝓗.L y v)
  rwa [frameDeriv_apply, ContinuousLinearEquiv.symm_apply_apply] at h

/-- Distances do not become smaller. -/
theorem dist_le_dist_natural (𝓑 : Barycentre 𝓗) {Ψ : B → B} (hΨ : Admissible 𝓗 Ψ)
    (hiso : ∀ y v, ‖frameDeriv 𝓗.L (natural 𝓑 Ψ) y v‖ = ‖v‖) (y z : E) :
    𝓗.dist y z ≤ 𝓗.dist (natural 𝓑 Ψ y) (natural 𝓑 Ψ z) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : ∀ᵐ b ∂𝓗.ν y, 𝓗.β (Ψ b) (natural 𝓑 Ψ y) - 𝓗.β (Ψ b) (natural 𝓑 Ψ z) =
      𝓗.β b y - 𝓗.β b z := by
    filter_upwards [(𝓗.ac y 0).ae_le (busemann_natural 𝓑 hΨ hiso)] with b hb
    exact hb y z
  have h2 : ∃ᵐ b ∂𝓗.ν y, 𝓗.dist y z - ε < 𝓗.β b y - 𝓗.β b z :=
    frequently_ae_iff.2 (𝓗.le_β y z ε hε)
  obtain ⟨b, hb1, hb2⟩ := (h2.and_eventually h1).exists
  have h3 := 𝓗.β_le (Ψ b) (natural 𝓑 Ψ y) (natural 𝓑 Ψ z)
  linarith

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Distances do not become larger. -/
theorem dist_natural_le_dist (𝓑 : Barycentre 𝓗) {Ψ : B → B} (hΨ : Admissible 𝓗 Ψ)
    (hiso : ∀ y v, ‖frameDeriv 𝓗.L (natural 𝓑 Ψ) y v‖ = ‖v‖) (y z : E) :
    𝓗.dist (natural 𝓑 Ψ y) (natural 𝓑 Ψ z) ≤ 𝓗.dist y z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨b, hb⟩ := (frequently_ae_iff.2
    (𝓗.le_β (natural 𝓑 Ψ y) (natural 𝓑 Ψ z) ε hε)).exists
  obtain ⟨c, c', h0, h1, hc⟩ := 𝓗.path y z
  have hF : ∀ y, HasFDerivAt (natural 𝓑 Ψ) (fderiv ℝ (natural 𝓑 Ψ) y) y := fun y =>
    ((contDiff_natural 𝓑 hΨ).differentiable one_ne_zero y).hasFDerivAt
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t => -𝓗.β b (natural 𝓑 Ψ (c t)))
      (-⟪𝓗.u b (natural 𝓑 Ψ (c t)), 𝓗.L (natural 𝓑 Ψ (c t))
        (fderiv ℝ (natural 𝓑 Ψ) (c t) (c' t))⟫) t := fun t ht =>
    ((HasFDerivAt.comp (c t) (𝓗.deriv_β b (natural 𝓑 Ψ (c t))) (hF (c t))).comp_hasDerivAt t
      (hc t ht).1).neg
  have h2 := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    (f := fun t => -𝓗.β b (natural 𝓑 Ψ (c t))) (C := 𝓗.dist y z)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hd t (interior_subset ht)).deriv]
      refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      rw [𝓗.norm_u, one_mul, norm_L_fderiv_natural 𝓑 hiso]
      exact (hc t (interior_subset ht)).2)
    0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [h0, h1] at h2
  linarith

/-- **A natural map whose derivative is an isometry at every point preserves the distance.** -/
theorem dist_natural (𝓑 : Barycentre 𝓗) {Ψ : B → B} (hΨ : Admissible 𝓗 Ψ)
    (hiso : ∀ y v, ‖frameDeriv 𝓗.L (natural 𝓑 Ψ) y v‖ = ‖v‖) (y z : E) :
    𝓗.dist (natural 𝓑 Ψ y) (natural 𝓑 Ψ z) = 𝓗.dist y z :=
  le_antisymm (dist_natural_le_dist 𝓑 hΨ hiso y z) (dist_le_dist_natural 𝓑 hΨ hiso y z)

theorem natural_injective (𝓑 : Barycentre 𝓗) {Ψ : B → B} (hΨ : Admissible 𝓗 Ψ)
    (hiso : ∀ y v, ‖frameDeriv 𝓗.L (natural 𝓑 Ψ) y v‖ = ‖v‖) : Function.Injective (natural 𝓑 Ψ) := fun y z h => by
  refine 𝓗.eq_of_dist y z ?_
  rw [← dist_natural 𝓑 hΨ hiso, h, 𝓗.dist_self]

omit [BorelSpace E] in
theorem isOpenMap_natural (𝓑 : Barycentre 𝓗) {Ψ : B → B} (hΨ : Admissible 𝓗 Ψ)
    (hiso : ∀ y v, ‖frameDeriv 𝓗.L (natural 𝓑 Ψ) y v‖ = ‖v‖) : IsOpenMap (natural 𝓑 Ψ) := by
  let D : E → E →ₗᵢ[ℝ] E := fun y =>
    ⟨(frameDeriv 𝓗.L (natural 𝓑 Ψ) y).toLinearMap, hiso y⟩
  let A : E → E ≃L[ℝ] E := fun y =>
    (𝓗.L y).trans (((D y).toLinearIsometryEquiv rfl).toContinuousLinearEquiv.trans
      (𝓗.L (natural 𝓑 Ψ y)).symm)
  have hA : ∀ y, (A y : Lin E) = fderiv ℝ (natural 𝓑 Ψ) y := fun y => by
    refine ContinuousLinearMap.ext fun v => ?_
    change (𝓗.L (natural 𝓑 Ψ y)).symm (frameDeriv 𝓗.L (natural 𝓑 Ψ) y (𝓗.L y v)) = _
    rw [frameDeriv_apply, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  refine isOpenMap_of_hasStrictFDerivAt_equiv (f' := A) fun y => ?_
  rw [hA y]
  exact (contDiff_natural 𝓑 hΨ).contDiffAt.hasStrictFDerivAt
    ((contDiff_natural 𝓑 hΨ).contDiffAt.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero

theorem natural_surjective (𝓑 : Barycentre 𝓗) {Ψ : B → B} (hΨ : Admissible 𝓗 Ψ)
    (hiso : ∀ y v, ‖frameDeriv 𝓗.L (natural 𝓑 Ψ) y v‖ = ‖v‖) : Function.Surjective (natural 𝓑 Ψ) := by
  have h1 : IsOpen (Set.range (natural 𝓑 Ψ)) := (isOpenMap_natural 𝓑 hΨ hiso).isOpen_range
  have h2 : IsClosed (Set.range (natural 𝓑 Ψ)) := by
    refine isClosed_of_closure_subset fun w hw => ?_
    obtain ⟨r, hr⟩ : ∃ r, 𝓗.dist (natural 𝓑 Ψ 0) w < r := ⟨_, lt_add_one _⟩
    have h3 : IsOpen {v | 𝓗.dist (natural 𝓑 Ψ 0) v < r} :=
      isOpen_lt (𝓗.dist_cont _) continuous_const
    have h4 : w ∈ {v | 𝓗.dist (natural 𝓑 Ψ 0) v < r} := hr
    have h5 := h3.inter_closure ⟨h4, hw⟩
    have h6 : IsClosed (natural 𝓑 Ψ '' {z | 𝓗.dist 0 z ≤ r}) :=
      ((𝓗.proper 0 r).image (contDiff_natural 𝓑 hΨ).continuous).isClosed
    have h7 : {v | 𝓗.dist (natural 𝓑 Ψ 0) v < r} ∩ Set.range (natural 𝓑 Ψ) ⊆
        natural 𝓑 Ψ '' {z | 𝓗.dist 0 z ≤ r} := by
      rintro _ ⟨hv, z, rfl⟩
      refine ⟨z, ?_, rfl⟩
      have h8 : 𝓗.dist (natural 𝓑 Ψ 0) (natural 𝓑 Ψ z) < r := hv
      rw [dist_natural 𝓑 hΨ hiso] at h8
      exact h8.le
    exact Set.image_subset_range _ _ (closure_minimal h7 h6 h5)
  haveI : PreconnectedSpace E := ⟨(convex_univ : Convex ℝ (Set.univ : Set E)).isPreconnected⟩
  exact Set.range_eq_univ.1 (IsClopen.eq_univ ⟨h2, h1⟩ (Set.range_nonempty _))

/-- **A natural map with Jacobian `±1` everywhere is an isometry of the space onto itself.** -/
theorem natural_isometry (𝓑 : Barycentre 𝓗) {Ψ : B → B} (hΨ : Admissible 𝓗 Ψ)
    (hjac : ∀ y, |(frameDeriv 𝓗.L (natural 𝓑 Ψ) y).det| = 1) :
    Function.Bijective (natural 𝓑 Ψ) ∧
      ∀ y z, 𝓗.dist (natural 𝓑 Ψ y) (natural 𝓑 Ψ z) = 𝓗.dist y z := by
  have hiso : ∀ y v, ‖frameDeriv 𝓗.L (natural 𝓑 Ψ) y v‖ = ‖v‖ := fun y =>
    (𝓑.jac Ψ hΨ.measurable hΨ.noAtoms y).2 (hjac y)
  exact ⟨⟨natural_injective 𝓑 hΨ hiso, natural_surjective 𝓑 hΨ hiso⟩, dist_natural 𝓑 hΨ hiso⟩

end QuaternionicCayleyMERigidity.Lib.Taut.Deform
