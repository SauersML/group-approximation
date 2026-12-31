/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Density.Degree
public import RankOneMERigidity.Taut.Frame.Main
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.RingTheory.Complex

/-!
# Two closed `L²` forms of middle degree that do not pair to zero

`φ y = y / √(1 + |y|²)` maps the chart onto the unit ball. The forms are the pullbacks by `φ` of
constant forms: for `ℝ`, of the determinants of the first and of the last half of the coordinates;
for `ℂ`, of the holomorphic volume form and of its conjugate. Their pairing integrates to a nonzero
multiple of the volume of the ball. In the orthonormal frames, `dφ` is `M = dφ ∘ frame⁻¹`, and this
gives their square integrability.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal ContDiff ComplexConjugate

namespace RankOneMERigidity.Lib.Forms

open Lib.Taut Lib.Taut.Deform

/-- A pointwise bound in the frames which is square integrable. -/
def Decaying {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {B : Type*} [MeasurableSpace B]
    (𝓗 : Space V B) {k : ℕ} (a : V → Form V k) : Prop :=
  ∃ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (∀ y, ‖normz 𝓗 a y‖ ≤ C * (√(1 + ‖y‖ ^ 2))⁻¹ ^ q) ∧
    Integrable (fun y => ((√(1 + ‖y‖ ^ 2))⁻¹ ^ q) ^ 2) 𝓗.vol

/-- There are two closed forms of middle degree, square integrable and with explicit decay,
which do not pair to zero. -/
def HasTestPair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {B : Type*} [MeasurableSpace B]
    (𝓗 : Space V B) {m : ℕ} (e : Module.Basis (Fin ((m + 1) + (m + 1))) ℝ V) : Prop :=
  ∃ a b : V → Form V (m + 1), ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
    (∀ y, extDeriv a y = 0) ∧ (∀ y, extDeriv b y = 0) ∧
    MemLp (normz 𝓗 a) 2 𝓗.vol ∧ MemLp (normz 𝓗 b) 2 𝓗.vol ∧
    Decaying 𝓗 a ∧ Decaying 𝓗 b ∧ ∫ y, pair e (a y) (b y) ≠ 0

section Radial

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  [MeasurableSpace K] [BorelSpace K] {n : ℕ}

/-- The map of the chart onto the unit ball. -/
noncomputable def radial (y : V K n) : V K n := (√(1 + ‖y‖ ^ 2))⁻¹ • y

theorem contDiff_radial : ContDiff ℝ ∞ (radial (K := K) (n := n)) := by
  have h1 : ContDiff ℝ ∞ fun y : V K n => 1 + ‖y‖ ^ 2 :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have h2 : ∀ y : V K n, (0 : ℝ) < 1 + ‖y‖ ^ 2 := fun y => by positivity
  exact ((h1.sqrt fun y => (h2 y).ne').inv fun y => (Real.sqrt_pos.2 (h2 y)).ne').smul contDiff_id

theorem hasFDerivAt_radial (y : V K n) :
    HasFDerivAt (radial (K := K) (n := n))
      ((√(1 + ‖y‖ ^ 2))⁻¹ • ContinuousLinearMap.id ℝ (V K n) -
        ((√(1 + ‖y‖ ^ 2))⁻¹ ^ 3) • rankOne y) y :=
  hasFDerivAt_val_chart y rfl

theorem fderiv_radial_apply (y v : V K n) :
    fderiv ℝ radial y v = (√(1 + ‖y‖ ^ 2))⁻¹ • v -
      ((√(1 + ‖y‖ ^ 2))⁻¹ ^ 3) • (⟪y, v⟫ • y) := by
  rw [(hasFDerivAt_radial y).fderiv]
  simp [rankOne_apply]

theorem injective_radial : Function.Injective (radial (K := K) (n := n)) := by
  intro y z h
  exact chart.injective (Hyp.ext (by rw [val_chart, val_chart]; exact h))

theorem image_radial : radial '' Set.univ = Metric.ball (0 : V K n) 1 := by
  refine Set.Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨y, -, rfl⟩
    exact ((Homeomorph.unitBall : V K n ≃ₜ Metric.ball (0 : V K n) 1) y).2
  · refine ⟨(Homeomorph.unitBall : V K n ≃ₜ Metric.ball (0 : V K n) 1).symm ⟨z, hz⟩,
      Set.mem_univ _, ?_⟩
    exact congrArg Subtype.val
      ((Homeomorph.unitBall : V K n ≃ₜ Metric.ball (0 : V K n) 1).apply_symm_apply ⟨z, hz⟩)

/-- The determinant of a perturbation of the identity of rank one. -/
theorem det_id_add_rankOne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (c : ℝ) (y : E) :
    LinearMap.det (LinearMap.id + (c • (innerSL ℝ y : E →ₗ[ℝ] ℝ)).smulRight y) =
      1 + c * ‖y‖ ^ 2 := by
  set b := Module.finBasis ℝ E
  set f : E →ₗ[ℝ] ℝ := c • (innerSL ℝ y : E →ₗ[ℝ] ℝ) with hf
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id]
  have h1 : LinearMap.toMatrix b b (f.smulRight y) =
      Matrix.replicateCol Unit (fun i => b.repr y i) * Matrix.replicateRow Unit fun j => f (b j) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.mul_apply, mul_comm]
  rw [h1, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  have h2 : (fun j => f (b j)) ⬝ᵥ (fun i => b.repr y i) = f y := by
    conv_rhs => rw [← b.sum_repr y]
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [h2]
  simp only [hf, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, smul_eq_mul]

theorem det_fderiv_radial (y : V K n) :
    (fderiv ℝ radial y).det =
      (√(1 + ‖y‖ ^ 2))⁻¹ ^ (Module.finrank ℝ (V K n) + 2) := by
  set s := √(1 + ‖y‖ ^ 2) with hs
  have h0 : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 h0
  have hs2 : s ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt h0.le
  have h1 : (fderiv ℝ radial y : V K n →ₗ[ℝ] V K n) =
      s⁻¹ • (LinearMap.id + ((-(s⁻¹ ^ 2)) • (innerSL ℝ y : V K n →ₗ[ℝ] ℝ)).smulRight y) := by
    refine LinearMap.ext fun v => ?_
    change fderiv ℝ radial y v = s⁻¹ • (v + ((-(s⁻¹ ^ 2)) * ⟪y, v⟫) • y)
    rw [fderiv_radial_apply, ← hs]
    module
  change LinearMap.det (fderiv ℝ radial y : V K n →ₗ[ℝ] V K n) = _
  rw [h1, LinearMap.det_smul, det_id_add_rankOne, pow_add]
  congr 1
  have h2 : ‖y‖ ^ 2 = s ^ 2 - 1 := by rw [hs2]; ring
  rw [h2]
  field_simp
  ring

/-- `dφ`, read in the orthonormal frame at the source. -/
noncomputable def radialM (y : V K n) : V K n →L[ℝ] V K n :=
  (√(1 + ‖y‖ ^ 2))⁻¹ • ContinuousLinearMap.id ℝ (V K n) -
    ((√(1 + ‖y‖ ^ 2))⁻¹ ^ 2 * (1 + √(1 + ‖y‖ ^ 2))⁻¹) • lineProj y

theorem radialM_apply (y v : V K n) :
    radialM y v = (√(1 + ‖y‖ ^ 2))⁻¹ • v -
      ((√(1 + ‖y‖ ^ 2))⁻¹ ^ 2 * (1 + √(1 + ‖y‖ ^ 2))⁻¹) • rmul y (hdot y v) := by
  simp [radialM, lineProj_apply]

theorem radialM_frame (y v : V K n) : radialM y (frame y v) = fderiv ℝ radial y v := by
  set s := √(1 + ‖y‖ ^ 2) with hs
  have h0 : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 h0
  have hs2 : s ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt h0.le
  have hn : ‖y‖ ^ 2 = s ^ 2 - 1 := by rw [hs2]; ring
  set P : V K n := lineProj y v with hP
  have hPP : lineProj y P = (s ^ 2 - 1) • P := by
    have h1 : hdot y P = (‖y‖ ^ 2) • hdot y v := by
      rw [hP, lineProj_apply, hdot_rmul_right, hdot_self, smul_mul_assoc, one_mul]
    rw [← hn, lineProj_apply y P, h1, hP, lineProj_apply]
    ext i
    simp only [rmul_apply, PiLp.smul_apply, mul_smul_comm]
  have hPy : lineProj y y = (s ^ 2 - 1) • y := by rw [lineProj_self, hn]
  have hf : frame y v = v + (1 + s)⁻¹ • P - (s⁻¹ * ⟪y, v⟫) • y := by
    rw [frame_apply, ← hs, hP, lineProj_apply]
  have hM : ∀ w, radialM y w = s⁻¹ • w - (s⁻¹ ^ 2 * (1 + s)⁻¹) • lineProj y w := by
    intro w
    rw [radialM_apply, ← hs, lineProj_apply]
  rw [hM, hf, map_sub, map_add, map_smul, map_smul, ← hP, hPP, hPy, fderiv_radial_apply, ← hs]
  have h1 : (1 : ℝ) + s ≠ 0 := by positivity
  match_scalars <;> field_simp <;> ring

theorem normz_pull_radial {𝓗 : Space (V K n) (Bdry K n)} (h𝓗 : IsHypSpace 𝓗) {k : ℕ}
    (A : Form (V K n) k) (y : V K n) :
    normz 𝓗 (pull radial fun _ => A) y = A.compContinuousLinearMap (radialM y) := by
  have h1 : ∀ v, fderiv ℝ radial y ((𝓗.L y).symm v) = radialM y v := by
    intro v
    rw [← radialM_frame]
    congr 1
    have h2 : ∀ w, 𝓗.L y w = frame y w := fun w =>
      DFunLike.congr_fun (h𝓗.frame_eq y) w
    rw [← h2, ContinuousLinearEquiv.apply_symm_apply]
  ext v
  change A (fun i => fderiv ℝ radial y ((𝓗.L y).symm (v i))) = A fun i => radialM y (v i)
  simp only [h1]

/-- The form `radial^* A` is smooth and closed. -/
theorem pull_radial_smooth {k : ℕ} (A : Form (V K n) k) :
    ContDiff ℝ ∞ (pull radial fun _ => A) ∧ ∀ y, extDeriv (pull radial fun _ => A) y = 0 := by
  refine ⟨?_, fun y => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun y : V K n => fderiv ℝ radial y :=
      contDiff_radial.fderiv_right (coe_le_infty (⊤ + 1))
    exact contDiff_compForm.comp (contDiff_const.prodMk h1)
  · have h1 := extDeriv_pullback (𝕜 := ℝ) (r := ∞) («ω» := fun _ : V K n => A)
      (f := radial (K := K) (n := n)) (x := y) (differentiableAt_const _)
      contDiff_radial.contDiffAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact coe_le_infty 2)
    refine h1.trans ?_
    have h2 : extDeriv (fun _ : V K n => A) (radial y) = 0 := by
      unfold extDeriv
      rw [fderiv_fun_const]
      exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (V K n) ℂ)
    rw [h2]
    ext v
    rfl

/-- The integral of the pairing of the pullbacks of two constant forms. -/
theorem integral_pair_pull_radial {m : ℕ}
    (e : Module.Basis (Fin ((m + 1) + (m + 1))) ℝ (V K n)) (A C : Form (V K n) (m + 1))
    (h : pair e A C ≠ 0) :
    ∫ y, pair e (pull radial (fun _ => A) y) (pull radial (fun _ => C) y) ≠ 0 := by
  have hdet : ∀ y : V K n, 0 ≤ (fderiv ℝ radial y).det := by
    intro y
    rw [det_fderiv_radial]
    positivity
  have h1 : ∫ y : V K n, (fderiv ℝ radial y).det = (volume (Metric.ball (0 : V K n) 1)).toReal := by
    have h2 := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (V K n))
      MeasurableSet.univ (fun y _ => (hasFDerivAt_radial y).hasFDerivWithinAt)
      (injective_radial (K := K) (n := n)).injOn (fun _ => (1 : ℝ))
    rw [image_radial, Measure.restrict_univ, setIntegral_const, smul_eq_mul, mul_one] at h2
    refine Eq.trans ?_ h2.symm
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h3 := hdet y
    dsimp only
    rw [(hasFDerivAt_radial y).fderiv] at h3 ⊢
    rw [abs_of_nonneg h3, smul_eq_mul, mul_one]
  have h2 : ∀ y : V K n, pair e (pull radial (fun _ => A) y) (pull radial (fun _ => C) y) =
      (((fderiv ℝ radial y).det : ℝ) : ℂ) * pair e A C := fun y => pair_comp e A C _
  simp only [h2]
  rw [integral_mul_const, integral_complex_ofReal, h1]
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) h
  exact (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne).ne'

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- Square integrability from a bound in the frames. -/
theorem memLp_of_bound (𝓗 : Space (V K n) (Bdry K n))
    {k : ℕ} {a : V K n → Form (V K n) k} (ha : Continuous a) (C : ℝ)
    (h : ∀ y, ‖normz 𝓗 a y‖ ^ 2 * (𝓗.L y : V K n →L[ℝ] V K n).det ≤
      C * (1 + ‖y‖ ^ 2) ^ (-((Module.finrank ℝ (V K n) : ℝ) + 1) / 2)) :
    MemLp (normz 𝓗 a) 2 𝓗.vol := by
  have hc := continuous_normz 𝓗 ha
  have hm : AEStronglyMeasurable (normz 𝓗 a) 𝓗.vol := hc.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have hdc : Continuous fun y => (𝓗.L y : V K n →L[ℝ] V K n).det :=
    ContinuousLinearMap.continuous_det.comp 𝓗.L_cont
  unfold Space.vol
  rw [integrable_withDensity_iff hdc.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h1 := (integrable_rpow_neg_one_add_norm_sq (E := V K n) (μ := volume)
    (r := (Module.finrank ℝ (V K n) : ℝ) + 1) (by linarith)).const_mul C
  refine h1.mono' (((hc.norm.pow 2).mul hdc).aestronglyMeasurable.congr
    (ae_of_all _ fun y => ?_)) (ae_of_all _ fun y => ?_)
  · simp only [Pi.mul_apply, Pi.pow_apply, ENNReal.toReal_ofReal (𝓗.L_det y).le]
  · rw [ENNReal.toReal_ofReal (𝓗.L_det y).le, Real.norm_of_nonneg
      (mul_nonneg (by positivity) (𝓗.L_det y).le)]
    exact h y

theorem rpow_eq_inv_sqrt_pow (y : V K n) (N : ℕ) :
    (1 + ‖y‖ ^ 2) ^ (-(N : ℝ) / 2) = (√(1 + ‖y‖ ^ 2))⁻¹ ^ N := by
  have h0 : (0 : ℝ) ≤ 1 + ‖y‖ ^ 2 := by positivity
  rw [Real.sqrt_eq_rpow]
  set x := 1 + ‖y‖ ^ 2 with hx
  clear_value x
  rw [← Real.rpow_neg h0, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  congr 1
  ring

/-- A function whose product with the density is below an integrable power is integrable. -/
theorem integrable_vol_of_bound (𝓗 : Space (V K n) (Bdry K n)) {f : V K n → ℝ}
    (hf : Continuous f) (h0 : ∀ y, 0 ≤ f y)
    (h : ∀ y, f y * (𝓗.L y : V K n →L[ℝ] V K n).det ≤
      (√(1 + ‖y‖ ^ 2))⁻¹ ^ (Module.finrank ℝ (V K n) + 1)) :
    Integrable f 𝓗.vol := by
  have hdc : Continuous fun y => (𝓗.L y : V K n →L[ℝ] V K n).det :=
    ContinuousLinearMap.continuous_det.comp 𝓗.L_cont
  unfold Space.vol
  rw [integrable_withDensity_iff hdc.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h1 := integrable_rpow_neg_one_add_norm_sq (E := V K n) (μ := volume)
    (r := (Module.finrank ℝ (V K n) : ℝ) + 1) (by linarith)
  refine h1.mono' ((hf.mul hdc).aestronglyMeasurable.congr
    (ae_of_all _ fun y => ?_)) (ae_of_all _ fun y => ?_)
  · simp only [Pi.mul_apply, ENNReal.toReal_ofReal (𝓗.L_det y).le]
  · rw [ENNReal.toReal_ofReal (𝓗.L_det y).le, Real.norm_of_nonneg
      (mul_nonneg (h0 y) (𝓗.L_det y).le)]
    refine (h y).trans_eq ?_
    rw [show -((Module.finrank ℝ (V K n) : ℝ) + 1) =
      -(((Module.finrank ℝ (V K n) + 1 : ℕ) : ℝ)) by push_cast; ring, rpow_eq_inv_sqrt_pow]

theorem continuous_inv_sqrt_pow (q : ℕ) :
    Continuous fun y : V K n => ((√(1 + ‖y‖ ^ 2))⁻¹ ^ q) ^ 2 := by
  refine ((Continuous.inv₀ (by fun_prop) fun y => ?_).pow q).pow 2
  exact Real.sqrt_ne_zero'.2 (by positivity)

end Radial

/-! ### Real hyperbolic space -/

section Real

variable {n m : ℕ}

set_option maxHeartbeats 2000000 in
theorem hasTestPair_real {𝓗 : Space (V ℝ n) (Bdry ℝ n)} (h𝓗 : IsHypSpace 𝓗)
    (e : Module.Basis (Fin ((m + 1) + (m + 1))) ℝ (V ℝ n)) : HasTestPair 𝓗 e := by
  have hN : Module.finrank ℝ (V ℝ n) = (m + 1) + (m + 1) := by
    rw [Module.finrank_eq_card_basis e, Fintype.card_fin]
  set h : Fin ((m + 1) + (m + 1)) → V ℝ n →L[ℝ] ℂ := fun a =>
    Complex.ofRealCLM.comp (LinearMap.toContinuousLinearMap (e.coord a)) with hh
  set A : Form (V ℝ n) (m + 1) := detForm fun i => h (Fin.castAdd _ i) with hA
  set C : Form (V ℝ n) (m + 1) := detForm fun i => h (Fin.natAdd _ i) with hC
  have hne : pair e A C ≠ 0 := by
    rw [hA, hC, pair_detForm, Fin.append_castAdd_natAdd]
    have h1 : (Matrix.of fun a c => h a (e c)) = (1 : Matrix _ _ ℂ) := by
      ext a c
      change ((e.coord a (e c) : ℝ) : ℂ) = _
      simp only [Module.Basis.coord_apply, e.repr_self, Matrix.one_apply, Finsupp.single_apply]
      split_ifs <;> simp_all [eq_comm]
    rw [h1, Matrix.det_one, mul_one]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  have decay : ∀ A : Form (V ℝ n) (m + 1), Decaying 𝓗 (pull radial fun _ => A) := by
    intro A
    have key : ∀ y : V ℝ n, ‖normz 𝓗 (pull radial fun _ => A) y‖ ≤
        ‖A‖ * (√(1 + ‖y‖ ^ 2))⁻¹ ^ (m + 1) ∧
        (𝓗.L y : V ℝ n →L[ℝ] V ℝ n).det = (√(1 + ‖y‖ ^ 2))⁻¹ := by
      intro y
      set s := √(1 + ‖y‖ ^ 2) with hs
      have h0 : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
      have hs0 : 0 < s := Real.sqrt_pos.2 h0
      have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by nlinarith [norm_nonneg y])
      have hs2 : s ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt h0.le
      have hP : ∀ v : V ℝ n, rmul y (hdot y v) = ⟪y, v⟫ • y := by
        intro v
        have h1 : hdot y v = ⟪y, v⟫ := by
          rw [← inner_one_hdot y v]
          simp
        ext i
        simp [h1, mul_comm]
      have hM : ‖radialM y‖ ≤ s⁻¹ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hs0.le) fun v => ?_
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
        rw [radialM_apply, hP, ← hs, smul_smul, norm_sub_sq_real, norm_smul, norm_smul,
          real_inner_smul_left, real_inner_smul_right, real_inner_comm y v, mul_pow, mul_pow,
          mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        set t := ⟪y, v⟫ with ht
        set c := s⁻¹ ^ 2 * (1 + s)⁻¹ with hc
        have hn : ‖y‖ ^ 2 = s ^ 2 - 1 := by rw [hs2]; ring
        have hc0 : 0 ≤ c := by rw [hc]; positivity
        have h1 : c * (s ^ 2 - 1) ≤ 2 * s⁻¹ := by
          have h2 : c * (s ^ 2 - 1) = s⁻¹ * ((s - 1) * s⁻¹) := by
            rw [hc]
            field_simp
            ring
          have h3 : (s - 1) * s⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one hs0]
            linarith
          rw [h2]
          have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hs0.le)
          have h5 := inv_nonneg.2 hs0.le
          exact h4.trans (by rw [mul_one]; linarith)
        have h6 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc0 (sq_nonneg t))
        rw [hn]
        nlinarith [h6]
      have hdet : (𝓗.L y : V ℝ n →L[ℝ] V ℝ n).det = s⁻¹ := by
        rw [h𝓗.frame_eq]
        have h1 : (frame y : V ℝ n →ₗ[ℝ] V ℝ n) = LinearMap.id +
            (((1 + s)⁻¹ - s⁻¹) • (innerSL ℝ y : V ℝ n →ₗ[ℝ] ℝ)).smulRight y := by
          refine LinearMap.ext fun v => ?_
          change frame y v = v + (((1 + s)⁻¹ - s⁻¹) * ⟪y, v⟫) • y
          rw [frame_apply, hP, ← hs]
          module
        change LinearMap.det (frame y : V ℝ n →ₗ[ℝ] V ℝ n) = _
        rw [h1, det_id_add_rankOne]
        have hn : ‖y‖ ^ 2 = s ^ 2 - 1 := by rw [hs2]; ring
        have h2 : (1 : ℝ) + s ≠ 0 := by positivity
        rw [hn]
        field_simp
        ring
      have h1 : ‖normz 𝓗 (pull radial fun _ => A) y‖ ≤ ‖A‖ * s⁻¹ ^ (m + 1) := by
        rw [normz_pull_radial h𝓗]
        refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
        rw [Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM _) (norm_nonneg _)
      exact ⟨h1, hdet⟩
    refine ⟨m + 1, ‖A‖, norm_nonneg _, fun y => (key y).1,
      integrable_vol_of_bound 𝓗 (continuous_inv_sqrt_pow _) (fun y => sq_nonneg _) fun y => ?_⟩
    rw [(key y).2, ← pow_mul, ← pow_succ, hN]
    exact le_of_eq (by ring)
  have bound : ∀ A : Form (V ℝ n) (m + 1), MemLp (normz 𝓗 (pull radial fun _ => A)) 2 𝓗.vol := by
    intro A
    refine memLp_of_bound 𝓗 (pull_radial_smooth A).1.continuous (‖A‖ ^ 2) fun y => ?_
    set s := √(1 + ‖y‖ ^ 2) with hs
    have h0 : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
    have hs0 : 0 < s := Real.sqrt_pos.2 h0
    have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by nlinarith [norm_nonneg y])
    have hs2 : s ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt h0.le
    have hP : ∀ v : V ℝ n, rmul y (hdot y v) = ⟪y, v⟫ • y := by
      intro v
      have h1 : hdot y v = ⟪y, v⟫ := by
        rw [← inner_one_hdot y v]
        simp
      ext i
      simp [h1, mul_comm]
    have hM : ‖radialM y‖ ≤ s⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hs0.le) fun v => ?_
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [radialM_apply, hP, ← hs, smul_smul, norm_sub_sq_real, norm_smul, norm_smul,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm y v, mul_pow, mul_pow,
        mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      set t := ⟪y, v⟫ with ht
      set c := s⁻¹ ^ 2 * (1 + s)⁻¹ with hc
      have hn : ‖y‖ ^ 2 = s ^ 2 - 1 := by rw [hs2]; ring
      have hc0 : 0 ≤ c := by rw [hc]; positivity
      have h1 : c * (s ^ 2 - 1) ≤ 2 * s⁻¹ := by
        have h2 : c * (s ^ 2 - 1) = s⁻¹ * ((s - 1) * s⁻¹) := by
          rw [hc]
          field_simp
          ring
        have h3 : (s - 1) * s⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hs0]
          linarith
        rw [h2]
        have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hs0.le)
        have h5 := inv_nonneg.2 hs0.le
        exact h4.trans (by rw [mul_one]; linarith)
      have h6 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc0 (sq_nonneg t))
      rw [hn]
      nlinarith [h6]
    have hdet : (𝓗.L y : V ℝ n →L[ℝ] V ℝ n).det = s⁻¹ := by
      rw [h𝓗.frame_eq]
      have h1 : (frame y : V ℝ n →ₗ[ℝ] V ℝ n) = LinearMap.id +
          (((1 + s)⁻¹ - s⁻¹) • (innerSL ℝ y : V ℝ n →ₗ[ℝ] ℝ)).smulRight y := by
        refine LinearMap.ext fun v => ?_
        change frame y v = v + (((1 + s)⁻¹ - s⁻¹) * ⟪y, v⟫) • y
        rw [frame_apply, hP, ← hs]
        module
      change LinearMap.det (frame y : V ℝ n →ₗ[ℝ] V ℝ n) = _
      rw [h1, det_id_add_rankOne]
      have hn : ‖y‖ ^ 2 = s ^ 2 - 1 := by rw [hs2]; ring
      have h2 : (1 : ℝ) + s ≠ 0 := by positivity
      rw [hn]
      field_simp
      ring
    have h1 : ‖normz 𝓗 (pull radial fun _ => A) y‖ ≤ ‖A‖ * s⁻¹ ^ (m + 1) := by
      rw [normz_pull_radial h𝓗]
      refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM _) (norm_nonneg _)
    rw [hdet, show -((Module.finrank ℝ (V ℝ n) : ℝ) + 1) =
      -(((Module.finrank ℝ (V ℝ n) + 1 : ℕ) : ℝ)) by push_cast; ring, rpow_eq_inv_sqrt_pow, ← hs,
      hN]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (inv_nonneg.2 hs0.le)).trans_eq ?_
    ring
  exact ⟨_, _, (pull_radial_smooth A).1, (pull_radial_smooth C).1, (pull_radial_smooth A).2,
    (pull_radial_smooth C).2, bound A, bound C, decay A, decay C,
    integral_pair_pull_radial e A C hne⟩

end Real

/-! ### Complex hyperbolic space -/

section Complex

variable {n m : ℕ}

/-- The coordinates and their conjugates. -/
noncomputable def coordZ (i : Fin n) : V ℂ n →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => v i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

noncomputable def coordZbar (i : Fin n) : V ℂ n →L[ℝ] ℂ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (coordZ i)

theorem coordZ_apply (i : Fin n) (v : V ℂ n) : coordZ i v = v i := rfl

theorem coordZbar_apply (i : Fin n) (v : V ℂ n) : coordZbar i v = conj (v i) := rfl

/-- `dφ` in the frame, as a complex linear map. -/
noncomputable def radialMC (y : V ℂ n) : V ℂ n →ₗ[ℂ] V ℂ n where
  toFun v := radialM y v
  map_add' v w := map_add (radialM y) v w
  map_smul' c v := by
    have h1 : hdot y (c • v) = c * hdot y v := by
      simp only [hdot, PiLp.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    change radialM y (c • v) = c • radialM y v
    rw [radialM_apply, radialM_apply, h1]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, rmul_apply, Complex.real_smul, smul_eq_mul]
    ring

theorem det_radialMC (y : V ℂ n) :
    LinearMap.det (radialMC y) = (((√(1 + ‖y‖ ^ 2))⁻¹ ^ (n + 1) : ℝ) : ℂ) := by
  set s := √(1 + ‖y‖ ^ 2) with hs
  have h0 : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 h0
  have hs2 : s ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt h0.le
  set b := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis with hb
  set c : ℝ := -(s⁻¹ * (1 + s)⁻¹) with hc
  have h1 : LinearMap.toMatrix b b (radialMC y) = (s⁻¹ : ℂ) •
      (1 + Matrix.replicateCol Unit (fun i => (c : ℂ) * y i) *
        Matrix.replicateRow Unit fun j => conj (y j)) := by
    ext i j
    have h2 : hdot y (b j) = conj (y j) := by
      simp [hdot, hb, Pi.single_apply, apply_ite]
    have h3 : LinearMap.toMatrix b b (radialMC y) i j = radialM y (b j) i := by
      rw [LinearMap.toMatrix_apply]
      simp [hb, radialMC]
    rw [h3, radialM_apply, h2, ← hs]
    have h4 : (b j) i = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
      simp [hb, Matrix.one_apply, Pi.single_apply]
    simp only [PiLp.sub_apply, PiLp.smul_apply, rmul_apply, Complex.real_smul, h4,
      Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, sum_const, card_univ, Fintype.card_unit, one_smul,
      smul_eq_mul, hc]
    push_cast
    ring
  have h2 : (fun j => conj (y j)) ⬝ᵥ (fun i => (c : ℂ) * y i) = (c : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    have h3 : hdot y y = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
      rw [hdot_self, Complex.real_smul, mul_one]
    rw [← h3, hdot, mul_sum]
    exact sum_congr rfl fun i _ => by
      change conj (y i) * ((c : ℂ) * y i) = (c : ℂ) * (conj (y i) * y i)
      ring
  rw [← LinearMap.det_toMatrix b, h1, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow,
    h2, Fintype.card_fin]
  have h3 : (1 : ℝ) + c * ‖y‖ ^ 2 = s⁻¹ := by
    have hn : ‖y‖ ^ 2 = s ^ 2 - 1 := by rw [hs2]; ring
    have h4 : (1 : ℝ) + s ≠ 0 := by positivity
    rw [hn, hc]
    field_simp
    ring
  rw [pow_succ]
  push_cast
  congr 1
  exact_mod_cast h3

theorem detForm_comp_radialM (y : V ℂ n) (f : Fin n → V ℂ n →L[ℝ] ℂ) (hf : f = coordZ) :
    (detForm f).compContinuousLinearMap (radialM y) =
      LinearMap.det (radialMC y) • detForm f := by
  ext v
  set b := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis with hb
  change Matrix.det (Matrix.of fun j i => f i (radialM y (v j))) =
    LinearMap.det (radialMC y) * Matrix.det (Matrix.of fun j i => f i (v j))
  have h1 : (Matrix.of fun j i => f i (radialM y (v j))) =
      (Matrix.of fun j i => f i (v j)) * (LinearMap.toMatrix b b (radialMC y)).transpose := by
    ext j i
    have h2 : radialM y (v j) = ∑ k, (v j k) • radialMC y (b k) := by
      conv_lhs => rw [← b.sum_repr (v j)]
      change radialMC y (∑ k, b.repr (v j) k • b k) = _
      rw [map_sum]
      exact sum_congr rfl fun k _ => by rw [map_smul]; simp [hb]
    simp only [hf, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, coordZ_apply, h2,
      WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [LinearMap.toMatrix_apply]
    simp [hb]
  rw [h1, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix, mul_comm]

set_option maxHeartbeats 2000000 in
theorem hasTestPair_complex {𝓗 : Space (V ℂ n) (Bdry ℂ n)} (h𝓗 : IsHypSpace 𝓗)
    (e : Module.Basis (Fin ((m + 1) + (m + 1))) ℝ (V ℂ n)) : HasTestPair 𝓗 e := by
  have hN : Module.finrank ℝ (V ℂ n) = (m + 1) + (m + 1) := by
    rw [Module.finrank_eq_card_basis e, Fintype.card_fin]
  have hmn : m + 1 = n := by
    have h1 : Module.finrank ℝ (V ℂ n) = 2 * n := by
      rw [← Module.finrank_mul_finrank ℝ ℂ (V ℂ n), Complex.finrank_real_complex,
        finrank_euclideanSpace_fin]
    omega
  subst hmn
  set A : Form (V ℂ (m + 1)) (m + 1) := detForm coordZ with hA
  set C : Form (V ℂ (m + 1)) (m + 1) := detForm coordZbar with hC
  have hne : pair e A C ≠ 0 := by
    rw [hA, hC, pair_detForm]
    refine mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))) fun hdet => ?_
    obtain ⟨μ, hμ, h⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    refine hμ ?_
    set h' : Fin ((m + 1) + (m + 1)) → V ℂ (m + 1) →L[ℝ] ℂ := Fin.append coordZ coordZbar with hh
    set L : V ℂ (m + 1) →ₗ[ℝ] ℂ := ∑ a, μ a • (h' a : V ℂ (m + 1) →ₗ[ℝ] ℂ) with hL
    have h0 : L = 0 := by
      refine e.ext fun c => ?_
      have h1 := congrFun h c
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
      simpa only [hL, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe, smul_eq_mul, LinearMap.zero_apply] using h1
    have hev : ∀ (i : Fin (m + 1)) (z : ℂ),
        μ (Fin.castAdd (m + 1) i) * z + μ (Fin.natAdd (m + 1) i) * conj z = 0 := by
      intro i z
      have h1 := DFunLike.congr_fun h0 (EuclideanSpace.single i z)
      simp only [hL, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe, smul_eq_mul, LinearMap.zero_apply] at h1
      rw [Fin.sum_univ_add] at h1
      simp only [hh, Fin.append_left, Fin.append_right] at h1
      simpa [hh, Fin.append_left, Fin.append_right, coordZ_apply, coordZbar_apply,
        Pi.single_apply, apply_ite, mul_ite] using h1
    have hz : ∀ i : Fin (m + 1),
        μ (Fin.castAdd (m + 1) i) = 0 ∧ μ (Fin.natAdd (m + 1) i) = 0 := by
      intro i
      have h1 := hev i 1
      have h2 := hev i Complex.I
      rw [map_one, mul_one, mul_one] at h1
      rw [Complex.conj_I] at h2
      have h3 : (μ (Fin.castAdd (m + 1) i) - μ (Fin.natAdd (m + 1) i)) * Complex.I = 0 := by
        linear_combination h2
      have h4 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right Complex.I_ne_zero)
      rw [← h4] at h1
      have h5 : μ (Fin.castAdd (m + 1) i) = 0 := by linear_combination h1 / 2
      exact ⟨h5, h4 ▸ h5⟩
    funext a
    induction a using Fin.addCases with
    | left i => exact (hz i).1
    | right i => exact (hz i).2
  -- the frame determinant is `1`
  have hdetC : ∀ y : V ℂ (m + 1), (radialM y).det =
      (√(1 + ‖y‖ ^ 2))⁻¹ ^ (Module.finrank ℝ (V ℂ (m + 1)) + 2) := by
    intro y
    have h1 : (radialM y : V ℂ (m + 1) →ₗ[ℝ] V ℂ (m + 1)) = (radialMC y).restrictScalars ℝ :=
      LinearMap.ext fun _ => rfl
    change LinearMap.det (radialM y : V ℂ (m + 1) →ₗ[ℝ] V ℂ (m + 1)) = _
    rw [h1, LinearMap.det_restrictScalars, det_radialMC, Algebra.norm_complex_apply,
      Complex.normSq_ofReal, ← pow_add, hN]
    congr 1
    omega
  have hdet : ∀ y : V ℂ (m + 1), (𝓗.L y : V ℂ (m + 1) →L[ℝ] V ℂ (m + 1)).det = 1 := by
    intro y
    rw [h𝓗.frame_eq]
    have h1 : (fderiv ℝ radial y : V ℂ (m + 1) →ₗ[ℝ] V ℂ (m + 1)) =
        (radialM y : V ℂ (m + 1) →ₗ[ℝ] V ℂ (m + 1)) ∘ₗ (frame y : V ℂ (m + 1) →ₗ[ℝ] _) :=
      LinearMap.ext fun v => (radialM_frame y v).symm
    have h2 := congrArg LinearMap.det h1
    rw [LinearMap.det_comp] at h2
    have h3 : LinearMap.det (fderiv ℝ radial y : V ℂ (m + 1) →ₗ[ℝ] V ℂ (m + 1)) =
        LinearMap.det (radialM y : V ℂ (m + 1) →ₗ[ℝ] V ℂ (m + 1)) :=
      (det_fderiv_radial y).trans (hdetC y).symm
    rw [h3] at h2
    have h4 : LinearMap.det (radialM y : V ℂ (m + 1) →ₗ[ℝ] V ℂ (m + 1)) ≠ 0 := by
      have h5 := hdetC y
      change LinearMap.det (radialM y : V ℂ (m + 1) →ₗ[ℝ] V ℂ (m + 1)) = _ at h5
      rw [h5]
      exact pow_ne_zero _ (inv_ne_zero (Real.sqrt_ne_zero'.2 (by positivity)))
    exact mul_left_cancel₀ h4 (h2.symm.trans (mul_one _).symm)
  -- the norms in the frames
  have bound : ∀ (A : Form (V ℂ (m + 1)) (m + 1)),
      (∀ y : V ℂ (m + 1), ‖A.compContinuousLinearMap (radialM y)‖ =
        (√(1 + ‖y‖ ^ 2))⁻¹ ^ (m + 2) * ‖A‖) →
      MemLp (normz 𝓗 (pull radial fun _ => A)) 2 𝓗.vol := by
    intro A hAn
    refine memLp_of_bound 𝓗 (pull_radial_smooth A).1.continuous (‖A‖ ^ 2) fun y => ?_
    set s := √(1 + ‖y‖ ^ 2) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by nlinarith [norm_nonneg y])
    rw [hdet, mul_one, normz_pull_radial h𝓗, hAn, ← hs,
      show -((Module.finrank ℝ (V ℂ (m + 1)) : ℝ) + 1) =
        -(((Module.finrank ℝ (V ℂ (m + 1)) + 1 : ℕ) : ℝ)) by push_cast; ring,
      rpow_eq_inv_sqrt_pow, ← hs, hN, mul_pow, ← pow_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_of_le_one (inv_nonneg.2 hs0.le) (inv_le_one_of_one_le₀ hs1) (by omega)
  have decay : ∀ (A : Form (V ℂ (m + 1)) (m + 1)),
      (∀ y : V ℂ (m + 1), ‖A.compContinuousLinearMap (radialM y)‖ =
        (√(1 + ‖y‖ ^ 2))⁻¹ ^ (m + 2) * ‖A‖) → Decaying 𝓗 (pull radial fun _ => A) := by
    intro A hAn
    refine ⟨m + 2, ‖A‖, norm_nonneg _, fun y => ?_,
      integrable_vol_of_bound 𝓗 (continuous_inv_sqrt_pow _) (fun y => sq_nonneg _) fun y => ?_⟩
    · rw [normz_pull_radial h𝓗, hAn, mul_comm]
    · have hs1 : (1 : ℝ) ≤ √(1 + ‖y‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [norm_nonneg y])
      rw [hdet, mul_one, ← pow_mul, hN]
      exact pow_le_pow_of_le_one (inv_nonneg.2 (zero_le_one.trans hs1))
        (inv_le_one_of_one_le₀ hs1) (by omega)
  have hcompA : ∀ y : V ℂ (m + 1), A.compContinuousLinearMap (radialM y) =
      (((√(1 + ‖y‖ ^ 2))⁻¹ ^ (m + 2) : ℝ)) • A := by
    intro y
    rw [hA, detForm_comp_radialM y coordZ rfl, det_radialMC]
    ext v
    simp [Complex.real_smul]
  have hcompC : ∀ y : V ℂ (m + 1), C.compContinuousLinearMap (radialM y) =
      (((√(1 + ‖y‖ ^ 2))⁻¹ ^ (m + 2) : ℝ)) • C := by
    intro y
    have hconj : ∀ w : Fin (m + 1) → V ℂ (m + 1), C w = conj (A w) := by
      intro w
      rw [hA, hC, detForm_apply, detForm_apply, RingHom.map_det]
      rfl
    ext v
    change C (fun i => radialM y (v i)) = _
    have h1 := congrArg (fun F : Form (V ℂ (m + 1)) (m + 1) => F v) (hcompA y)
    change A (fun i => radialM y (v i)) = _ at h1
    rw [hconj, h1, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      hconj, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
  have hnorm : ∀ (A : Form (V ℂ (m + 1)) (m + 1)) (y : V ℂ (m + 1)),
      A.compContinuousLinearMap (radialM y) = (((√(1 + ‖y‖ ^ 2))⁻¹ ^ (m + 2) : ℝ)) • A →
      ‖A.compContinuousLinearMap (radialM y)‖ = (√(1 + ‖y‖ ^ 2))⁻¹ ^ (m + 2) * ‖A‖ := by
    intro A y h
    rw [h, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact ⟨_, _, (pull_radial_smooth A).1, (pull_radial_smooth C).1, (pull_radial_smooth A).2,
    (pull_radial_smooth C).2, bound A fun y => hnorm A y (hcompA y),
    bound C fun y => hnorm C y (hcompC y), decay A fun y => hnorm A y (hcompA y),
    decay C fun y => hnorm C y (hcompC y), integral_pair_pull_radial e A C hne⟩

end Complex

end RankOneMERigidity.Lib.Forms
