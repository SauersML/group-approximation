/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Model.Action
public import HyperbolicLatticeCouplings.Taut.Model.Busemann
public import HyperbolicLatticeCouplings.Taut.Model.Polar
public import HyperbolicLatticeCouplings.Taut.Model.Volume
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.TietzeExtension

/-!
# The visual measures on the boundary

`visual0` is the surface measure of the unit sphere of `K ^ n`, divided by its total mass, and
`visual y` has the density `exp (-h β_ξ(y))` with respect to it, `h = N + δ - 2`. The main result is
`map_smul_visual`: an element `g` of the group carries `visual y` to `visual (g y)`.

The proof does not differentiate maps of the sphere. The invariant volume of the ball, multiplied by a
power of `1 - ‖x‖ ^ 2`, has finite mass and is changed by `g` by an explicit factor. Divided by their
masses, these measures tend to `visual0` as the mass tends to infinity (`tendsto_integral_peak`), and
the factor tends to the density. This is the construction of S. J. Patterson and D. Sullivan, for the
whole group in place of a discrete one.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-- A point of the unit sphere as a point of the boundary. -/
def Bdry.ofSphere (ξ : sphere (0 : V K n) 1) : Bdry K n := ξ

theorem Bdry.continuous_ofSphere :
    Continuous (Bdry.ofSphere : sphere (0 : V K n) 1 → Bdry K n) := continuous_id

@[simp] theorem Bdry.val_ofSphere (ξ : sphere (0 : V K n) 1) :
    ((Bdry.ofSphere ξ : Bdry K n) : V K n) = ξ := rfl

variable (K n) in
/-- The volume entropy `h = N + δ - 2`. -/
noncomputable def entropy : ℕ := n * Module.finrank ℝ K + Module.finrank ℝ K - 2

theorem entropy_eq (hN : 2 ≤ n * Module.finrank ℝ K) :
    (entropy K n : ℝ) = ((n + 1) * Module.finrank ℝ K : ℕ) - 2 := by
  have h : entropy K n + 2 = (n + 1) * Module.finrank ℝ K := by
    rw [entropy, add_mul, one_mul]
    omega
  rw [← h]
  push_cast
  ring

variable [MeasurableSpace K] [BorelSpace K]

variable (K n) in
/-- The surface measure of the unit sphere, divided by its total mass. -/
noncomputable def visual0 : Measure (Bdry K n) :=
  (sph (V K n) univ)⁻¹ • (sph (V K n)).map Bdry.ofSphere

/-- The visual measure of `y`. -/
noncomputable def visual (y : Hyp K n) : Measure (Bdry K n) :=
  (visual0 K n).withDensity fun ξ => ENNReal.ofReal (Real.exp (-(entropy K n * buse ξ y)))

/-! ## Integrals over the ball -/

theorem integral_hyp (f : V K n → ℝ) :
    ∫ y : Hyp K n, f y =
      ∫ x in ball (0 : V K n) 1, ch x ^ ((n + 1) * Module.finrank ℝ K) * f x := by
  set D := (n + 1) * Module.finrank ℝ K
  have he := Hyp.measurableEmbedding_val (K := K) (n := n)
  have h1 : (fun x : Hyp K n => ENNReal.ofReal (ch (x : V K n) ^ D)) =
      fun x : Hyp K n => ((Real.toNNReal (ch (x : V K n) ^ D) : NNReal) : ℝ≥0∞) := rfl
  have h2 := he.integral_map (μ := Measure.comap (Hyp.val : Hyp K n → V K n) volume)
    fun x => Real.toNNReal (ch x ^ D) • f x
  rw [he.map_comap, range_val] at h2
  have hm : Measurable fun x : Hyp K n => Real.toNNReal (ch (x : V K n) ^ D) :=
    (continuous_real_toNNReal.comp (continuous_ch_pow D)).measurable
  rw [Hyp.volume_def, h1, integral_withDensity_eq_integral_smul hm, ← h2]
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_pos (ch_pos (mem_ball_zero_iff.1 hx)) _).le,
    smul_eq_mul]

theorem integral_ball_frac (g : hypGroup K n) (f : V K n → ℝ) :
    ∫ x in ball (0 : V K n) 1, ch x ^ ((n + 1) * Module.finrank ℝ K) * f (frac g x) =
      ∫ x in ball (0 : V K n) 1, ch x ^ ((n + 1) * Module.finrank ℝ K) * f x := by
  rw [← integral_hyp fun x => f (frac g x), ← integral_hyp f]
  exact integral_smul_eq_self (μ := (volume : Measure (Hyp K n))) (fun y : Hyp K n => f y) (g := g)

/-- How the measures with density `2 s (1 - ‖x‖ ^ 2) ^ (s - 1)` change under the group. -/
theorem integral_peak_frac (hN : 2 ≤ n * Module.finrank ℝ K) (g : hypGroup K n) (F : V K n → ℝ)
    (s : ℝ) :
    ∫ x in ball (0 : V K n) 1,
        F (frac g x) * Real.exp (-((entropy K n + 2 * s) * Real.log ‖den g x‖)) * peak s ‖x‖ =
      ∫ x in ball (0 : V K n) 1, F x * peak s ‖x‖ := by
  set D := (n + 1) * Module.finrank ℝ K with hD
  have hent : (entropy K n : ℝ) = (D : ℝ) - 2 := entropy_eq hN
  have hch : ∀ x : V K n, ‖x‖ < 1 → ch x ^ D = Real.exp (-(D / 2 * Real.log (1 - ‖x‖ ^ 2))) := by
    intro x hx
    have h1 : ch x = Real.exp (-(Real.log (1 - ‖x‖ ^ 2) / 2)) := by
      rw [Real.exp_neg, ← Real.log_sqrt (one_sub_norm_sq_pos hx).le,
        Real.exp_log (Real.sqrt_pos.2 (one_sub_norm_sq_pos hx)), ch]
    rw [h1, ← Real.exp_nat_mul]
    congr 1
    ring
  have h := integral_ball_frac g fun x => F x * (2 * s * (1 - ‖x‖ ^ 2) ^ ((D : ℝ) / 2 + s - 1))
  rw [← hD] at h
  have hl : ∀ x ∈ ball (0 : V K n) 1,
      F (frac g x) * Real.exp (-((entropy K n + 2 * s) * Real.log ‖den g x‖)) * peak s ‖x‖ =
      ch x ^ D * (F (frac g x) *
        (2 * s * (1 - ‖frac g x‖ ^ 2) ^ ((D : ℝ) / 2 + s - 1))) := by
    intro x hx
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    have hd : 0 < ‖den g x‖ := norm_pos_iff.2 (den_ne_zero g hx'.le)
    have ha := one_sub_norm_sq_pos hx'
    have h1 := one_sub_norm_sq_frac g hx'.le
    have h2 : 1 - ‖frac g x‖ ^ 2 = Real.exp (Real.log (1 - ‖x‖ ^ 2) - 2 * Real.log ‖den g x‖) := by
      have h3 : 2 * Real.log ‖den g x‖ = Real.log (‖den g x‖ ^ 2) := by
        rw [Real.log_pow]
        norm_num
      rw [h3, Real.exp_sub, Real.exp_log ha, Real.exp_log (by positivity), ← h1]
      field_simp
    rw [hch x hx', h2, ← Real.exp_mul, peak, Real.rpow_def_of_pos ha, hent]
    have h4 : Real.exp (-((D - 2 + 2 * s) * Real.log ‖den g x‖)) *
        Real.exp (Real.log (1 - ‖x‖ ^ 2) * (s - 1)) =
        Real.exp (-(D / 2 * Real.log (1 - ‖x‖ ^ 2))) *
        Real.exp ((Real.log (1 - ‖x‖ ^ 2) - 2 * Real.log ‖den g x‖) * (D / 2 + s - 1)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    linear_combination (F (frac g x) * (2 * s)) * h4
  have hr : ∀ x ∈ ball (0 : V K n) 1, F x * peak s ‖x‖ =
      ch x ^ D * (F x * (2 * s * (1 - ‖x‖ ^ 2) ^ ((D : ℝ) / 2 + s - 1))) := by
    intro x hx
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    have ha := one_sub_norm_sq_pos hx'
    rw [hch x hx', peak, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha]
    have h4 : Real.exp (Real.log (1 - ‖x‖ ^ 2) * (s - 1)) =
        Real.exp (-(D / 2 * Real.log (1 - ‖x‖ ^ 2))) *
        Real.exp (Real.log (1 - ‖x‖ ^ 2) * (D / 2 + s - 1)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linear_combination (F x * (2 * s)) * h4
  rw [setIntegral_congr_fun measurableSet_ball hl, setIntegral_congr_fun measurableSet_ball hr]
  exact h

theorem two_le_finrank_V (hN : 2 ≤ n * Module.finrank ℝ K) : 2 ≤ Module.finrank ℝ (V K n) := by
  rwa [finrank_V]

/-- The change of variables on the sphere. -/
theorem integral_sph_frac (hN : 2 ≤ n * Module.finrank ℝ K) (g : hypGroup K n) {F : V K n → ℝ}
    (hF : ContinuousOn F (closedBall 0 1)) :
    ∫ ξ, F (frac g (ξ : V K n)) * Real.exp (-(entropy K n * Real.log ‖den g (ξ : V K n)‖))
        ∂sph (V K n) = ∫ ξ, F (ξ : V K n) ∂sph (V K n) := by
  have hfin := two_le_finrank_V (K := K) hN
  have hmaps : MapsTo (frac g) (closedBall 0 1) (closedBall 0 1) := fun x hx =>
    mem_closedBall_zero_iff.2 (norm_frac_le g (mem_closedBall_zero_iff.1 hx))
  have hl : ContinuousOn (fun x : V K n => Real.log ‖den g x‖) (closedBall 0 1) := by
    refine ContinuousOn.log ?_ fun x hx =>
      norm_ne_zero_iff.2 (den_ne_zero g (mem_closedBall_zero_iff.1 hx))
    exact (continuous_den_uncurry.comp (continuous_const.prodMk continuous_id)).norm.continuousOn
  have hFg : ContinuousOn (fun x : V K n => F (frac g x)) (closedBall 0 1) :=
    hF.comp (continuousOn_frac_right g) hmaps
  have hc : ∀ c : ℝ, ContinuousOn
      (fun x : V K n => F (frac g x) * Real.exp (-(c * Real.log ‖den g x‖))) (closedBall 0 1) :=
    fun c => hFg.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hl).neg)
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : V K n) 1).exists_bound_of_continuousOn hl
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V K n) 1).exists_bound_of_continuousOn
    (hc (entropy K n))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (by simp))
  have ht1 : Tendsto (fun k => 2 * par k * L) atTop (𝓝 0) := by
    simpa using (tendsto_par.const_mul 2).mul_const L
  have ht2 : Tendsto (fun k => C * (2 * (2 * par k * L))) atTop (𝓝 0) := by
    simpa using (ht1.const_mul 2).const_mul C
  have h1 := tendsto_integral_peak_of_uniform hfin (hc (entropy K n))
    (F := fun k x => F (frac g x) * Real.exp (-((entropy K n + 2 * par k) * Real.log ‖den g x‖)))
    (fun k => hc _) ht2 (by
      filter_upwards [ht1.eventually_lt_const zero_lt_one] with k hk x hx
      have hp := par_pos k
      have h3 : |2 * par k * Real.log ‖den g x‖| ≤ 2 * par k * L := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left (hL x hx) (by linarith)
      have h4 : |Real.exp (-(2 * par k * Real.log ‖den g x‖)) - 1| ≤ 2 * (2 * par k * L) := by
        refine (Real.abs_exp_sub_one_le ?_).trans ?_
        · rw [abs_neg]
          exact h3.trans hk.le
        · rw [abs_neg]
          linarith
      have h5 : F (frac g x) * Real.exp (-((entropy K n + 2 * par k) * Real.log ‖den g x‖)) -
          F (frac g x) * Real.exp (-(entropy K n * Real.log ‖den g x‖)) =
          F (frac g x) * Real.exp (-(entropy K n * Real.log ‖den g x‖)) *
            (Real.exp (-(2 * par k * Real.log ‖den g x‖)) - 1) := by
        have h6 : Real.exp (-((entropy K n + 2 * par k) * Real.log ‖den g x‖)) =
            Real.exp (-(entropy K n * Real.log ‖den g x‖)) *
              Real.exp (-(2 * par k * Real.log ‖den g x‖)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [h6]
        ring
      rw [h5, abs_mul]
      exact mul_le_mul (hC x hx) h4 (abs_nonneg _) ((norm_nonneg _).trans (hC x hx)))
  have h2 := tendsto_integral_peak hfin hF
  exact tendsto_nhds_unique h1 (h2.congr fun k => (integral_peak_frac hN g F (par k)).symm)

/-! ## The visual measures -/

theorem sph_univ_ne_zero (hN : 2 ≤ n * Module.finrank ℝ K) : sph (V K n) univ ≠ 0 := by
  haveI : Nontrivial (V K n) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by have := two_le_finrank_V (K := K) hN; omega)
  rw [Ne, Measure.measure_univ_eq_zero]
  exact Measure.toSphere_ne_zero volume

theorem isProbabilityMeasure_visual0 (hN : 2 ≤ n * Module.finrank ℝ K) :
    IsProbabilityMeasure (visual0 K n) := ⟨by
  rw [visual0, Measure.smul_apply, Measure.map_apply Bdry.continuous_ofSphere.measurable
    MeasurableSet.univ, preimage_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (sph_univ_ne_zero hN) (measure_ne_top _ _)]⟩

instance : IsFiniteMeasure (visual0 K n) := by
  by_cases h : sph (V K n) univ = 0
  · have h1 : (sph (V K n)).map (Bdry.ofSphere : _ → Bdry K n) = 0 := by
      rw [Measure.measure_univ_eq_zero.1 h, Measure.map_zero]
    rw [visual0, h1, smul_zero]
    infer_instance
  · refine ⟨?_⟩
    rw [visual0, Measure.smul_apply, Measure.map_apply Bdry.continuous_ofSphere.measurable
      MeasurableSet.univ, preimage_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel h (measure_ne_top _ _)]
    exact ENNReal.one_lt_top

theorem integral_visual0 {f : Bdry K n → ℝ} (hf : Continuous f) :
    ∫ ξ, f ξ ∂visual0 K n =
      ((sph (V K n)).real univ)⁻¹ * ∫ ξ, f (Bdry.ofSphere ξ) ∂sph (V K n) := by
  rw [visual0, integral_smul_measure, integral_map Bdry.continuous_ofSphere.measurable.aemeasurable
    hf.aestronglyMeasurable, ENNReal.toReal_inv, smul_eq_mul]
  rfl

theorem continuous_buse_left (y : Hyp K n) : Continuous fun ξ : Bdry K n => buse ξ y :=
  (continuous_buse (K := K) (n := n)).comp' (f := fun ξ => (ξ, y))
    (continuous_id.prodMk continuous_const)

theorem integral_visual (y : Hyp K n) (f : Bdry K n → ℝ) :
    ∫ ξ, f ξ ∂visual y =
      ∫ ξ, Real.exp (-(entropy K n * buse ξ y)) * f ξ ∂visual0 K n := by
  have hc : Continuous fun ξ : Bdry K n => Real.exp (-(entropy K n * buse ξ y)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_buse_left y)).neg
  have h1 : (fun ξ : Bdry K n => ENNReal.ofReal (Real.exp (-(entropy K n * buse ξ y)))) =
      fun ξ : Bdry K n =>
        ((Real.toNNReal (Real.exp (-(entropy K n * buse ξ y))) : NNReal) : ℝ≥0∞) := rfl
  have hm : Measurable fun ξ : Bdry K n =>
      Real.toNNReal (Real.exp (-(entropy K n * buse ξ y))) :=
    (continuous_real_toNNReal.comp hc).measurable
  rw [visual, h1, integral_withDensity_eq_integral_smul hm]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  change Real.toNNReal (Real.exp _) • f ξ = _
  rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, smul_eq_mul]

instance (y : Hyp K n) : IsFiniteMeasure (visual y) := by
  have hc : Continuous fun ξ : Bdry K n => Real.exp (-(entropy K n * buse ξ y)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_buse_left y)).neg
  have hi : Integrable (fun ξ : Bdry K n => Real.exp (-(entropy K n * buse ξ y)))
      (visual0 K n) := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact isFiniteMeasure_withDensity_ofReal hi.2

theorem visual_zero : visual (0 : Hyp K n) = visual0 K n := by
  simp [visual]

/-- An element `g` of the group carries `visual0` to the visual measure of the image of the
centre. -/
theorem map_smul_visual0 (hN : 2 ≤ n * Module.finrank ℝ K) (g : hypGroup K n) :
    (visual0 K n).map (fun ξ => g • ξ) = visual (g • (0 : Hyp K n)) := by
  have hg : Continuous fun ξ : Bdry K n => g • ξ := continuous_const_smul g
  haveI : IsFiniteMeasure ((visual0 K n).map fun ξ : Bdry K n => g • ξ) :=
    Measure.isFiniteMeasure_map _ _
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun Φ => ?_
  obtain ⟨Ψ, -, hΨ⟩ :=
    Φ.exists_extension_norm_eq_of_isClosedEmbedding (Bdry.isClosedEmbedding_val (K := K) (n := n))
  have hΨ' : ∀ ξ : Bdry K n, Ψ (ξ : V K n) = Φ ξ := fun ξ => congrFun hΨ ξ
  set y : Hyp K n := g • (0 : Hyp K n) with hy
  have hE : ContinuousOn (fun x : V K n => Real.exp (-(entropy K n * buseV x (y : V K n))))
      (closedBall 0 1) := by
    have h1 : ContinuousOn (fun x : V K n => buseV x (y : V K n)) (closedBall 0 1) :=
      (contDiffOn_buseV (K := K) (n := n) (m := 0)).continuousOn.comp
        (f := fun x : V K n => (x, (y : V K n))) (by fun_prop) fun x hx => by
          have hx' := mem_closedBall_zero_iff.1 hx
          exact ⟨by nlinarith [y.norm_lt, norm_nonneg (y : V K n), norm_nonneg x], y.norm_lt⟩
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul h1).neg
  have h2 := integral_sph_frac hN g
    (F := fun x => Real.exp (-(entropy K n * buseV x (y : V K n))) * Ψ x)
    (hE.mul Ψ.continuous.continuousOn)
  have hc : Continuous fun ξ : Bdry K n => Real.exp (-(entropy K n * buse ξ y)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_buse_left y)).neg
  have hΦg : Continuous fun ξ : Bdry K n => Φ (g • ξ) := Φ.continuous.comp hg
  have hcΦ : Continuous fun ξ : Bdry K n => Real.exp (-(entropy K n * buse ξ y)) * Φ ξ :=
    hc.mul Φ.continuous
  rw [integral_map hg.measurable.aemeasurable Φ.continuous.aestronglyMeasurable, integral_visual,
    integral_visual0 hΦg, integral_visual0 hcΦ]
  congr 1
  refine Eq.trans ?_ (h2.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have h3 := buse_smul_zero g (Bdry.ofSphere ξ)
    rw [← hy] at h3
    have h4 : buseV (frac g (ξ : V K n)) (y : V K n) = -Real.log ‖den g (ξ : V K n)‖ := h3
    have h5 : Ψ (frac g (ξ : V K n)) = Φ (g • Bdry.ofSphere ξ) := hΨ' (g • Bdry.ofSphere ξ)
    change Φ (g • Bdry.ofSphere ξ) = Real.exp (-(entropy K n * buseV (frac g (ξ : V K n)) _)) *
      Ψ (frac g (ξ : V K n)) * Real.exp (-(entropy K n * Real.log ‖den g (ξ : V K n)‖))
    rw [h4, h5, mul_right_comm, ← Real.exp_add]
    have h6 : -((entropy K n : ℝ) * -Real.log ‖den g (ξ : V K n)‖) +
        -(entropy K n * Real.log ‖den g (ξ : V K n)‖) = 0 := by ring
    rw [h6, Real.exp_zero, one_mul]
  · refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have h5 : Ψ (ξ : V K n) = Φ (Bdry.ofSphere ξ) := hΨ' (Bdry.ofSphere ξ)
    change Real.exp (-(entropy K n * buseV (ξ : V K n) (y : V K n))) * Ψ (ξ : V K n) = _
    rw [h5]
    rfl

/-- **The group carries visual measures to visual measures.** -/
theorem map_smul_visual (hN : 2 ≤ n * Module.finrank ℝ K) (g : hypGroup K n) (y : Hyp K n) :
    (visual y).map (fun ξ => g • ξ) = visual (g • y) := by
  have h1 := map_smul_visual0 hN (boost y)
  have h2 := map_smul_visual0 hN (g * boost y)
  rw [boost_smul_zero] at h1
  rw [mul_smul, boost_smul_zero] at h2
  rw [← h1, ← h2, Measure.map_map (continuous_const_smul g).measurable
    (continuous_const_smul (boost y)).measurable]
  congr 1
  funext ξ
  exact (mul_smul g (boost y) ξ).symm

theorem isProbabilityMeasure_visual (hN : 2 ≤ n * Module.finrank ℝ K) (y : Hyp K n) :
    IsProbabilityMeasure (visual y) := by
  haveI := isProbabilityMeasure_visual0 (K := K) hN
  rw [← boost_smul_zero y, ← map_smul_visual0 hN]
  exact Measure.isProbabilityMeasure_map (continuous_const_smul (boost y)).measurable.aemeasurable

theorem visual_absolutelyContinuous (y z : Hyp K n) : visual y ≪ visual z := by
  have hc : Continuous fun ξ : Bdry K n => Real.exp (-(entropy K n * buse ξ z)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_buse_left z)).neg
  refine (withDensity_absolutelyContinuous _ _).trans ?_
  refine withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp hc.measurable).aemeasurable
    (Eventually.of_forall fun ξ => ?_)
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-- A nonempty open set of the boundary has positive measure. -/
theorem visual_ne_zero_of_isOpen (y : Hyp K n) {U : Set (Bdry K n)} (hU : IsOpen U)
    (hne : U.Nonempty) : visual y U ≠ 0 := by
  intro h
  have h0 : visual0 K n U = 0 := by
    rw [← visual_zero]
    exact visual_absolutelyContinuous 0 y h
  have hpos : sph (V K n) (Bdry.ofSphere ⁻¹' U) ≠ 0 := by
    obtain ⟨ξ, hξ⟩ := hne
    have ho : IsOpen (Bdry.ofSphere ⁻¹' U : Set (sphere (0 : V K n) 1)) :=
      hU.preimage Bdry.continuous_ofSphere
    exact ho.measure_ne_zero _ ⟨ξ, hξ⟩
  rw [visual0, Measure.smul_apply, Measure.map_apply Bdry.continuous_ofSphere.measurable
    hU.measurableSet, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero] at h0
  exact h0.elim (measure_ne_top _ _) hpos

open scoped Pointwise in
/-- The visual measures have no atoms. -/
theorem noAtoms_visual (hN : 2 ≤ n * Module.finrank ℝ K) (y : Hyp K n) :
    NullSingletonClass (visual y) := by
  have hfin := two_le_finrank_V (K := K) hN
  refine ⟨fun ξ => ?_⟩
  have h0 : visual0 K n {ξ} = 0 := by
    have h1 : sph (V K n) (Bdry.ofSphere ⁻¹' {ξ}) = 0 := by
      obtain ⟨ζ, hζ⟩ : ∃ ζ : sphere (0 : V K n) 1, Bdry.ofSphere ζ = ξ :=
        ⟨⟨(ξ : V K n), mem_sphere_zero_iff_norm.2 ξ.norm_eq⟩, rfl⟩
      have h2 : (Bdry.ofSphere ⁻¹' {ξ} : Set (sphere (0 : V K n) 1)) = {ζ} := by
        ext η
        rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, ← hζ]
        exact ⟨fun h => Subtype.ext (congrArg Bdry.val h), fun h => by rw [h]⟩
      rw [h2, Measure.toSphere_apply' _ (measurableSet_singleton _)]
      have h3 : Ioo (0 : ℝ) 1 • ((↑) '' ({ζ} : Set (sphere (0 : V K n) 1)) : Set (V K n)) ⊆
          (Submodule.span ℝ {(ζ : V K n)} : Set (V K n)) := by
        rintro _ ⟨r, -, _, ⟨η, rfl, rfl⟩, rfl⟩
        exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
      have h4 : (volume : Measure (V K n)) (Submodule.span ℝ {(ζ : V K n)} : Set (V K n)) = 0 := by
        refine Measure.addHaar_submodule _ _ fun h5 => ?_
        have h7 : (ζ : V K n) ≠ 0 := by
          rw [← norm_ne_zero_iff, mem_sphere_zero_iff_norm.1 ζ.2]
          exact one_ne_zero
        have h6 := finrank_span_singleton (K := ℝ) h7
        rw [h5, finrank_top] at h6
        omega
      rw [measure_mono_null h3 h4, mul_zero]
    rw [visual0, Measure.smul_apply, Measure.map_apply Bdry.continuous_ofSphere.measurable
      (measurableSet_singleton _), h1, smul_zero]
  exact withDensity_absolutelyContinuous _ _ h0

/-- (0.1), second part, at the centre. -/
theorem integral_inner_sq_visual0 (hN : 2 ≤ n * Module.finrank ℝ K) (v : V K n) :
    ∫ ξ, ⟪(ξ : V K n), v⟫ ^ 2 ∂visual0 K n = ‖v‖ ^ 2 / Module.finrank ℝ (V K n) := by
  have hfin := two_le_finrank_V (K := K) hN
  have h1 := integral_sph_inner_sq hfin v
  have h2 : (sph (V K n)).real univ ≠ 0 :=
    (ENNReal.toReal_ne_zero).2 ⟨sph_univ_ne_zero hN, measure_ne_top _ _⟩
  have h3 : (Module.finrank ℝ (V K n) : ℝ) ≠ 0 := by
    have : Module.finrank ℝ (V K n) ≠ 0 := by omega
    exact_mod_cast this
  rw [integral_visual0 (by fun_prop)]
  simp only [Bdry.val_ofSphere]
  field_simp
  linarith

/-- (0.1), second part, at every point: `g` moves `y` to the centre. -/
theorem integral_inner_sq_visual (hN : 2 ≤ n * Module.finrank ℝ K) (g : hypGroup K n) {y : Hyp K n}
    (hg : g • y = 0) (v : V K n) :
    ∫ ξ : Bdry K n, ⟪((g • ξ : Bdry K n) : V K n), v⟫ ^ 2 ∂visual y =
      ‖v‖ ^ 2 / Module.finrank ℝ (V K n) := by
  have h1 := map_smul_visual hN g y
  rw [hg, visual_zero] at h1
  have hc : Continuous fun ξ : Bdry K n => ⟪(ξ : V K n), v⟫ ^ 2 := by fun_prop
  rw [← integral_inner_sq_visual0 hN v, ← h1,
    integral_map (continuous_const_smul g).measurable.aemeasurable hc.aestronglyMeasurable]

end HyperbolicLatticeCouplings.Lib.Taut
