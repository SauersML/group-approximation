/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Model.Linear
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# The invariant volume of hyperbolic space

The volume is given by the density `(1 - ‖x‖ ^ 2) ^ (-(n + 1) δ / 2)` on the unit ball of `K ^ n`,
`δ` the real dimension of `K`. That it is invariant under the group needs no derivative: up to a
constant it is the image of Lebesgue measure on the region `0 < q < 1` of `K × K ^ n`, where
`q (a, x) = ‖a‖ ^ 2 - ‖x‖ ^ 2`, under the projection `(a, x) ↦ x * a⁻¹` (`cone_formula`). The group
acts on that region by linear maps, which preserve `q` and Lebesgue measure.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open scoped RealInnerProductSpace Matrix ENNReal
open MeasureTheory

namespace QuaternionicCayleyMERigidity.Lib.Taut

section Measure

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ} [MeasurableSpace K] [BorelSpace K]

instance (priority := 100) : SecondCountableTopology K :=
  haveI : ProperSpace K := FiniteDimensional.proper ℝ K
  inferInstance

/-- Multiplication by a unit scalar from the right, as a linear isometry. -/
noncomputable def rmulIso (u : K) (hu : ‖u‖ = 1) : V K n ≃ₗᵢ[ℝ] V K n where
  toFun x := rmul x u
  invFun x := rmul x u⁻¹
  map_add' x y := by
    ext i
    simp [add_mul]
  map_smul' r x := by
    ext i
    simp [smul_mul_assoc]
  left_inv x := by
    have h : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
    simp [rmul_rmul, mul_inv_cancel₀ h]
  right_inv x := by
    have h : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
    simp [rmul_rmul, inv_mul_cancel₀ h]
  norm_map' x := by
    change ‖rmul x u‖ = ‖x‖
    rw [norm_rmul, hu, mul_one]

theorem volume_preimage_rmul {a : K} (ha : a ≠ 0) {s : Set (V K n)} (hs : MeasurableSet s) :
    volume ((fun x : V K n => rmul x a⁻¹) ⁻¹' s) =
      ENNReal.ofReal (‖a‖ ^ (n * Module.finrank ℝ K)) * volume s := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hu : ‖‖a‖ • a⁻¹‖ = 1 := by
    rw [norm_smul, norm_norm, norm_inv, mul_inv_cancel₀ ha'.ne']
  have h1 : (fun x : V K n => rmul x a⁻¹) ⁻¹' s =
      (fun x : V K n => ‖a‖⁻¹ • x) ⁻¹' (rmulIso (n := n) (‖a‖ • a⁻¹) hu ⁻¹' s) := by
    ext x
    have h2 : rmul (‖a‖⁻¹ • x) (‖a‖ • a⁻¹) = rmul x a⁻¹ := by
      ext i
      rw [rmul_apply, rmul_apply, PiLp.smul_apply, smul_mul_assoc, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ ha'.ne', one_smul]
    change rmul x a⁻¹ ∈ s ↔ rmul (‖a‖⁻¹ • x) (‖a‖ • a⁻¹) ∈ s
    rw [h2]
  rw [h1, Measure.addHaar_preimage_smul volume (inv_ne_zero ha'.ne'),
    (rmulIso (n := n) (‖a‖ • a⁻¹) hu).measurePreserving.measure_preimage hs.nullMeasurableSet,
    finrank_V, inv_pow, inv_inv, abs_of_nonneg (by positivity)]

/-- The constant of `cone_formula`. -/
noncomputable def coneConst (K : Type*) [NormedDivisionRing K] [InnerProductSpace ℝ K]
    [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K] (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ a in Metric.ball (0 : K) 1, ENNReal.ofReal (‖a‖ ^ (n * Module.finrank ℝ K))

theorem coneConst_ne_top : coneConst K n ≠ ∞ := by
  have h : coneConst K n ≤ ∫⁻ _ in Metric.ball (0 : K) 1, 1 := by
    refine setLIntegral_mono measurable_const fun a ha => ?_
    rw [mem_ball_zero_iff] at ha
    exact ENNReal.ofReal_le_one.2 (pow_le_one₀ (norm_nonneg a) ha.le)
  refine ne_top_of_le_ne_top ?_ h
  rw [setLIntegral_const, one_mul]
  exact measure_ball_lt_top.ne

theorem coneConst_ne_zero : coneConst K n ≠ 0 := by
  have hm : Measurable fun a : K => ENNReal.ofReal (‖a‖ ^ (n * Module.finrank ℝ K)) := by fun_prop
  rw [coneConst, ← pos_iff_ne_zero, lintegral_pos_iff_support hm]
  have h1 : ({0}ᶜ : Set K) ⊆
      Function.support fun a : K => ENNReal.ofReal (‖a‖ ^ (n * Module.finrank ℝ K)) := by
    intro a ha
    have : 0 < ‖a‖ := norm_pos_iff.2 ha
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono h1)
  rw [Measure.restrict_apply (measurableSet_singleton _).compl, Set.inter_comm,
    ← Set.sdiff_eq, measure_sdiff_null (measure_singleton _)]
  exact Metric.measure_ball_pos _ _ one_pos

/-- The integral of `‖a‖ ^ N` over a ball of `K`, by scaling. -/
theorem lintegral_ball_pow {R : ℝ} (hR : 0 < R) :
    ∫⁻ a in Metric.ball (0 : K) R, ENNReal.ofReal (‖a‖ ^ (n * Module.finrank ℝ K)) =
      ENNReal.ofReal (R ^ ((n + 1) * Module.finrank ℝ K)) * coneConst K n := by
  set N := n * Module.finrank ℝ K with hN
  set f : K → ℝ≥0∞ := fun a => ENNReal.ofReal (‖a‖ ^ N) with hf
  have hm : Measurable f := by fun_prop
  have h1 : Measure.map (fun a : K => R • a) volume =
      ENNReal.ofReal ((R ^ Module.finrank ℝ K)⁻¹) • (volume : Measure K) := by
    rw [Measure.map_addHaar_smul volume hR.ne', abs_of_nonneg (by positivity)]
  have h2 : ∫⁻ a, (Metric.ball (0 : K) R).indicator f a ∂(Measure.map (fun a : K => R • a) volume) =
      ENNReal.ofReal (R ^ N) * coneConst K n := by
    rw [lintegral_map (hm.indicator Metric.isOpen_ball.measurableSet) (by fun_prop), coneConst,
      ← lintegral_const_mul _ hm, ← lintegral_indicator Metric.isOpen_ball.measurableSet]
    refine lintegral_congr fun a => ?_
    by_cases ha : a ∈ Metric.ball (0 : K) 1
    · have ha' : R • a ∈ Metric.ball (0 : K) R := by
        rw [mem_ball_zero_iff] at ha ⊢
        rw [norm_smul, Real.norm_of_nonneg hR.le]
        nlinarith
      rw [Set.indicator_of_mem ha', Set.indicator_of_mem ha, ← ENNReal.ofReal_mul (by positivity)]
      simp only [hf]
      rw [norm_smul, Real.norm_of_nonneg hR.le, mul_pow]
    · have ha' : R • a ∉ Metric.ball (0 : K) R := by
        rw [mem_ball_zero_iff] at ha ⊢
        rw [norm_smul, Real.norm_of_nonneg hR.le]
        rw [not_lt] at ha ⊢
        nlinarith
      rw [Set.indicator_of_notMem ha', Set.indicator_of_notMem ha]
  rw [h1, lintegral_smul_measure, lintegral_indicator Metric.isOpen_ball.measurableSet,
    smul_eq_mul] at h2
  have h3 : ENNReal.ofReal (R ^ Module.finrank ℝ K) *
      ENNReal.ofReal ((R ^ Module.finrank ℝ K)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  calc ∫⁻ a in Metric.ball (0 : K) R, f a
      = ENNReal.ofReal (R ^ Module.finrank ℝ K) * (ENNReal.ofReal ((R ^ Module.finrank ℝ K)⁻¹) *
          ∫⁻ a in Metric.ball (0 : K) R, f a) := by rw [← mul_assoc, h3, one_mul]
    _ = _ := by
        rw [h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_add]
        congr 3
        rw [hN]
        ring

theorem measurable_coneProj : Measurable (coneProj : K × V K n → V K n) := by
  have h : ∀ i, Measurable fun p : K × V K n => p.2 i * p.1⁻¹ := fun i => by
    have h1 : Measurable fun p : K × V K n => p.2 i :=
      (PiLp.continuous_apply 2 (fun _ : Fin n => K) i).measurable.comp measurable_snd
    have h2 : Measurable fun p : K × V K n => p.1⁻¹ := measurable_fst.inv
    exact h1.mul h2
  exact (WithLp.measurable_toLp 2 (Fin n → K)).comp (Measurable.of_eval h)

theorem measurableSet_coneRegion : MeasurableSet (coneRegion K n) := by
  have h : Continuous fun p : K × V K n => ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 := by fun_prop
  exact ((isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)).measurableSet

theorem measurable_ch : Measurable (ch : V K n → ℝ) := by
  unfold ch
  fun_prop

/-- The image of Lebesgue measure on the region `0 < q < 1` under the projection to the ball. -/
theorem cone_formula {s : Set (V K n)} (hs : MeasurableSet s) (hs1 : s ⊆ Metric.ball 0 1) :
    (volume : Measure (K × V K n)) (coneRegion K n ∩ coneProj ⁻¹' s) =
      coneConst K n *
        ∫⁻ x in s, ENNReal.ofReal (ch x ^ ((n + 1) * Module.finrank ℝ K)) := by
  set N := n * Module.finrank ℝ K with hN
  set F : K → V K n → ℝ≥0∞ := fun a x =>
    ({p : K × V K n | ‖p.1‖ < ch p.2}.indicator fun p => ENNReal.ofReal (‖p.1‖ ^ N)) (a, x) with hF
  have hS : MeasurableSet {p : K × V K n | ‖p.1‖ < ch p.2} :=
    measurableSet_lt measurable_fst.norm (measurable_ch.comp measurable_snd)
  have hFm : Measurable (Function.uncurry F) := by
    have h : Measurable fun p : K × V K n => ENNReal.ofReal (‖p.1‖ ^ N) := by fun_prop
    exact h.indicator hS
  have h1 : ∀ᵐ a : K, volume (Prod.mk a ⁻¹' (coneRegion K n ∩ coneProj ⁻¹' s)) =
      ∫⁻ x in s, F a x := by
    have h0 : ∀ᵐ a : K, a ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [h0] with a ha
    have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
    have hSa : MeasurableSet {x : V K n | ‖a‖ < ch x} :=
      measurableSet_lt measurable_const measurable_ch
    have h2 : Prod.mk a ⁻¹' (coneRegion K n ∩ coneProj ⁻¹' s) =
        (fun x : V K n => rmul x a⁻¹) ⁻¹' (s ∩ {x | ‖a‖ < ch x}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, coneRegion, coneProj]
      have hx : ‖x‖ = ‖a‖ * ‖rmul x a⁻¹‖ := by
        rw [norm_rmul, norm_inv]
        field_simp
      constructor
      · rintro ⟨⟨h3, h4⟩, h5⟩
        refine ⟨h5, ?_⟩
        have h6 : ‖rmul x a⁻¹‖ < 1 := mem_ball_zero_iff.1 (hs1 h5)
        have h7 := norm_sq_eq_ch h6
        have h8 := ch_pos h6
        have h9 : ‖a‖ ^ 2 * (ch (rmul x a⁻¹))⁻¹ ^ 2 < 1 := by
          rw [hx, mul_pow, h7] at h4
          linarith
        have h10 : ‖a‖ * (ch (rmul x a⁻¹))⁻¹ < 1 := by
          rw [← mul_pow] at h9
          exact (pow_lt_one_iff_of_nonneg (by positivity) two_ne_zero).1 h9
        rwa [← div_eq_mul_inv, div_lt_one h8] at h10
      · rintro ⟨h5, h6⟩
        have h7 : ‖rmul x a⁻¹‖ < 1 := mem_ball_zero_iff.1 (hs1 h5)
        have h8 := norm_sq_eq_ch h7
        have h9 := ch_pos h7
        have h10 : ‖a‖ ^ 2 - ‖x‖ ^ 2 = (‖a‖ * (ch (rmul x a⁻¹))⁻¹) ^ 2 := by
          rw [hx, mul_pow, h8]
          ring
        refine ⟨⟨?_, ?_⟩, h5⟩
        · rw [h10]
          positivity
        · rw [h10]
          refine pow_lt_one₀ (by positivity) ?_ two_ne_zero
          rwa [← div_eq_mul_inv, div_lt_one h9]
    rw [h2, volume_preimage_rmul ha (hs.inter hSa), ← hN]
    have h3 : ∀ x, F a x =
        {x : V K n | ‖a‖ < ch x}.indicator (fun _ => ENNReal.ofReal (‖a‖ ^ N)) x := fun x => rfl
    simp only [h3]
    rw [lintegral_indicator hSa, setLIntegral_const, Measure.restrict_apply hSa, Set.inter_comm]
  rw [Measure.volume_eq_prod, Measure.prod_apply
    (measurableSet_coneRegion.inter (measurable_coneProj hs)), lintegral_congr_ae h1,
    lintegral_lintegral_swap hFm.aemeasurable, ← lintegral_const_mul]
  · refine setLIntegral_congr_fun hs fun x hx => ?_
    have h4 : ∀ a, F a x =
        (Metric.ball (0 : K) (ch x)).indicator (fun a => ENNReal.ofReal (‖a‖ ^ N)) a := fun a => by
      by_cases h5 : ‖a‖ < ch x
      · have h6 : a ∈ Metric.ball (0 : K) (ch x) := mem_ball_zero_iff.2 h5
        rw [Set.indicator_of_mem h6]
        exact Set.indicator_of_mem (s := {p : K × V K n | ‖p.1‖ < ch p.2}) (a := (a, x)) h5 _
      · have h6 : a ∉ Metric.ball (0 : K) (ch x) := fun h => h5 (mem_ball_zero_iff.1 h)
        rw [Set.indicator_of_notMem h6]
        exact Set.indicator_of_notMem (s := {p : K × V K n | ‖p.1‖ < ch p.2}) (a := (a, x)) h5 _
    simp only [h4]
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet,
      lintegral_ball_pow (ch_pos (mem_ball_zero_iff.1 (hs1 hx))), mul_comm]
  · exact ENNReal.measurable_ofReal.comp (measurable_ch.pow_const _)

/-- The invariant volume. Its density at the centre is `1`. -/
noncomputable instance : MeasureSpace (Hyp K n) where
  volume := (Measure.comap (Hyp.val : Hyp K n → V K n) volume).withDensity fun x =>
    ENNReal.ofReal (ch (x : V K n) ^ ((n + 1) * Module.finrank ℝ K))

theorem Hyp.measurableEmbedding_val : MeasurableEmbedding (Hyp.val : Hyp K n → V K n) :=
  Hyp.isOpenEmbedding_val.measurableEmbedding

theorem Hyp.volume_def : (volume : Measure (Hyp K n)) =
    (Measure.comap (Hyp.val : Hyp K n → V K n) volume).withDensity fun x =>
      ENNReal.ofReal (ch (x : V K n) ^ ((n + 1) * Module.finrank ℝ K)) := rfl

theorem range_val : Set.range (Hyp.val : Hyp K n → V K n) = Metric.ball 0 1 :=
  Subtype.range_coe

/-- The volume of a set, computed in the ball. -/
theorem Hyp.volume_apply {s : Set (Hyp K n)} (hs : MeasurableSet s) :
    volume s = ∫⁻ x in Hyp.val '' s, ENNReal.ofReal (ch x ^ ((n + 1) * Module.finrank ℝ K)) := by
  have he := Hyp.measurableEmbedding_val (K := K) (n := n)
  have h1 : Hyp.val '' s ⊆ Set.range (Hyp.val : Hyp K n → V K n) := Set.image_subset_range _ _
  rw [Hyp.volume_def, withDensity_apply _ hs, ← Measure.restrict_restrict_of_subset h1,
    ← he.map_comap, he.restrict_map, he.lintegral_map,
    Set.preimage_image_eq _ Hyp.val_injective]

theorem coneConst_mul_volume {s : Set (Hyp K n)} (hs : MeasurableSet s) :
    coneConst K n * volume s =
      (volume : Measure (K × V K n)) (coneRegion K n ∩ coneProj ⁻¹' (Hyp.val '' s)) := by
  rw [Hyp.volume_apply hs, cone_formula (Hyp.measurableEmbedding_val.measurableSet_image.2 hs)]
  rw [← range_val]
  exact Set.image_subset_range _ _

theorem measurePreserving_linAct (g : hypGroup K n) :
    MeasurePreserving (linAct g) (volume : Measure (K × V K n)) volume := by
  have h1 := abs_det_linAct g
  have h0 : LinearMap.det (linAct g) ≠ 0 := fun h => by simp [h] at h1
  haveI : (volume : Measure (K × V K n)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  refine ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume h0, abs_inv, h1, inv_one,
    ENNReal.ofReal_one, one_smul]

/-- The volume is invariant under the group. -/
instance : SMulInvariantMeasure (hypGroup K n) (Hyp K n) volume where
  measure_preimage_smul g s hs := by
    have hgm : MeasurableSet ((fun x : Hyp K n => g • x) ⁻¹' s) :=
      (isometry_smul (Hyp K n) g).continuous.measurable hs
    have h1 := coneConst_mul_volume hs
    have h2 := coneConst_mul_volume hgm
    have hs' : MeasurableSet (coneRegion K n ∩ coneProj ⁻¹' (Hyp.val '' s)) :=
      measurableSet_coneRegion.inter
        (measurable_coneProj (Hyp.measurableEmbedding_val.measurableSet_image.2 hs))
    have h3 : linAct g ⁻¹' (coneRegion K n ∩ coneProj ⁻¹' (Hyp.val '' s)) =
        coneRegion K n ∩ coneProj ⁻¹' (Hyp.val '' ((fun x : Hyp K n => g • x) ⁻¹' s)) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_inter_iff, linAct_mem]
      refine and_congr_right fun hp => ?_
      have hlt := norm_coneProj_lt hp
      rw [coneProj_linAct g hp]
      constructor
      · rintro ⟨y, hy, hyp⟩
        refine ⟨Hyp.mk _ hlt, ?_, rfl⟩
        have h4 : g • Hyp.mk (coneProj p) hlt = y := Hyp.ext hyp.symm
        change g • Hyp.mk (coneProj p) hlt ∈ s
        rwa [h4]
      · rintro ⟨y, hy, hyp⟩
        refine ⟨g • y, hy, ?_⟩
        rw [← hyp]
        rfl
    rw [← h3, (measurePreserving_linAct g).measure_preimage hs'.nullMeasurableSet, ← h1] at h2
    exact (ENNReal.mul_right_inj coneConst_ne_zero coneConst_ne_top).1 h2

theorem continuous_ch_pow (m : ℕ) : Continuous fun x : Hyp K n => ch (x : V K n) ^ m :=
  continuous_ch.pow m

instance : IsFiniteMeasureOnCompacts (volume : Measure (Hyp K n)) where
  lt_top_of_isCompact C hC := by
    have h1 : Measure.comap (Hyp.val : Hyp K n → V K n) volume C ≠ ∞ := by
      rw [Hyp.measurableEmbedding_val.comap_apply]
      exact (hC.image Hyp.continuous_val).measure_lt_top.ne
    rw [Hyp.volume_def, withDensity_apply _ hC.measurableSet]
    exact setLIntegral_lt_top_of_isCompact h1 hC
      (f := fun x => (ch (x : V K n) ^ ((n + 1) * Module.finrank ℝ K)).toNNReal)
      (continuous_real_toNNReal.comp (continuous_ch_pow _))

instance : (volume : Measure (Hyp K n)).IsOpenPosMeasure where
  open_pos U hU hne h := by
    have h1 : Measure.comap (Hyp.val : Hyp K n → V K n) volume ≪ volume := by
      refine withDensity_absolutelyContinuous'
        (ENNReal.measurable_ofReal.comp (continuous_ch_pow _).measurable).aemeasurable ?_
      refine Filter.Eventually.of_forall fun x => ?_
      exact (ENNReal.ofReal_pos.2 (pow_pos (ch_pos x.norm_lt) _)).ne'
    have h2 := h1 h
    rw [Hyp.measurableEmbedding_val.comap_apply] at h2
    exact (Hyp.isOpenEmbedding_val.isOpenMap U hU).measure_ne_zero _ (hne.image _) h2

end Measure

end QuaternionicCayleyMERigidity.Lib.Taut
