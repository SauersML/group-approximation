/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Bary.Param
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

/-!
# The mean of the Busemann functions: proper, convex, with one critical point

Everything about convexity comes from one inequality for a single Busemann function
(`Lines.busemann_line`): if the gradient of the mean at the centre is 0, then the mean is positive
everywhere else (`energy_pos_of_meanGrad_eq_zero`).
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Bary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]

/-! ### Measures with small atoms -/

omit [InnerProductSpace ℝ V] in
theorem SmallAtoms.of_noAtoms {μ : Measure (Boundary V)} (h0 : μ ≠ 0) (h : ∀ ξ, μ {ξ} = 0) :
    SmallAtoms μ :=
  ⟨h0, fun ξ => by
    rw [h ξ]
    exact ENNReal.half_pos (by simpa using h0)⟩

omit [InnerProductSpace ℝ V] in
/-- A function that is positive outside of two points has a positive integral. -/
theorem integral_pos_of_two {μ : Measure (Boundary V)} (hμ : SmallAtoms μ) (a b : Boundary V)
    {f : Boundary V → ℝ} (hf : Integrable f μ) (h0 : ∀ ξ, 0 ≤ f ξ)
    (h1 : ∀ ξ, ξ ≠ a → ξ ≠ b → 0 < f ξ) : 0 < ∫ ξ, f ξ ∂μ := by
  refine (integral_pos_iff_support_of_nonneg h0 hf).2 (pos_iff_ne_zero.2 fun hz => ?_)
  have hsub : (univ : Set (Boundary V)) ⊆ {a} ∪ {b} ∪ Function.support f := by
    intro ξ _
    by_cases ha : ξ = a
    · exact Or.inl (Or.inl ha)
    by_cases hb : ξ = b
    · exact Or.inl (Or.inr hb)
    · exact Or.inr (h1 ξ ha hb).ne'
  have h2 : μ univ ≤ μ {a} + μ {b} :=
    calc μ univ ≤ μ ({a} ∪ {b} ∪ Function.support f) := measure_mono hsub
      _ ≤ μ ({a} ∪ {b}) + μ (Function.support f) := measure_union_le _ _
      _ ≤ μ {a} + μ {b} + 0 := add_le_add (measure_union_le _ _) hz.le
      _ = μ {a} + μ {b} := add_zero _
  have h3 := ENNReal.add_lt_add (hμ.2 a) (hμ.2 b)
  rw [ENNReal.add_halves] at h3
  exact absurd h2 (not_le.2 h3)

variable [BorelSpace V]

/-- All small balls together have at most a fixed part, less than half, of the mass. -/
theorem exists_small_balls [FiniteDimensional ℝ V] {μ : Measure (Boundary V)} [IsFiniteMeasure μ]
    (hμ : SmallAtoms μ) :
    ∃ δ > (0 : ℝ), ∃ m < μ univ / 2, ∀ ξ : Boundary V, μ (closedBall ξ δ) ≤ m := by
  have h : ∃ δ > (0 : ℝ), ∃ m < μ univ / 2, ∀ ξ ∈ (univ : Set (Boundary V)),
      μ (closedBall ξ δ) ≤ m := by
    refine IsCompact.induction_on (p := fun S : Set (Boundary V) => ∃ δ > (0 : ℝ),
      ∃ m < μ univ / 2, ∀ ξ ∈ S, μ (closedBall ξ δ) ≤ m) isCompact_univ ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, 0, ENNReal.half_pos (by simpa using hμ.1), fun ξ hξ => hξ.elim⟩
    · rintro S T hST ⟨δ, hδ, m, hm, h⟩
      exact ⟨δ, hδ, m, hm, fun ξ hξ => h ξ (hST hξ)⟩
    · rintro S T ⟨δ, hδ, m, hm, h⟩ ⟨δ', hδ', m', hm', h'⟩
      refine ⟨min δ δ', lt_min hδ hδ', max m m', max_lt hm hm', ?_⟩
      rintro ξ (hξ | hξ)
      · exact (measure_mono (closedBall_subset_closedBall (min_le_left _ _))).trans
          ((h ξ hξ).trans (le_max_left _ _))
      · exact (measure_mono (closedBall_subset_closedBall (min_le_right _ _))).trans
          ((h' ξ hξ).trans (le_max_right _ _))
    · intro ξ _
      have ht := tendsto_measure_cthickening_of_isClosed (μ := μ) (s := {ξ})
        ⟨1, one_pos, measure_ne_top _ _⟩ isClosed_singleton
      obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (ht.eventually_lt_const (hμ.2 ξ))
      have hε2 : 0 < ε / 2 := by linarith
      have h1 := @h (ε / 2) (by rw [Real.dist_0_eq_abs, abs_of_pos hε2]; linarith)
      rw [cthickening_singleton _ hε2.le] at h1
      refine ⟨ball ξ (ε / 4), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by linarith)), ε / 4,
        by linarith, μ (closedBall ξ (ε / 2)), h1, fun ξ' hξ' => measure_mono ?_⟩
      refine closedBall_subset_closedBall' ?_
      have := mem_ball.1 hξ'
      linarith
  obtain ⟨δ, hδ, m, hm, h⟩ := h
  exact ⟨δ, hδ, m, hm, fun ξ => h ξ (mem_univ _)⟩

namespace Lines

variable (L : Lines V)

/-! ### Lower bounds for one Busemann function -/

omit [MeasurableSpace V] [BorelSpace V] in
theorem busemann_lower (ξ : Boundary V) {y : V} (hy : y ∈ ball (0 : V) 1) :
    Real.log (1 - ‖y‖ ^ 2) / 2 - Real.log 2 ≤ L.busemann ξ y := by
  have h1 := one_sub_sq_pos hy
  have h2 := mem_ball_zero_iff.1 hy
  have h3 : (1 - ‖y‖ ^ 2) / 2 ≤ ‖L.gap ξ y‖ := by
    have := L.one_sub_norm_le_gap ξ y
    nlinarith [sq_nonneg (1 - ‖y‖)]
  have h4 := Real.log_le_log (by linarith) h3
  rw [Real.log_div h1.ne' two_ne_zero] at h4
  rw [busemann_eq]
  linarith

omit [MeasurableSpace V] [BorelSpace V] in
theorem busemann_lower_far (ξ : Boundary V) {c r : ℝ} {v : V} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hv : ⟪(ξ : V), v⟫ ≤ 1 - c) :
    Real.log c - Real.log (1 - ‖r • v‖ ^ 2) / 2 ≤ L.busemann ξ (r • v) := by
  have h1 : c ≤ ‖L.gap ξ (r • v)‖ := by
    have h := L.one_sub_inner_le_gap ξ (r • v)
    rw [real_inner_smul_right] at h
    have h' : r * ⟪(ξ : V), v⟫ ≤ 1 * (1 - c) :=
      (mul_le_mul_of_nonneg_left hv hr0).trans
        (mul_le_mul_of_nonneg_right hr1 (by linarith))
    linarith
  have h2 := Real.log_le_log hc0 h1
  rw [busemann_eq]
  linarith

/-! ### Derivatives of the mean -/

variable [FiniteDimensional ℝ V]

theorem integrable_busemann (μ : Measure (Boundary V)) [IsFiniteMeasure μ] {y : V}
    (hy : y ∈ ball (0 : V) 1) : Integrable (fun ξ => L.busemann ξ y) μ :=
  (L.smoothFamily_busemann μ measurable_id).integrable hy

theorem integrable_grad (μ : Measure (Boundary V)) [IsFiniteMeasure μ] {y : V}
    (hy : y ∈ ball (0 : V) 1) : Integrable (fun ξ => L.grad ξ y) μ :=
  (L.smoothFamily_grad μ measurable_id).integrable hy

/-- The gradient of the mean of the Busemann functions. -/
noncomputable def meanGrad (μ : Measure (Boundary V)) (y : V) : V := ∫ ξ, L.grad ξ y ∂μ

theorem hasFDerivAt_energy (μ : Measure (Boundary V)) [IsFiniteMeasure μ] {y : V}
    (hy : y ∈ ball (0 : V) 1) : HasFDerivAt (L.energy μ) (innerSL ℝ (L.meanGrad μ y)) y := by
  have h := L.smoothFamily_busemann μ (measurable_id (α := Boundary V))
  have h' : HasFDerivAt (L.energy μ) _ y := h.hasFDerivAt_integral hy
  refine h'.congr_fderiv ?_
  ext w
  rw [ContinuousLinearMap.integral_apply (h.integrable_deriv hy), innerSL_apply_apply,
    real_inner_comm, meanGrad, ← integral_inner (L.integrable_grad μ hy)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [innerSL_apply_apply, id]
  exact real_inner_comm _ _

theorem continuousOn_energy (μ : Measure (Boundary V)) [IsFiniteMeasure μ] :
    ContinuousOn (L.energy μ) (ball 0 1) := fun _ hy =>
  (L.hasFDerivAt_energy μ hy).continuousAt.continuousWithinAt

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem energy_zero (μ : Measure (Boundary V)) : L.energy μ 0 = 0 := by
  simp only [energy, busemann_zero, integral_zero]

theorem meanGrad_eq_zero_iff (μ : Measure (Boundary V)) [IsFiniteMeasure μ] {y : V}
    (hy : y ∈ ball (0 : V) 1) :
    HasFDerivAt (L.energy μ) (0 : V →L[ℝ] ℝ) y ↔ L.meanGrad μ y = 0 := by
  constructor
  · intro h
    have h1 := h.unique (L.hasFDerivAt_energy μ hy)
    have h2 := congrArg (fun A : V →L[ℝ] ℝ => A (L.meanGrad μ y)) h1
    simp only [zero_apply, innerSL_apply_apply] at h2
    exact inner_self_eq_zero.1 h2.symm
  · intro h
    have h1 := L.hasFDerivAt_energy μ hy
    rwa [h, map_zero] at h1

omit [FiniteDimensional ℝ V] in
theorem integrable_inner_bd (μ : Measure (Boundary V)) [IsFiniteMeasure μ] (v : V) :
    Integrable (fun ξ : Boundary V => ⟪(ξ : V), v⟫) μ := by
  have hc : Continuous fun ξ : Boundary V => ⟪(ξ : V), v⟫ := by fun_prop
  refine Integrable.of_bound hc.aestronglyMeasurable ‖v‖ (ae_of_all _ fun ξ => ?_)
  have h := abs_real_inner_le_norm (ξ : V) v
  rwa [norm_bd, one_mul] at h

theorem integral_inner_bd (μ : Measure (Boundary V)) [IsFiniteMeasure μ] (v : V) :
    ∫ ξ : Boundary V, ⟪(ξ : V), v⟫ ∂μ = -⟪v, L.meanGrad μ 0⟫ := by
  rw [meanGrad, ← integral_inner (L.integrable_grad μ zero_mem_ball), ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [grad_zero, inner_neg_right, neg_neg]
  exact real_inner_comm _ _

/-- If the centre is a critical point, then the mean is positive everywhere else. -/
theorem energy_pos_of_meanGrad_eq_zero {μ : Measure (Boundary V)} [IsFiniteMeasure μ]
    (hμ : SmallAtoms μ) (h : L.meanGrad μ 0 = 0) {y : V} (hy : y ∈ ball (0 : V) 1) (h0 : y ≠ 0) :
    0 < L.energy μ y := by
  obtain ⟨s, v, hs, hv, rfl⟩ := exists_tanh_smul hy h0
  have hv' : ‖-v‖ = 1 := by rw [norm_neg, hv]
  have hline : ∀ ξ : Boundary V,
      0 ≤ L.busemann ξ (Real.tanh s • v) + ⟪(ξ : V), v⟫ * s ∧
      ((ξ : V) ≠ v → (ξ : V) ≠ -v → 0 < L.busemann ξ (Real.tanh s • v) + ⟪(ξ : V), v⟫ * s) := by
    intro ξ
    obtain ⟨m, hm, h1, h2⟩ := L.busemann_line ξ hv 0
    have h3 := h1 s
    rw [hm rfl, Real.tanh_zero, zero_smul, busemann_zero] at h3
    refine ⟨by linarith, fun ha hb => ?_⟩
    have h4 := h2 ha hb s hs.ne'
    rw [hm rfl, Real.tanh_zero, zero_smul, busemann_zero] at h4
    linarith
  have hint1 := L.integrable_busemann μ hy
  have hint2 := (integrable_inner_bd μ v).mul_const s
  have hpos : 0 < ∫ ξ : Boundary V, (L.busemann ξ (Real.tanh s • v) + ⟪(ξ : V), v⟫ * s) ∂μ := by
    refine integral_pos_of_two hμ ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
      ⟨-v, mem_sphere_zero_iff_norm.2 hv'⟩ (hint1.add hint2) (fun ξ => (hline ξ).1)
      fun ξ ha hb => (hline ξ).2 (fun h => ha (Subtype.ext h)) fun h => hb (Subtype.ext h)
  rw [integral_add hint1 hint2, integral_mul_const, L.integral_inner_bd, h, inner_zero_right,
    neg_zero, zero_mul, add_zero] at hpos
  exact hpos

theorem isBar_zero {μ : Measure (Boundary V)} [IsFiniteMeasure μ] (hμ : SmallAtoms μ)
    (h : L.meanGrad μ 0 = 0) : L.IsBar μ 0 := by
  refine ⟨zero_mem_ball, fun y hy => ?_⟩
  by_cases h0 : y = 0
  · rw [h0]
  · rw [energy_zero]
    exact (L.energy_pos_of_meanGrad_eq_zero hμ h hy h0).le

theorem IsBar.meanGrad_eq_zero {L : Lines V} {μ : Measure (Boundary V)} [IsFiniteMeasure μ] {q : V}
    (hq : L.IsBar μ q) : L.meanGrad μ q = 0 := by
  have hmin : IsLocalMin (L.energy μ) q := by
    filter_upwards [isOpen_ball.mem_nhds hq.1] with y hy using hq.2 y hy
  have h := hmin.hasFDerivAt_eq_zero (L.hasFDerivAt_energy μ hq.1)
  refine (L.meanGrad_eq_zero_iff μ hq.1).1 ?_
  have h' := L.hasFDerivAt_energy μ hq.1
  rwa [h] at h'

/-! ### The mean is proper -/

theorem energyProper : L.EnergyProper := by
  intro μ hfin hμ C
  obtain ⟨δ, hδ, m, hm, hb⟩ := exists_small_balls hμ
  set M := μ.real univ with hM
  have hm2 : m.toReal < M / 2 := by
    have h := (ENNReal.toReal_lt_toReal hm.ne_top
      (ENNReal.div_ne_top (measure_ne_top μ univ) two_ne_zero)).2 hm
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ← measureReal_def] at h
    rw [hM]
    exact h
  set c := min 1 (δ ^ 2 / 2) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc2 : c ≤ δ ^ 2 / 2 := min_le_right _ _
  have hlc : Real.log c ≤ 0 := Real.log_nonpos hc0.le hc1
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  set K := Real.log c - Real.log 2 with hK
  set T := (C - K * M) / (M / 2 - m.toReal) with hT
  refine ⟨max (1 / 2) (1 - Real.exp (-T) / 2),
    max_lt (by norm_num) (by linarith [Real.exp_pos (-T)]), fun y hy hr => ?_⟩
  have hy1 := mem_ball_zero_iff.1 hy
  have hr1 : 1 / 2 ≤ ‖y‖ := (le_max_left _ _).trans hr
  have hr2 : 1 - Real.exp (-T) / 2 ≤ ‖y‖ := (le_max_right _ _).trans hr
  have hy0 : 0 < ‖y‖ := by linarith
  have hsq := one_sub_sq_pos hy
  set v := ‖y‖⁻¹ • y with hv
  have hv1 : ‖v‖ = 1 := by rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
  have hyv : ‖y‖ • v = y := by rw [hv, smul_smul, mul_inv_cancel₀ hy0.ne', one_smul]
  set l := -Real.log (1 - ‖y‖ ^ 2) with hl
  have hl0 : 0 ≤ l := by
    have h := Real.log_nonpos hsq.le (by nlinarith [sq_nonneg ‖y‖])
    linarith
  have hlT : T ≤ l := by
    have h1 : 1 - ‖y‖ ^ 2 ≤ Real.exp (-T) := by nlinarith [sq_nonneg (1 - ‖y‖)]
    have h2 := Real.log_le_log hsq h1
    rw [Real.log_exp] at h2
    linarith
  set S := closedBall (⟨v, mem_sphere_zero_iff_norm.2 hv1⟩ : Boundary V) δ with hS
  have hSm : MeasurableSet S := isClosed_closedBall.measurableSet
  have hpt : ∀ ξ : Boundary V, K + l / 2 - l * S.indicator 1 ξ ≤ L.busemann ξ y := by
    intro ξ
    by_cases hξ : ξ ∈ S
    · rw [indicator_of_mem hξ, Pi.one_apply]
      have h := L.busemann_lower ξ hy
      linarith
    · rw [indicator_of_notMem hξ]
      have h1 : δ < ‖(ξ : V) - v‖ := by
        rw [hS, mem_closedBall, not_le, Subtype.dist_eq, dist_eq_norm] at hξ
        exact hξ
      have h2 : δ ^ 2 < ‖(ξ : V) - v‖ ^ 2 := pow_lt_pow_left₀ h1 hδ.le two_ne_zero
      rw [norm_sub_sq_real, norm_bd, hv1] at h2
      have h3 := L.busemann_lower_far ξ (v := v) hc0 hc1 hy0.le hy1.le (by linarith)
      rw [hyv] at h3
      linarith
  have hind : Integrable (fun ξ : Boundary V => S.indicator (1 : Boundary V → ℝ) ξ) μ :=
    (integrable_const (1 : ℝ)).indicator hSm
  have hlow : Integrable (fun ξ : Boundary V => K + l / 2 - l * S.indicator 1 ξ) μ :=
    (integrable_const _).sub (hind.const_mul l)
  have hmono := integral_mono hlow (L.integrable_busemann μ hy) hpt
  rw [integral_sub (integrable_const _) (hind.const_mul l), integral_const, integral_const_mul,
    integral_indicator_one hSm, smul_eq_mul, ← hM] at hmono
  have hSle : μ.real S ≤ m.toReal := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono hm.ne_top (hb _)
  have hd : 0 < M / 2 - m.toReal := by linarith
  have hTd : T * (M / 2 - m.toReal) = C - K * M := by rw [hT, div_mul_cancel₀ _ hd.ne']
  have h5 : T * (M / 2 - m.toReal) ≤ l * (M / 2 - m.toReal) :=
    mul_le_mul_of_nonneg_right hlT hd.le
  have h6 : l * μ.real S ≤ l * m.toReal := mul_le_mul_of_nonneg_left hSle hl0
  have h7 : L.energy μ y = ∫ ξ, L.busemann ξ y ∂μ := rfl
  rw [h7]
  linarith

theorem exists_isBar {μ : Measure (Boundary V)} [IsFiniteMeasure μ] (hμ : SmallAtoms μ) :
    ∃ q, L.IsBar μ q := by
  obtain ⟨r, hr, h⟩ := L.energyProper μ inferInstance hμ (L.energy μ 0)
  have hr' : max r 0 < 1 := max_lt hr one_pos
  have hsub : closedBall (0 : V) (max r 0) ⊆ ball 0 1 := closedBall_subset_ball hr'
  obtain ⟨q, hq, hmin⟩ := (isCompact_closedBall (0 : V) (max r 0)).exists_isMinOn
    ⟨0, mem_closedBall_self (le_max_right _ _)⟩ ((L.continuousOn_energy μ).mono hsub)
  refine ⟨q, hsub hq, fun y hy => ?_⟩
  by_cases hy' : ‖y‖ ≤ max r 0
  · exact isMinOn_iff.1 hmin y (mem_closedBall_zero_iff.2 hy')
  · have h1 : r ≤ ‖y‖ := (le_max_left _ _).trans (not_le.1 hy').le
    exact (isMinOn_iff.1 hmin 0 (mem_closedBall_self (le_max_right _ _))).trans (h y hy h1)

end Lines

end QuaternionicCayleyMERigidity.Lib.Taut.Bary
