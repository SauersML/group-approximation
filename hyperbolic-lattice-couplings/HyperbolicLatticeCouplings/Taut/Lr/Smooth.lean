/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Kazhdan.Main
public import HyperbolicLatticeCouplings.Taut.Lr.Average

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Derivatives of averages on `Sp(n,1)`

Let `u` be a continuous function on `Sp(n,1)` with values in a Banach space. The averages of `u`
over test functions of the first column (`jet`) are differentiable along the one-parameter groups of
boosts, and the derivative is the average over the derivative of the test function
(`hasDerivAt_jet`). This is the computation of the file `Smear`, for a continuous function in place
of an orbit of a representation.

The integral over a fundamental domain of such a derivative of an invariant function is 0
(`setIntegral_deriv`). If `u` is equal to its average over a function of the norm of the first
entry, and all derivatives of the average vanish, then `u` is constant (`eq_of_jet_eq_zero`).
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped Quaternion Matrix

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

open Kazhdan

variable {n : ℕ} [MeasurableSpace (hypGroup ℍ[ℝ] n)] [BorelSpace (hypGroup ℍ[ℝ] n)]
  {μ : Measure (hypGroup ℍ[ℝ] n)} [μ.IsHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : hypGroup ℍ[ℝ] n → E}

/-! ### Averages over test functions -/

variable (μ) in
/-- The average of `u` at `g` over a test function of the first column. -/
def jet (hu : Continuous u) (g : hypGroup ℍ[ℝ] n) : Test n →ₗ[ℝ] E where
  toFun φ := conv μ (fn φ) u g
  map_add' φ ψ := by
    rw [conv, conv, conv, ← integral_add
      (integrable_conv (continuous_fn φ) (hasCompactSupport_fn φ) hu g)
      (integrable_conv (continuous_fn ψ) (hasCompactSupport_fn ψ) hu g)]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change (φ.1 (col k) + ψ.1 (col k)) • u (g * k) = _
    rw [add_smul]
    rfl
  map_smul' a φ := by
    rw [conv, conv, RingHom.id_apply, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change (a * φ.1 (col k)) • u (g * k) = _
    rw [mul_smul]
    rfl

theorem jet_apply (hu : Continuous u) (g : hypGroup ℍ[ℝ] n) (φ : Test n) :
    jet μ hu g φ = conv μ (fn φ) u g := rfl

theorem continuous_jet (hu : Continuous u) (φ : Test n) : Continuous fun g => jet μ hu g φ :=
  continuous_conv (continuous_fn φ) (hasCompactSupport_fn φ) hu

/-- The derivative of an average along the one-parameter group of a boost. -/
theorem hasDerivAt_jet (hu : Continuous u) {v : V ℍ[ℝ] n} (hv : ‖v‖ = 1) (g : hypGroup ℍ[ℝ] n)
    (φ : Test n) :
    HasDerivAt (fun t => jet μ hu (g * rot v hv t) φ) (jet μ hu g (der (mvV v) φ)) 0 := by
  have h1 : (fun t => jet μ hu (g * rot v hv t) φ) =
      fun t => ∫ k, φ.1 (flow v (-t) (col k)) • u (g * k) ∂μ := funext fun t => by
    rw [jet_apply, conv_mul]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change φ.1 (col ((rot v hv t)⁻¹ * k)) • u (g * k) = _
    rw [← rot_neg, col_rot_mul]
  have huc : Continuous fun k => u (g * k) := hu.comp (continuous_const_mul g)
  have hψ := continuous_fn (der (mvV v) φ)
  obtain ⟨M, hM⟩ := (hasCompactSupport_fn (der (mvV v) φ)).exists_bound_of_continuous hψ
  obtain ⟨R, hR⟩ := (mem_test.1 (der (mvV v) φ).2).2
  let K : Set (hypGroup ℍ[ℝ] n) := {k | ‖k.1.1 0 0‖ ≤ 2 * Real.cosh 1 * R}
  have hK : IsCompact K := isCompact_setOf_norm_entry_le _
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn huc.continuousOn
  have hsm : ∀ (ψ : Test n) (t : ℝ), Continuous fun k => ψ.1 (flow v (-t) (col k)) • u (g * k) :=
    fun ψ t => ((Test.contDiff ψ).continuous.comp
      ((continuous_flow v (-t)).comp continuous_col)).smul huc
  have h0 : ∀ ψ : Test n, (fun k => ψ.1 (flow v (-0) (col k)) • u (g * k)) =
      fun k => fn ψ k • u (g * k) := fun ψ => funext fun k => by
    rw [neg_zero, flow_zero]
    rfl
  have h7 : Integrable (fun k => φ.1 (flow v (-0) (col k)) • u (g * k)) μ := by
    rw [h0 φ]
    exact integrable_conv (continuous_fn φ) (hasCompactSupport_fn φ) hu g
  have h8 : ∀ k, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖(der (mvV v) φ).1 (flow v (-t) (col k)) • u (g * k)‖ ≤
        K.indicator (fun _ => M * C) k := fun k t ht => by
    have ht' : |t| ≤ 1 := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
      exact ht.le
    rw [← col_rot_mul hv, norm_smul]
    by_cases hk : k ∈ K
    · rw [Set.indicator_of_mem hk]
      exact mul_le_mul (hM _) (hC k hk) (norm_nonneg _) ((norm_nonneg _).trans (hM k))
    · have h4 := norm_col_le_of_rot hv ht' k
      have h5 : ¬‖col k 0‖ ≤ 2 * Real.cosh 1 * R := hk
      have h6 : 0 < 2 * Real.cosh 1 := by linarith [Real.cosh_pos 1]
      have h9 := hR _ (lt_of_mul_lt_mul_left ((not_le.1 h5).trans_le h4) h6.le)
      refine le_of_eq ?_
      rw [Set.indicator_of_notMem hk, h9, norm_zero, zero_mul]
  have h2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (F := fun t k => φ.1 (flow v (-t) (col k)) • u (g * k))
    (F' := fun t k => (der (mvV v) φ).1 (flow v (-t) (col k)) • u (g * k))
    (s := Metric.ball 0 1) (bound := K.indicator fun _ => M * C)
    (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun t => (hsm φ t).aestronglyMeasurable)
    h7 (hsm _ 0).aestronglyMeasurable (ae_of_all _ h8)
    ((integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const hK.measure_lt_top.ne))
    (ae_of_all _ fun k t _ => (hasDerivAt_flow_neg hv φ (col k) t).smul_const _)
  have h3 : HasDerivAt (fun t => ∫ k, φ.1 (flow v (-t) (col k)) • u (g * k) ∂μ)
      (∫ k, (der (mvV v) φ).1 (flow v (-0) (col k)) • u (g * k) ∂μ) 0 := h2.2
  rw [h0 (der (mvV v) φ)] at h3
  rw [h1]
  exact h3

/-- The derivative in a coordinate direction is the derivative along a boost. -/
theorem exists_op_eq (i : Fin n) (p : Fin 4) :
    ∃ (v : V ℍ[ℝ] n) (_ : ‖v‖ = 1), ∀ φ : Test n, op i (qu p) φ = der (mvV v) φ := by
  have h2 : qu p ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_qu]; exact one_ne_zero)
  obtain ⟨v, hv, h3⟩ := mv_eq_smul i h2
  exact ⟨v, hv, fun φ => by rw [op_apply, h3, norm_qu, one_smul]⟩

variable (μ) in
theorem integral_fn_op (i : Fin n) (y : ℍ[ℝ]) (φ : Test n) : ∫ g, fn (op i y φ) g ∂μ = 0 := by
  rcases eq_or_ne y 0 with rfl | hy
  · have h : ∀ g, fn (op i 0 φ) g = 0 := fun g => by
      rw [map_zero, LinearMap.zero_apply]
      rfl
    simp only [h, integral_zero]
  · obtain ⟨v, hv, h⟩ := mv_eq_smul i hy
    have h1 : ∀ g, fn (op i y φ) g = ‖y‖ * fn (der (mvV v) φ) g := fun g => by
      rw [op_apply, h, map_smul, LinearMap.smul_apply]
      rfl
    simp only [h1]
    rw [integral_const_mul, integral_fn_der μ hv, mul_zero]

/-- An affine map acts on averages over functions with integral 0 by its linear part. -/
theorem jet_affine [CompleteSpace E] (hu : Continuous u) {L : E ≃ₗᵢ[ℝ] E} {b : E}
    {g g' : hypGroup ℍ[ℝ] n} (h : ∀ k, u (g' * k) = L (u (g * k)) + b) {φ : Test n}
    (hφ : ∫ g, fn φ g ∂μ = 0) : jet μ hu g' φ = L (jet μ hu g φ) := by
  have h1 := conv_affine (μ := μ) (continuous_fn φ) (hasCompactSupport_fn φ) hu h
  rw [hφ, zero_smul, add_zero] at h1
  exact h1

/-! ### Derivatives along boosts -/

/-- The derivative at any time, from those at the time 0. -/
theorem hasDerivAt_along {v : V ℍ[ℝ] n} {hv : ‖v‖ = 1} {Θ Θ' : hypGroup ℍ[ℝ] n → E}
    (h : ∀ g, HasDerivAt (fun t => Θ (g * rot v hv t)) (Θ' g) 0) (g : hypGroup ℍ[ℝ] n) (s : ℝ) :
    HasDerivAt (fun t => Θ (g * rot v hv t)) (Θ' (g * rot v hv s)) s := by
  have h1 : HasDerivAt (fun t => Θ (g * rot v hv s * rot v hv t)) (Θ' (g * rot v hv s))
      (s - s) := by
    rw [sub_self]
    exact h _
  refine (h1.comp_sub_const s s).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  change Θ (g * rot v hv r) = Θ (g * rot v hv s * rot v hv (r - s))
  rw [mul_assoc, ← rot_add, add_sub_cancel]

/-- **The integral of a derivative of an invariant function over a fundamental domain is 0.** -/
theorem setIntegral_deriv {Γ : Subgroup (hypGroup ℍ[ℝ] n)} [Countable Γ] [μ.IsMulRightInvariant]
    (D : Domain μ Γ) (hD : IsCompact (closure D.carrier)) {v : V ℍ[ℝ] n} {hv : ‖v‖ = 1}
    {Θ Θ' : hypGroup ℍ[ℝ] n → ℝ} (hΘ : Continuous Θ)
    (hi : ∀ (γ : Γ) (g : hypGroup ℍ[ℝ] n), Θ (γ • g) = Θ g)
    (hd : ∀ g, HasDerivAt (fun t => Θ (g * rot v hv t)) (Θ' g) 0) {C : ℝ} (hC : ∀ g, ‖Θ' g‖ ≤ C) :
    IntegrableOn Θ' D.carrier μ ∧ ∫ g in D.carrier, Θ' g ∂μ = 0 := by
  have hc : ∀ x : hypGroup ℍ[ℝ] n, Continuous fun g => Θ (g * x) := fun x =>
    hΘ.comp (continuous_mul_const x)
  have hm : AEStronglyMeasurable (fun g => Θ' (g * rot v hv 0)) (μ.restrict D.carrier) :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ))
      (f := fun (t : ℝ) g => t⁻¹ • (Θ (g * rot v hv 0 * rot v hv (0 + t)) -
        Θ (g * rot v hv 0 * rot v hv 0)))
      (fun t => ((((hc _).comp (continuous_mul_const _)).sub
        ((hc _).comp (continuous_mul_const _))).const_smul t⁻¹).aestronglyMeasurable)
      (ae_of_all _ fun g => hasDerivAt_iff_tendsto_slope_zero.1 (hd (g * rot v hv 0)))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict D.carrier)
    (x₀ := (0 : ℝ)) (F := fun t g => Θ (g * rot v hv t)) (F' := fun t g => Θ' (g * rot v hv t))
    (s := Metric.ball 0 1) (bound := fun _ => C) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun t => (hc _).aestronglyMeasurable)
    (integrableOn_domain D hD (hc _)) hm (ae_of_all _ fun g t _ => hC _) (integrable_const C)
    (ae_of_all _ fun g t _ => hasDerivAt_along hd g t)
  simp only [rot_zero, mul_one, D.setIntegral_mul_right hi] at h
  exact ⟨h.1, h.2.unique (hasDerivAt_const (0 : ℝ) _)⟩

/-! ### Functions without derivatives -/

variable {b : ℝ → ℝ} (hb : IsProfile b)

/-- An average over a function of the norm of the first entry is invariant under the elements that
fix the centre. -/
theorem conv_base_mul (g : hypGroup ℍ[ℝ] n) {k : hypGroup ℍ[ℝ] n} (hk : k • (0 : Hyp ℍ[ℝ] n) = 0) :
    conv μ (fn (base hb)) u (g * k) = conv μ (fn (base hb)) u g := by
  have hk' : k⁻¹ • (0 : Hyp ℍ[ℝ] n) = 0 := by
    rw [inv_smul_eq_iff, hk]
  rw [conv_mul]
  congr 1
  funext x
  change b (‖col (k⁻¹ * x) 0‖ ^ 2) = b (‖col x 0‖ ^ 2)
  rw [norm_col_of_fix hk']

/-- **A function that is equal to its average and has no derivatives is constant.** -/
theorem eq_of_jet_eq_zero (hn : 1 ≤ n) (hu : Continuous u)
    (hP : ∀ g, conv μ (fn (base hb)) u g = u g)
    (h : ∀ g j r, jet μ hu g (op j (qu r) (base hb)) = 0) (g : hypGroup ℍ[ℝ] n) : u g = u 1 := by
  have h6 : ∀ g j y, jet μ hu g (op j y (base hb)) = 0 := fun g j y => by
    rw [eq_sum_qu y]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h, smul_zero,
      add_zero]
  obtain ⟨v, hv, t, k, hk, rfl⟩ := exists_rot_mul hn g
  have h7 : ∀ g, jet μ hu g (der (mvV v) (base hb)) = 0 := fun g => by
    rw [mvV, map_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_eq_zero fun j _ => h6 g j (v j)
  have h8 : ∀ s : ℝ, HasDerivAt (fun r => jet μ hu (1 * rot v hv r) (base hb)) 0 s := fun s => by
    have h9 := hasDerivAt_along (Θ := fun g => jet μ hu g (base hb))
      (fun g => hasDerivAt_jet (μ := μ) hu hv g (base hb)) 1 s
    rwa [h7] at h9
  have h9 := is_const_of_deriv_eq_zero (fun s => (h8 s).differentiableAt)
    (fun s => (h8 s).deriv) t 0
  simp only [rot_zero, mul_one, one_mul, jet_apply, hP] at h9
  rw [← hP (rot v hv t * k), conv_base_mul hb _ hk, hP, h9]

end HyperbolicLatticeCouplings.Lib.Taut.Lr
