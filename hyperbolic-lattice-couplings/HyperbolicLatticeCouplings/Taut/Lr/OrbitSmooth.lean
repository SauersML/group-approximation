/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Kazhdan.Orbit
public import HyperbolicLatticeCouplings.Taut.Lr.Average

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Derivatives of averages, for any group with an orbit map

Let `G` be a group with an orbit map `p` and one-parameter groups `r v` (`Kazhdan.Orbit.IsOrbit`),
and let `u` be a continuous function on `G` with values in a Banach space. The averages of `u` over
test functions of the orbit (`jet`) are differentiable along the one-parameter groups, and the
derivative is the average over the derivative of the test function (`hasDerivAt_jet`).

The integral over a fundamental domain of such a derivative of an invariant function is 0
(`setIntegral_deriv`). If `u` is equal to its average over a function of the size, and all
derivatives of the average vanish, then `u` is constant (`eq_of_jet_eq_zero`). The file `Smooth` has
the same for `Sp(n,1)`, in the coordinates of the first column.
-/

@[expose] public section

open Filter MeasureTheory Topology

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr.Nine

open Kazhdan.Orbit
open Kazhdan (Domain)

variable {W E G α : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {σ : W →L[ℝ] ℝ} {Y : E →ₗ[ℝ] W →L[ℝ] W} {p : G → W}
  {r : E → ℝ → G} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : G → F}

/-! ### Averages over test functions -/

/-- The average of `u` at `g` over a test function of the orbit. -/
def jet (hO : IsOrbit σ Y p r) (μ : Measure G) [μ.IsHaarMeasure] (hu : Continuous u) (g : G) :
    Test σ →ₗ[ℝ] F where
  toFun φ := conv μ (fn p φ) u g
  map_add' φ ψ := by
    rw [conv, conv, conv, ← integral_add
      (integrable_conv (hO.continuous_fn φ) (hO.hasCompactSupport_fn φ) hu g)
      (integrable_conv (hO.continuous_fn ψ) (hO.hasCompactSupport_fn ψ) hu g)]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change (φ.1 (p k) + ψ.1 (p k)) • u (g * k) = _
    rw [add_smul]
    rfl
  map_smul' a φ := by
    rw [conv, conv, RingHom.id_apply, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change (a * φ.1 (p k)) • u (g * k) = _
    rw [mul_smul]
    rfl

variable (hO : IsOrbit σ Y p r) {μ : Measure G} [μ.IsHaarMeasure]

theorem jet_apply (hu : Continuous u) (g : G) (φ : Test σ) :
    jet hO μ hu g φ = conv μ (fn p φ) u g := rfl

theorem continuous_jet (hu : Continuous u) (φ : Test σ) : Continuous fun g => jet hO μ hu g φ :=
  continuous_conv (hO.continuous_fn φ) (hO.hasCompactSupport_fn φ) hu

/-- The derivative of an average along a one-parameter group. -/
theorem hasDerivAt_jet (hu : Continuous u) (v : E) (g : G) (φ : Test σ) :
    HasDerivAt (fun t => jet hO μ hu (g * r v t) φ) (jet hO μ hu g (der σ (Y v) φ)) 0 := by
  have h1 : (fun t => jet hO μ hu (g * r v t) φ) =
      fun t => ∫ k, φ.1 (p (r v (-t) * k)) • u (g * k) ∂μ := funext fun t => by
    rw [jet_apply, conv_mul, ← hO.rot_neg]
    rfl
  have huc : Continuous fun k => u (g * k) := hu.comp (continuous_const_mul g)
  obtain ⟨M, hM⟩ := (hO.hasCompactSupport_fn (der σ (Y v) φ)).exists_bound_of_continuous
    (hO.continuous_fn (der σ (Y v) φ))
  obtain ⟨R, hR⟩ := (mem_test.1 (der σ (Y v) φ).2).2
  obtain ⟨K, hK, hKR⟩ : ∃ K : Set G, IsCompact K ∧
      ∀ t ∈ Metric.ball (0 : ℝ) 1, ∀ k, σ (p (r v (-t) * k)) ≤ R → k ∈ K := by
    refine ⟨(fun x : ℝ × G => r v x.1 * x.2) '' (Metric.closedBall 0 1 ×ˢ {k | σ (p k) ≤ R}),
      ((isCompact_closedBall _ _).prod (hO.isCompact_le R)).image
        (((hO.continuous_rot v).comp continuous_fst).mul continuous_snd), fun t ht k hk => ?_⟩
    refine ⟨(t, r v (-t) * k), ⟨Metric.ball_subset_closedBall ht, hk⟩, ?_⟩
    change r v t * (r v (-t) * k) = k
    rw [hO.rot_neg, mul_inv_cancel_left]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn huc.continuousOn
  have hsm : ∀ (ψ : Test σ) (t : ℝ), Continuous fun k => ψ.1 (p (r v (-t) * k)) • u (g * k) :=
    fun ψ t => ((hO.continuous_fn ψ).comp (continuous_const.mul continuous_id)).smul huc
  have h0 : ∀ ψ : Test σ, (fun k => ψ.1 (p (r v (-0) * k)) • u (g * k)) =
      fun k => fn p ψ k • u (g * k) := fun ψ => funext fun k => by
    rw [neg_zero, hO.rot_zero, one_mul]
    rfl
  have h7 : Integrable (fun k => φ.1 (p (r v (-0) * k)) • u (g * k)) μ := by
    rw [h0 φ]
    exact integrable_conv (hO.continuous_fn φ) (hO.hasCompactSupport_fn φ) hu g
  have h8 : ∀ k, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖(der σ (Y v) φ).1 (p (r v (-t) * k)) • u (g * k)‖ ≤
        K.indicator (fun _ => M * C) k := fun k t ht => by
    rw [norm_smul]
    by_cases hk : k ∈ K
    · rw [Set.indicator_of_mem hk]
      exact mul_le_mul (hM (r v (-t) * k)) (hC k hk) (norm_nonneg _)
        ((norm_nonneg _).trans (hM k))
    · have h9 := hR _ (not_le.1 fun h => hk (hKR t ht k h))
      refine le_of_eq ?_
      rw [Set.indicator_of_notMem hk, h9, norm_zero, zero_mul]
  have h2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (F := fun t k => φ.1 (p (r v (-t) * k)) • u (g * k))
    (F' := fun t k => (der σ (Y v) φ).1 (p (r v (-t) * k)) • u (g * k))
    (s := Metric.ball 0 1) (bound := K.indicator fun _ => M * C)
    (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun t => (hsm φ t).aestronglyMeasurable)
    h7 (hsm _ 0).aestronglyMeasurable (ae_of_all _ h8)
    ((integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const hK.measure_lt_top.ne))
    (ae_of_all _ fun k t _ => (hO.hasDerivAt_neg_rot v φ k t).smul_const _)
  have h3 : HasDerivAt (fun t => ∫ k, φ.1 (p (r v (-t) * k)) • u (g * k) ∂μ)
      (∫ k, (der σ (Y v) φ).1 (p (r v (-0) * k)) • u (g * k) ∂μ) 0 := h2.2
  rw [h0 (der σ (Y v) φ)] at h3
  rw [h1]
  exact h3

/-- An affine map acts on averages over functions with integral 0 by its linear part. -/
theorem jet_affine [CompleteSpace F] (hu : Continuous u) {L : F ≃ₗᵢ[ℝ] F} {b : F} {g g' : G}
    (h : ∀ k, u (g' * k) = L (u (g * k)) + b) {φ : Test σ} (hφ : ∫ g, fn p φ g ∂μ = 0) :
    jet hO μ hu g' φ = L (jet hO μ hu g φ) := by
  have h1 := conv_affine (μ := μ) (hO.continuous_fn φ) (hO.hasCompactSupport_fn φ) hu h
  rw [hφ, zero_smul, add_zero] at h1
  exact h1

/-! ### Derivatives along the one-parameter groups -/

include hO in
/-- The derivative at any time, from those at the time 0. -/
theorem hasDerivAt_along {v : E} {Θ Θ' : G → F}
    (h : ∀ g, HasDerivAt (fun t => Θ (g * r v t)) (Θ' g) 0) (g : G) (s : ℝ) :
    HasDerivAt (fun t => Θ (g * r v t)) (Θ' (g * r v s)) s := by
  have h1 : HasDerivAt (fun t => Θ (g * r v s * r v t)) (Θ' (g * r v s)) (s - s) := by
    rw [sub_self]
    exact h _
  refine (h1.comp_sub_const s s).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change Θ (g * r v t) = Θ (g * r v s * r v (t - s))
  rw [mul_assoc, ← hO.rot_add, add_sub_cancel]

include hO in
/-- **The integral of a derivative of an invariant function over a fundamental domain is 0.** -/
theorem setIntegral_deriv {Γ : Subgroup G} [Countable Γ] [μ.IsMulRightInvariant] (D : Domain μ Γ)
    (hD : IsCompact (closure D.carrier)) {v : E} {Θ Θ' : G → ℝ} (hΘ : Continuous Θ)
    (hi : ∀ (γ : Γ) (g : G), Θ (γ • g) = Θ g)
    (hd : ∀ g, HasDerivAt (fun t => Θ (g * r v t)) (Θ' g) 0) {C : ℝ} (hC : ∀ g, ‖Θ' g‖ ≤ C) :
    IntegrableOn Θ' D.carrier μ ∧ ∫ g in D.carrier, Θ' g ∂μ = 0 := by
  have hc : ∀ x : G, Continuous fun g => Θ (g * x) := fun x => hΘ.comp (continuous_mul_const x)
  have hm : AEStronglyMeasurable (fun g => Θ' (g * r v 0)) (μ.restrict D.carrier) :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ))
      (f := fun (t : ℝ) g => t⁻¹ • (Θ (g * r v 0 * r v (0 + t)) - Θ (g * r v 0 * r v 0)))
      (fun t => ((((hc _).comp (continuous_mul_const _)).sub
        ((hc _).comp (continuous_mul_const _))).const_smul t⁻¹).aestronglyMeasurable)
      (ae_of_all _ fun g => hasDerivAt_iff_tendsto_slope_zero.1 (hd (g * r v 0)))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict D.carrier)
    (x₀ := (0 : ℝ)) (F := fun t g => Θ (g * r v t)) (F' := fun t g => Θ' (g * r v t))
    (s := Metric.ball 0 1) (bound := fun _ => C) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun t => (hc _).aestronglyMeasurable)
    (integrableOn_domain D hD (hc _)) hm (ae_of_all _ fun g t _ => hC _) (integrable_const C)
    (ae_of_all _ fun g t _ => hasDerivAt_along hO hd g t)
  simp only [hO.rot_zero, mul_one, D.setIntegral_mul_right hi] at h
  exact ⟨h.1, h.2.unique (hasDerivAt_const (0 : ℝ) _)⟩

/-! ### Functions without derivatives -/

variable {b : ℝ → ℝ} (hb : IsProfile b)

/-- An average over a function of the size is invariant under the elements that do not change the
size. -/
theorem conv_base_mul (g : G) {k : G} (hk : ∀ x, σ (p (k * x)) = σ (p x)) :
    conv μ (fn p (base σ hb)) u (g * k) = conv μ (fn p (base σ hb)) u g := by
  rw [conv_mul]
  congr 1
  funext x
  change b (σ (p (k⁻¹ * x))) = b (σ (p x))
  rw [← hk (k⁻¹ * x), mul_inv_cancel_left]

/-- **A function that is equal to its average and has no derivatives is constant.** -/
theorem eq_of_jet_eq_zero [Fintype α] (e : OrthonormalBasis α ℝ E) (hu : Continuous u)
    (hP : ∀ g, conv μ (fn p (base σ hb)) u g = u g)
    (h : ∀ g a, jet hO μ hu g (der σ (Y (e a)) (base σ hb)) = 0) (g : G) : u g = u 1 := by
  obtain ⟨v, t, k, rfl, hk⟩ := hO.polar g
  have h7 : ∀ g, jet hO μ hu g (der σ (Y v) (base σ hb)) = 0 := fun g => by
    rw [← e.sum_repr' v, map_sum, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, h, smul_zero]
  have h8 : ∀ s : ℝ, HasDerivAt (fun t => jet hO μ hu (1 * r v t) (base σ hb)) 0 s := fun s => by
    have h9 := hasDerivAt_along hO (Θ := fun g => jet hO μ hu g (base σ hb))
      (fun g => hasDerivAt_jet hO (μ := μ) hu v g (base σ hb)) 1 s
    rwa [h7] at h9
  have h9 := is_const_of_deriv_eq_zero (fun s => (h8 s).differentiableAt)
    (fun s => (h8 s).deriv) t 0
  simp only [hO.rot_zero, mul_one, one_mul, jet_apply, hP] at h9
  rw [← hP (r v t * k), conv_base_mul hb _ hk, hP, h9]

/-! ### A profile that is positive on a compact set -/

include hO in
variable (μ) in
/-- There is a profile with values at least 0 and with integral 1 over the group that is positive on
a given compact set. -/
theorem exists_profile_pos {K : Set G} (hK : IsCompact K) :
    ∃ (b : ℝ → ℝ) (hb : IsProfile b), (∀ g, 0 ≤ fn p (base σ hb) g) ∧
      ∫ g, fn p (base σ hb) g ∂μ = 1 ∧ ∀ g ∈ K, 0 < fn p (base σ hb) g := by
  have hc : Continuous fun g : G => σ (p g) := σ.continuous.comp hO.continuous_orbit
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have hR1 := le_abs_self R
  have hR2 := le_abs_self (σ (p 1))
  have hR3 := abs_nonneg R
  have hR4 := abs_nonneg (σ (p 1))
  obtain ⟨B, hB⟩ : ∃ B, B = |R| + |σ (p 1)| + 1 := ⟨_, rfl⟩
  let b₀ : ℝ → ℝ := fun s => Real.smoothTransition (B - s)
  have hb₀ : IsProfile b₀ :=
    ⟨Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id), B, fun s hs =>
      Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  have h0 : ∀ g, 0 ≤ fn p (base σ hb₀) g := fun g => Real.smoothTransition.nonneg _
  have h1 : fn p (base σ hb₀) 1 ≠ 0 := by
    change Real.smoothTransition (B - σ (p 1)) ≠ 0
    exact (Real.smoothTransition.pos_of_pos (by linarith)).ne'
  have h2 : ∀ g ∈ K, 0 < fn p (base σ hb₀) g := fun g hg =>
    Real.smoothTransition.pos_of_pos (by
      have h := (le_abs_self _).trans (hR g hg)
      linarith)
  have h3 : 0 < ∫ g, fn p (base σ hb₀) g ∂μ :=
    (hO.continuous_fn _).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hO.hasCompactSupport_fn _) h0 h1
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ g, fn p (base σ hb₀) g ∂μ := ⟨_, rfl⟩
  rw [← hI] at h3
  have hb : IsProfile fun s => I⁻¹ * b₀ s :=
    ⟨contDiff_const.mul hb₀.smooth, B, fun s hs => by
      change I⁻¹ * Real.smoothTransition (B - s) = 0
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]⟩
  refine ⟨_, hb, fun g => mul_nonneg (inv_nonneg.2 h3.le) (h0 g), ?_, fun g hg =>
    mul_pos (inv_pos.2 h3) (h2 g hg)⟩
  change ∫ g, I⁻¹ * fn p (base σ hb₀) g ∂μ = 1
  rw [integral_const_mul, ← hI, inv_mul_cancel₀ h3.ne']

include hO in
variable (μ) in
theorem integral_fn_lap [Fintype α] (e : OrthonormalBasis α ℝ E) (φ : Test σ) :
    ∫ g, fn p (lap σ Y e φ) g ∂μ = 0 := by
  have h1 : ∀ g, fn p (lap σ Y e φ) g = ∑ a, fn p (der σ (Y (e a)) (der σ (Y (e a)) φ)) g :=
    fun g => lap_apply Y e φ (p g)
  simp only [h1]
  rw [integral_finsetSum _ fun a _ =>
    (hO.continuous_fn _).integrable_of_hasCompactSupport (hO.hasCompactSupport_fn _)]
  exact Finset.sum_eq_zero fun a _ => hO.integral_fn_der μ _ _

end HyperbolicLatticeCouplings.Lib.Taut.Lr.Nine
