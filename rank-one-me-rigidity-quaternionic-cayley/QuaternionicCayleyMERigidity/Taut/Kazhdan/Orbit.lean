/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Kazhdan.OrbitField
public import QuaternionicCayleyMERigidity.Taut.Kazhdan.Unitary
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.OpenPos

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# From a gap to a fixed vector, for any group with an orbit map

Let `G` be a unimodular group with a map `p` to a normed space, the coordinates of the orbit of a
point, and with one-parameter groups `r u` that act on the orbit by linear vector fields `Y u`
(`IsOrbit`). The size `σ (p g)` is that of the distance by which `g` moves the point.

If the operators `der (Y u)` have a gap on the functions `b (σ c)`, then `G` has property (T) in the
following form (`exists_fixed`). There are a compact set `K` and a constant `C` such that a vector
that is moved by at most `s` by the elements of `K` has a fixed vector at distance at most `C s`.

Let `B` be the average over a function `β` of the size, with integral 1, and let `S` be the average
over the Laplacian of `β`. Both are self-adjoint. By the gap, `B v` has a small inner product with
the range of `S`, compared to the norm there. So its part in the closure of the range is small. The
rest `f₂` is killed by `S`, and then all derivatives of `B f₂` are 0. So `B f₂` is fixed, and it is
close to `v`.
-/

@[expose] public section

open MeasureTheory Topology
open scoped ContDiff

noncomputable section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan.Orbit

universe w

variable {W E G α : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G] [TopologicalSpace G]

/-- The coordinates `p` of an orbit of the group `G`, with one-parameter groups `r u` whose vector
fields on the orbit are the linear maps `Y u`. -/
structure IsOrbit (σ : W →L[ℝ] ℝ) (Y : E →ₗ[ℝ] W →L[ℝ] W) (p : G → W) (r : E → ℝ → G) : Prop where
  continuous_orbit : Continuous p
  isCompact_le : ∀ R : ℝ, IsCompact {g | σ (p g) ≤ R}
  size_inv : ∀ g, σ (p g⁻¹) = σ (p g)
  continuous_rot : ∀ u, Continuous (r u)
  rot_add : ∀ u s t, r u (s + t) = r u s * r u t
  hasDerivAt_rot : ∀ u t g, HasDerivAt (fun s => p (r u s * g)) (Y u (p (r u t * g))) t
  polar : ∀ g, ∃ u t k, g = r u t * k ∧ ∀ h, σ (p (k * h)) = σ (p h)

/-- A test function, as a function on the group. -/
def fn {σ : W →L[ℝ] ℝ} (p : G → W) (φ : Test σ) (g : G) : ℝ := φ.1 (p g)

namespace IsOrbit

variable {σ : W →L[ℝ] ℝ} {Y : E →ₗ[ℝ] W →L[ℝ] W} {p : G → W} {r : E → ℝ → G}
  (hO : IsOrbit σ Y p r)

include hO

theorem rot_zero (u : E) : r u 0 = 1 := by
  have h := hO.rot_add u 0 0
  rw [add_zero] at h
  exact mul_eq_left.1 h.symm

theorem rot_neg (u : E) (t : ℝ) : r u (-t) = (r u t)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← hO.rot_add, neg_add_cancel, hO.rot_zero]

theorem continuous_fn (φ : Test σ) : Continuous (fn p φ) :=
  (Test.contDiff φ).continuous.comp hO.continuous_orbit

theorem hasCompactSupport_fn [T2Space G] (φ : Test σ) : HasCompactSupport (fn p φ) := by
  obtain ⟨R, hR⟩ := (mem_test.1 φ.2).2
  refine HasCompactSupport.intro (hO.isCompact_le R) fun g hg => hR _ ?_
  have hg' : ¬σ (p g) ≤ R := hg
  exact not_le.1 hg'

/-- The derivative of a test function along a one-parameter group, run backwards. -/
theorem hasDerivAt_neg_rot (u : E) (φ : Test σ) (g : G) (t : ℝ) :
    HasDerivAt (fun s => φ.1 (p (r u (-s) * g))) ((der σ (Y u) φ).1 (p (r u (-t) * g))) t := by
  have h1 : HasDerivAt (fun s => p (r u (-s) * g)) (-(Y u (p (r u (-t) * g)))) t := by
    have h2 := HasDerivAt.scomp (h := fun s : ℝ => -s) t (hO.hasDerivAt_rot u (-t) g)
      (hasDerivAt_neg t)
    rw [neg_smul, one_smul] at h2
    exact h2
  have h3 := HasFDerivAt.comp_hasDerivAt (f := fun s => p (r u (-s) * g)) t
    (Test.differentiableAt φ (p (r u (-t) * g))).hasFDerivAt h1
  rw [map_neg] at h3
  exact h3

/-! ### Averages over test functions -/

variable [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ρ : G →* (H ≃ₗᵢ[ℝ] H)} (hρ : ∀ v, Continuous fun g => ρ g v)

/-- The average of a vector over a test function. -/
def smear (v : H) : Test σ →ₗ[ℝ] H where
  toFun φ := avg μ ρ (fn p φ) v
  map_add' φ ψ := by
    rw [avg, avg, avg, ← integral_add
      (integrable_avg hρ (hO.continuous_fn φ) (hO.hasCompactSupport_fn φ) v)
      (integrable_avg hρ (hO.continuous_fn ψ) (hO.hasCompactSupport_fn ψ) v)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change (φ.1 (p g) + ψ.1 (p g)) • ρ g v = _
    rw [add_smul]
    rfl
  map_smul' a φ := by
    rw [avg, avg, RingHom.id_apply, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change (a * φ.1 (p g)) • ρ g v = _
    rw [mul_smul]
    rfl

theorem smear_apply (v : H) (φ : Test σ) : hO.smear μ hρ v φ = avg μ ρ (fn p φ) v := rfl

/-- The derivative of an average along a one-parameter group. -/
theorem hasDerivAt_smear (u : E) (v : H) (φ : Test σ) :
    HasDerivAt (fun t => ρ (r u t) (hO.smear μ hρ v φ)) (hO.smear μ hρ v (der σ (Y u) φ)) 0 := by
  have h1 : (fun t => ρ (r u t) (hO.smear μ hρ v φ)) =
      fun t => ∫ g, φ.1 (p (r u (-t) * g)) • ρ g v ∂μ := funext fun t => by
    rw [smear_apply, map_avg, ← hO.rot_neg]
    rfl
  obtain ⟨M, hM⟩ := (hO.hasCompactSupport_fn (der σ (Y u) φ)).exists_bound_of_continuous
    (hO.continuous_fn (der σ (Y u) φ))
  obtain ⟨R, hR⟩ := (mem_test.1 (der σ (Y u) φ).2).2
  obtain ⟨K, hK, hKR⟩ : ∃ K : Set G, IsCompact K ∧
      ∀ t ∈ Metric.ball (0 : ℝ) 1, ∀ g, σ (p (r u (-t) * g)) ≤ R → g ∈ K := by
    refine ⟨(fun x : ℝ × G => r u x.1 * x.2) '' (Metric.closedBall 0 1 ×ˢ {g | σ (p g) ≤ R}),
      ((isCompact_closedBall _ _).prod (hO.isCompact_le R)).image
        (((hO.continuous_rot u).comp continuous_fst).mul continuous_snd), fun t ht g hg => ?_⟩
    refine ⟨(t, r u (-t) * g), ⟨Metric.ball_subset_closedBall ht, hg⟩, ?_⟩
    change r u t * (r u (-t) * g) = g
    rw [hO.rot_neg, mul_inv_cancel_left]
  have hsm : ∀ (ψ : Test σ) (t : ℝ), Continuous fun g => ψ.1 (p (r u (-t) * g)) • ρ g v :=
    fun ψ t => ((hO.continuous_fn ψ).comp (continuous_const.mul continuous_id)).smul (hρ v)
  have h0 : ∀ ψ : Test σ, (fun g => ψ.1 (p (r u (-0) * g)) • ρ g v) =
      fun g => fn p ψ g • ρ g v := fun ψ => funext fun g => by
    rw [neg_zero, hO.rot_zero, one_mul]
    rfl
  have h7 : Integrable (fun g => φ.1 (p (r u (-0) * g)) • ρ g v) μ := by
    rw [h0 φ]
    exact integrable_avg hρ (hO.continuous_fn φ) (hO.hasCompactSupport_fn φ) v
  have h8 : ∀ g, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖(der σ (Y u) φ).1 (p (r u (-t) * g)) • ρ g v‖ ≤
        K.indicator (fun _ => M * ‖v‖) g := fun g t ht => by
    rw [norm_smul, LinearIsometryEquiv.norm_map]
    by_cases hg : g ∈ K
    · rw [Set.indicator_of_mem hg]
      exact mul_le_mul_of_nonneg_right (hM (r u (-t) * g)) (norm_nonneg v)
    · have h9 := hR _ (not_le.1 fun h => hg (hKR t ht g h))
      refine le_of_eq ?_
      rw [Set.indicator_of_notMem hg, h9, norm_zero, zero_mul]
  have h2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (F := fun t g => φ.1 (p (r u (-t) * g)) • ρ g v)
    (F' := fun t g => (der σ (Y u) φ).1 (p (r u (-t) * g)) • ρ g v)
    (s := Metric.ball 0 1) (bound := K.indicator fun _ => M * ‖v‖)
    (Metric.ball_mem_nhds _ one_pos)
    (Filter.Eventually.of_forall fun t => (hsm φ t).aestronglyMeasurable)
    h7 (hsm _ 0).aestronglyMeasurable (Filter.Eventually.of_forall h8)
    ((integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const hK.measure_lt_top.ne))
    (Filter.Eventually.of_forall fun g t _ => (hO.hasDerivAt_neg_rot u φ g t).smul_const _)
  have h3 : HasDerivAt (fun t => ∫ g, φ.1 (p (r u (-t) * g)) • ρ g v ∂μ)
      (∫ g, (der σ (Y u) φ).1 (p (r u (-0) * g)) • ρ g v ∂μ) 0 := h2.2
  rw [h0 (der σ (Y u) φ)] at h3
  rw [h1]
  exact h3

/-- The derivatives are skew for the inner products of averages. -/
theorem smear_skew (v w : H) (u : E) (φ ψ : Test σ) :
    inner ℝ (hO.smear μ hρ v (der σ (Y u) φ)) (hO.smear μ hρ w ψ) =
      -inner ℝ (hO.smear μ hρ v φ) (hO.smear μ hρ w (der σ (Y u) ψ)) := by
  have h1 := HasDerivAt.inner ℝ (hO.hasDerivAt_smear μ hρ u v φ) (hO.hasDerivAt_smear μ hρ u w ψ)
  simp only [LinearIsometryEquiv.inner_map_map, hO.rot_zero, map_one, LinearIsometryEquiv.coe_one,
    id_eq] at h1
  have h2 := h1.unique (hasDerivAt_const (0 : ℝ) _)
  linarith

/-- The integral of a derivative is 0. -/
theorem integral_fn_der (u : E) (φ : Test σ) : ∫ g, fn p (der σ (Y u) φ) g ∂μ = 0 := by
  have hone : ∀ v : ℝ, Continuous fun g => (1 : G →* (ℝ ≃ₗᵢ[ℝ] ℝ)) g v := fun v => by
    simp only [MonoidHom.one_apply, LinearIsometryEquiv.coe_one, id_eq]
    exact continuous_const
  have h1 : HasDerivAt (fun _ : ℝ => hO.smear μ hone 1 φ) (hO.smear μ hone 1 (der σ (Y u) φ)) 0 :=
    hO.hasDerivAt_smear μ hone u 1 φ
  have h2 := h1.unique (hasDerivAt_const (0 : ℝ) _)
  rw [smear_apply, avg] at h2
  simpa using h2

/-- A vector whose derivative along a one-parameter group is 0 is fixed by it. -/
theorem rot_smear (u : E) (v : H) (φ : Test σ) (h : hO.smear μ hρ v (der σ (Y u) φ) = 0) (t : ℝ) :
    ρ (r u t) (hO.smear μ hρ v φ) = hO.smear μ hρ v φ := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun t => ρ (r u t) (hO.smear μ hρ v φ)) 0 s := fun s => by
    have h2 := hO.hasDerivAt_smear μ hρ u v φ
    rw [h] at h2
    have h3 : HasDerivAt (fun t => ρ (r u t) (hO.smear μ hρ v φ)) 0 (s - s) := by
      rwa [sub_self]
    have h4 := (h3.comp_sub_const s s)
    have h5 := HasFDerivAt.comp_hasDerivAt
      (f := fun t => ρ (r u (t - s)) (hO.smear μ hρ v φ)) s
      ((ρ (r u s)).toContinuousLinearEquiv : H →L[ℝ] H).hasFDerivAt h4
    rw [map_zero] at h5
    refine h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    change ρ (r u t) (hO.smear μ hρ v φ) =
      (ρ (r u s) * ρ (r u (t - s))) (hO.smear μ hρ v φ)
    rw [← map_mul, ← hO.rot_add, add_sub_cancel]
  have h6 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
    (fun s => (h1 s).deriv) t 0
  simp only [hO.rot_zero, map_one] at h6
  exact h6

/-! ### The profile -/

/-- There is a profile with values at least 0 whose integral over the group is 1. -/
theorem exists_profile : ∃ (b : ℝ → ℝ) (hb : IsProfile b), (∀ s, 0 ≤ b s) ∧
    ∫ g, fn p (base σ hb) g ∂μ = 1 := by
  let b₀ : ℝ → ℝ := fun s => Real.smoothTransition (σ (p 1) + 1 - s)
  have hb₀ : IsProfile b₀ :=
    ⟨Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id), σ (p 1) + 1,
      fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  have h0 : ∀ g, 0 ≤ fn p (base σ hb₀) g := fun g => Real.smoothTransition.nonneg _
  have h1 : fn p (base σ hb₀) 1 ≠ 0 := by
    change Real.smoothTransition (σ (p 1) + 1 - σ (p 1)) ≠ 0
    exact (Real.smoothTransition.pos_of_pos (by linarith)).ne'
  have h3 : 0 < ∫ g, fn p (base σ hb₀) g ∂μ :=
    (hO.continuous_fn _).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hO.hasCompactSupport_fn _) h0 h1
  set I := ∫ g, fn p (base σ hb₀) g ∂μ with hI
  have hb : IsProfile fun s => I⁻¹ * b₀ s :=
    ⟨contDiff_const.mul hb₀.smooth, σ (p 1) + 1, fun s hs => by
      change I⁻¹ * Real.smoothTransition (σ (p 1) + 1 - s) = 0
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]⟩
  refine ⟨_, hb, fun s => mul_nonneg (inv_nonneg.2 h3.le) (Real.smoothTransition.nonneg _), ?_⟩
  change ∫ g, I⁻¹ * fn p (base σ hb₀) g ∂μ = 1
  rw [integral_const_mul, ← hI, inv_mul_cancel₀ h3.ne']

/-! ### The energy -/

variable [Fintype α] (e : OrthonormalBasis α ℝ E) {b : ℝ → ℝ} (hb : IsProfile b)

/-- The sum of the squares of the first derivatives of the average over `β`. -/
def energy (v : H) : ℝ := ∑ a, ‖hO.smear μ hρ v (der σ (Y (e a)) (base σ hb))‖ ^ 2

theorem inner_lap (v w : H) :
    inner ℝ (hO.smear μ hρ v (base σ hb)) (hO.smear μ hρ w (lap σ Y e (base σ hb))) =
      -∑ a, inner ℝ (hO.smear μ hρ v (der σ (Y (e a)) (base σ hb)))
        (hO.smear μ hρ w (der σ (Y (e a)) (base σ hb))) := by
  rw [lap, map_sum, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hO.smear_skew, neg_neg]

theorem abs_inner_lap_le (v w : H)
    (hw : hO.energy μ hρ e hb w ≤ ‖hO.smear μ hρ w (lap σ Y e (base σ hb))‖ ^ 2) :
    |inner ℝ (hO.smear μ hρ v (base σ hb)) (hO.smear μ hρ w (lap σ Y e (base σ hb)))| ≤
      √(hO.energy μ hρ e hb v) * ‖hO.smear μ hρ w (lap σ Y e (base σ hb))‖ := by
  rw [hO.inner_lap, abs_neg]
  calc |∑ a, inner ℝ (hO.smear μ hρ v (der σ (Y (e a)) (base σ hb)))
        (hO.smear μ hρ w (der σ (Y (e a)) (base σ hb)))|
      ≤ ∑ a, ‖hO.smear μ hρ v (der σ (Y (e a)) (base σ hb))‖ *
        ‖hO.smear μ hρ w (der σ (Y (e a)) (base σ hb))‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ => abs_real_inner_le_norm _ _)
    _ ≤ √(hO.energy μ hρ e hb v) * √(hO.energy μ hρ e hb w) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(hO.energy μ hρ e hb v) * ‖hO.smear μ hρ w (lap σ Y e (base σ hb))‖ :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨norm_nonneg _, hw⟩) (Real.sqrt_nonneg _)

/-- If the average over the Laplacian of `β` kills `v`, the average of `v` over `β` is fixed. -/
theorem fixed_of_lap (v : H) (h : hO.smear μ hρ v (lap σ Y e (base σ hb)) = 0) (g : G) :
    ρ g (hO.smear μ hρ v (base σ hb)) = hO.smear μ hρ v (base σ hb) := by
  have h1 : ∑ a, ‖hO.smear μ hρ v (der σ (Y (e a)) (base σ hb))‖ ^ 2 = 0 := by
    have h2 := hO.inner_lap μ hρ e hb v v
    rw [h, inner_zero_right] at h2
    simp only [real_inner_self_eq_norm_sq] at h2
    exact neg_eq_zero.1 h2.symm
  have h3 : ∀ a, hO.smear μ hρ v (der σ (Y (e a)) (base σ hb)) = 0 := fun a => by
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 h1 a (Finset.mem_univ a)
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h4)
  obtain ⟨u, t, k, rfl, hk⟩ := hO.polar g
  have h6 : hO.smear μ hρ v (der σ (Y u) (base σ hb)) = 0 := by
    rw [← e.sum_repr' u, map_sum, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, h3, smul_zero]
  have hk' : ∀ x, σ (p (k⁻¹ * x)) = σ (p x) := fun x => by
    rw [← hk (k⁻¹ * x), mul_inv_cancel_left]
  have h8 : ρ k (hO.smear μ hρ v (base σ hb)) = hO.smear μ hρ v (base σ hb) := by
    rw [smear_apply, map_avg]
    congr 1
    funext x
    change b (σ (p (k⁻¹ * x))) = b (σ (p x))
    rw [hk']
  rw [map_mul]
  change ρ (r u t) (ρ k _) = _
  rw [h8, hO.rot_smear μ hρ u v (base σ hb) h6]

end IsOrbit

/-! ### The fixed vector -/

/-- **Property (T) from a gap.** Let `G` be a unimodular group with an orbit map, for which the
Laplacian of a function of the size takes equal values at `g` and `g⁻¹`, and suppose that the
operators `der (Y u)` have a gap. There are a compact set `K` and a constant `C` such that for every
strongly continuous representation by isometries of a real Hilbert space, a vector that is moved by
at most `s` by the elements of `K` has a fixed vector at distance at most `C s`. -/
theorem exists_fixed [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    [Fintype α] (e : OrthonormalBasis α ℝ E) {σ : W →L[ℝ] ℝ} {Y : E →ₗ[ℝ] W →L[ℝ] W} {p : G → W}
    {r : E → ℝ → G} (hO : IsOrbit σ Y p r)
    (hlap : ∀ {b : ℝ → ℝ} (hb : IsProfile b) (g : G),
      (lap σ Y e (base σ hb)).1 (p g⁻¹) = (lap σ Y e (base σ hb)).1 (p g))
    (hgap : ∀ {b : ℝ → ℝ} (hb : IsProfile b) {H : Type w} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] (T : Test σ →ₗ[ℝ] H),
      (∀ u φ ψ, inner ℝ (T (der σ (Y u) φ)) (T ψ) = -inner ℝ (T φ) (T (der σ (Y u) ψ))) →
        ∑ a, ‖T (der σ (Y (e a)) (base σ hb))‖ ^ 2 ≤ ‖T (lap σ Y e (base σ hb))‖ ^ 2) :
    ∃ (K : Set G) (C : ℝ), IsCompact K ∧ 0 ≤ C ∧
      ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (ρ : G →* (H ≃ₗᵢ[ℝ] H)) (_ : ∀ v, Continuous fun g => ρ g v) (v : H) (s : ℝ),
        0 ≤ s → (∀ g ∈ K, ‖ρ g v - v‖ ≤ s) → ∃ u : H, ‖u - v‖ ≤ C * s ∧ ∀ g, ρ g u = u := by
  obtain ⟨b, hb, hb0, hbI⟩ := hO.exists_profile μ
  obtain ⟨R, hR⟩ := (mem_test.1 (base σ hb).2).2
  set N : ℝ := ∑ a, (∫ g, |fn p (der σ (Y (e a)) (base σ hb)) g| ∂μ) ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC := Real.sqrt_nonneg N
  refine ⟨{g | σ (p g) ≤ R}, √N + 2, hO.isCompact_le R, by linarith, ?_⟩
  intro H _ _ _ ρ hρ v ε hε0 hsmall
  -- the support of the functions lies in the compact set
  have hs : ∀ φ : Test σ, (∀ c, R < σ c → φ.1 c = 0) → ∀ g, fn p φ g ≠ 0 → ‖ρ g v - v‖ ≤ ε :=
    fun φ hφ g hg => hsmall g (by
      by_contra h
      have h' : ¬σ (p g) ≤ R := h
      exact hg (hφ _ (not_le.1 h')))
  have habs : ∫ g, |fn p (base σ hb) g| ∂μ = 1 := by
    rw [← hbI]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => abs_of_nonneg (hb0 _))
  -- the average `B` over `β`
  let B : H →L[ℝ] H :=
    avgL μ ρ hρ (hO.continuous_fn (base σ hb)) (hO.hasCompactSupport_fn (base σ hb))
  have hB : ∀ x, ‖B x‖ ≤ ‖x‖ := fun x => by
    have h1 := norm_avg_le (μ := μ) (ρ := ρ) (hO.continuous_fn (base σ hb))
      (hO.hasCompactSupport_fn (base σ hb)) x
    rwa [habs, one_mul] at h1
  have hBv : ‖B v - v‖ ≤ ε := by
    have h1 := norm_avg_sub_le (μ := μ) hρ (hO.continuous_fn (base σ hb))
      (hO.hasCompactSupport_fn (base σ hb)) v (hs _ hR)
    rwa [habs, one_mul, hbI, one_smul] at h1
  -- the derivatives are small
  have hder : ∀ a, ‖hO.smear μ hρ v (der σ (Y (e a)) (base σ hb))‖ ≤
      (∫ g, |fn p (der σ (Y (e a)) (base σ hb)) g| ∂μ) * ε := fun a => by
    have h4 := norm_avg_sub_le (μ := μ) hρ (hO.continuous_fn (der σ (Y (e a)) (base σ hb)))
      (hO.hasCompactSupport_fn _) v (hs _ (der_vanish hR _))
    rwa [hO.integral_fn_der μ, zero_smul, sub_zero] at h4
  have hE : √(hO.energy μ hρ e hb v) ≤ √N * ε := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hC hε0, ?_⟩
    rw [mul_pow, Real.sq_sqrt hN0, hN, IsOrbit.energy, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hder a) 2
  -- the average `S` over the Laplacian of `β`
  let S : H →L[ℝ] H := avgL μ ρ hρ (hO.continuous_fn (lap σ Y e (base σ hb)))
    (hO.hasCompactSupport_fn (lap σ Y e (base σ hb)))
  have hinv : ∀ g, fn p (base σ hb) g⁻¹ = fn p (base σ hb) g := fun g =>
    congrArg b (hO.size_inv g)
  have hS : ∀ x y, inner ℝ (S x) y = inner ℝ x (S y) := fun x y =>
    avg_adjoint (hO.continuous_fn (base σ hb)) (hO.hasCompactSupport_fn (base σ hb)) hinv hbI hρ
      (hO.continuous_fn _) (hO.hasCompactSupport_fn _) (hlap hb) x y
  obtain ⟨f₂, hf₂, hnear⟩ := exists_near_ker S hS (B v) (mul_nonneg hC hε0) fun w =>
    (hO.abs_inner_lap_le μ hρ e hb v w (hgap hb (hO.smear μ hρ w) (hO.smear_skew μ hρ w w))).trans
      (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
  refine ⟨B f₂, ?_, hO.fixed_of_lap μ hρ e hb f₂ hf₂⟩
  have h1 : B f₂ - v = (B (B v - v) - B (B v - f₂)) + (B v - v) := by
    rw [map_sub, map_sub]
    abel
  calc ‖B f₂ - v‖ = ‖(B (B v - v) - B (B v - f₂)) + (B v - v)‖ := by rw [h1]
    _ ≤ ‖B (B v - v)‖ + ‖B (B v - f₂)‖ + ‖B v - v‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ε + √N * ε + ε :=
      add_le_add (add_le_add ((hB _).trans hBv) ((hB _).trans hnear)) hBv
    _ = (√N + 2) * ε := by ring

end QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan.Orbit
