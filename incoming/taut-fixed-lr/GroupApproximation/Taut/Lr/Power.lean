import GroupApproximation.Taut.Lr.Average
import GroupApproximation.Taut.Lr.Functional
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# From `L ^ 2` to `L ^ r`

For `r ≥ 2` the map `power`, `u ↦ ‖u‖ ^ (r / 2)`, from `L ^ r` with values in a Banach space to
the real `L ^ 2` is continuous (`continuous_power`), and it is convex for the order of `L ^ 2`.
So the power of an average is at most the average of the powers (`power_conv_le`). A contraction of
averages in `L ^ 2` therefore gives one in `L ^ r` (`setIntegral_rpow_conv_le`).
-/

open Filter MeasureTheory Topology
open GroupApproximation.Taut.Kazhdan (Domain)

noncomputable section

namespace GroupApproximation.Taut.Lr

/-! ### Powers of numbers -/

section Numbers

variable {a b r : ℝ}

theorem rpow_half_sq (ha : 0 ≤ a) : (a ^ (r / 2)) ^ 2 = a ^ r := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  congr 1
  push_cast
  ring

theorem abs_rpow_sub_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    |a ^ r - b ^ r| ≤ r * ((a + b) ^ (r - 1) * |a - b|) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := fun x : ℝ => x ^ r)
    (f' := fun x => r * x ^ (r - 1)) (s := Set.Icc 0 (a + b)) (x := b) (y := a)
    (C := r * (a + b) ^ (r - 1))
    (fun x _ => (Real.hasDerivAt_rpow_const (Or.inr hr)).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_of_nonneg (mul_nonneg hr0 (Real.rpow_nonneg hx.1 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 (sub_nonneg.2 hr)) hr0)
    (convex_Icc _ _) ⟨hb, by linarith⟩ ⟨ha, by linarith⟩
  rw [← mul_assoc]
  exact h

theorem sq_sub_le_abs (ha : 0 ≤ a) (hb : 0 ≤ b) : (a - b) ^ 2 ≤ |a ^ 2 - b ^ 2| := by
  have h : |a ^ 2 - b ^ 2| = |a - b| * (a + b) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb), mul_comm]
  rw [h, ← sq_abs, sq]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith

end Numbers

/-! ### The map to `L ^ 2` -/

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {H : Type*} [NormedAddCommGroup H] {r : ℝ}

theorem memLp_power (hr : 0 < r) (u : Lp H (ENNReal.ofReal r) m) :
    MemLp (fun x => ‖u x‖ ^ (r / 2)) 2 m := by
  have h : AEStronglyMeasurable (fun x => ‖u x‖ ^ (r / 2)) m :=
    ((Lp.aestronglyMeasurable u).norm.aemeasurable.pow_const _).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq h]
  simp only [rpow_half_sq (norm_nonneg _)]
  exact integrable_norm_rpow hr u

/-- The function `‖u‖ ^ (r / 2)` as an element of `L ^ 2`. -/
def power (hr : 0 < r) (u : Lp H (ENNReal.ofReal r) m) : Lp ℝ 2 m := (memLp_power hr u).toLp _

theorem coeFn_power (hr : 0 < r) (u : Lp H (ENNReal.ofReal r) m) :
    power hr u =ᵐ[m] fun x => ‖u x‖ ^ (r / 2) := MemLp.coeFn_toLp _

theorem norm_sq_eq_integral (F : Lp ℝ 2 m) : ‖F‖ ^ 2 = ∫ x, F x ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq F, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change inner ℝ (F x) (F x) = F x ^ 2
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem norm_power_sq (hr : 0 < r) (u : Lp H (ENNReal.ofReal r) m) :
    ‖power hr u‖ ^ 2 = ‖u‖ ^ r := by
  rw [norm_sq_eq_integral, norm_rpow_eq hr]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_power hr u] with x hx
  rw [hx, rpow_half_sq (norm_nonneg _)]

variable [Fact (1 ≤ ENNReal.ofReal r)]

theorem norm_power_sub_sq_le (h0 : 0 < r) (hr : 1 ≤ r) {R : ℝ} {u v : Lp H (ENNReal.ofReal r) m}
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖power h0 u - power h0 v‖ ^ 2 ≤ r * (2 ^ r * (R ^ r + R ^ r) + 1) * ‖u - v‖ := by
  have h := abs_integral_le_of_growth hr h0.le u v hu hv
    (g := fun x => (power h0 u - power h0 v) x ^ 2) (by
      filter_upwards [Lp.coeFn_sub (power h0 u) (power h0 v), coeFn_power h0 u,
        coeFn_power h0 v] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, abs_of_nonneg (sq_nonneg _)]
      calc (‖u x‖ ^ (r / 2) - ‖v x‖ ^ (r / 2)) ^ 2
          ≤ |(‖u x‖ ^ (r / 2)) ^ 2 - (‖v x‖ ^ (r / 2)) ^ 2| :=
            sq_sub_le_abs (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
        _ = |‖u x‖ ^ r - ‖v x‖ ^ r| := by
            rw [rpow_half_sq (norm_nonneg _), rpow_half_sq (norm_nonneg _)]
        _ ≤ r * ((‖u x‖ + ‖v x‖) ^ (r - 1) * |‖u x‖ - ‖v x‖|) :=
            abs_rpow_sub_le (norm_nonneg _) (norm_nonneg _) hr
        _ ≤ r * ((‖u x‖ + ‖v x‖) ^ (r - 1) * ‖u x - v x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _)
              (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)) h0.le)
  rw [norm_sq_eq_integral]
  exact (le_abs_self _).trans h

theorem continuous_power (h0 : 0 < r) (hr : 1 ≤ r) :
    Continuous (power h0 : Lp H (ENNReal.ofReal r) m → Lp ℝ 2 m) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = r * (2 ^ r * ((‖u‖ + 1) ^ r + (‖u‖ + 1) ^ r) + 1) := ⟨_, rfl⟩
  have h1 : Tendsto (fun v : Lp H (ENNReal.ofReal r) m => K * ‖v - u‖) (𝓝 u) (𝓝 0) := by
    have h2 : Continuous fun v : Lp H (ENNReal.ofReal r) m => K * ‖v - u‖ :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    have h3 := h2.tendsto u
    rwa [sub_self, norm_zero, mul_zero] at h3
  have h2 : Tendsto (fun v => ‖power h0 v - power h0 u‖ ^ 2) (𝓝 u) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun v => sq_nonneg _) ?_ h1
    filter_upwards [(continuous_norm.tendsto u).eventually_lt_const (lt_add_one ‖u‖)] with v hv
    rw [hK]
    exact norm_power_sub_sq_le h0 hr hv.le (le_add_of_nonneg_right zero_le_one)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  exact h3.congr fun v => Real.sqrt_sq (norm_nonneg _)

/-! ### The map is convex -/

variable [NormedSpace ℝ H]

variable (m H) in
/-- The pairs `(u, F)` with `‖u‖ ^ (r / 2) ≤ F`. -/
def epigraph (h0 : 0 < r) : Set (Lp H (ENNReal.ofReal r) m × Lp ℝ 2 m) :=
  {z | power h0 z.1 ≤ z.2}

theorem isClosed_epigraph (h0 : 0 < r) (hr : 1 ≤ r) : IsClosed (epigraph m H h0) :=
  isClosed_le ((continuous_power h0 hr).comp continuous_fst) continuous_snd

theorem convex_epigraph (h0 : 0 < r) (hr : 2 ≤ r) : Convex ℝ (epigraph m H h0) := by
  intro z hz w hw a b ha hb hab
  have hz' := (Lp.coeFn_le _ _).2 (show power h0 z.1 ≤ z.2 from hz)
  have hw' := (Lp.coeFn_le _ _).2 (show power h0 w.1 ≤ w.2 from hw)
  change power h0 (a • z.1 + b • w.1) ≤ a • z.2 + b • w.2
  rw [← Lp.coeFn_le]
  filter_upwards [hz', hw', coeFn_power h0 z.1, coeFn_power h0 w.1,
    coeFn_power h0 (a • z.1 + b • w.1), Lp.coeFn_add (a • z.1) (b • w.1), Lp.coeFn_smul a z.1,
    Lp.coeFn_smul b w.1, Lp.coeFn_add (a • z.2) (b • w.2), Lp.coeFn_smul a z.2,
    Lp.coeFn_smul b w.2] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rw [h3] at h1
  rw [h4] at h2
  rw [h5, h6, h9, Pi.add_apply, Pi.add_apply, h7, h8, h10, h11, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have h12 : ‖a • z.1 x + b • w.1 x‖ ≤ a * ‖z.1 x‖ + b * ‖w.1 x‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hq : 1 ≤ r / 2 := by linarith
  calc ‖a • z.1 x + b • w.1 x‖ ^ (r / 2) ≤ (a * ‖z.1 x‖ + b * ‖w.1 x‖) ^ (r / 2) :=
        Real.rpow_le_rpow (norm_nonneg _) h12 (by linarith)
    _ ≤ a * ‖z.1 x‖ ^ (r / 2) + b * ‖w.1 x‖ ^ (r / 2) :=
        (convexOn_rpow hq).2 (Set.mem_Ici.2 (norm_nonneg (z.1 x)))
          (Set.mem_Ici.2 (norm_nonneg (w.1 x))) ha hb hab
    _ ≤ a * z.2 x + b * w.2 x :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-! ### Averages -/

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] {μ : Measure G}
  [μ.IsHaarMeasure] {p : G → ℝ}

/-- The measure with the density `p`. -/
def density (μ : Measure G) (p : G → ℝ) : Measure G :=
  μ.withDensity fun k => ((p k).toNNReal : ENNReal)

theorem isProbabilityMeasure_density (hp : Continuous p) (hc : HasCompactSupport p)
    (h0 : ∀ g, 0 ≤ p g) (hp1 : ∫ k, p k ∂μ = 1) : IsProbabilityMeasure (density μ p) := by
  refine ⟨?_⟩
  rw [density, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change ∫⁻ k, ENNReal.ofReal (p k) ∂μ = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (hp.integrable_of_hasCompactSupport hc)
    (ae_of_all _ h0), hp1, ENNReal.ofReal_one]

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem toNNReal_smul (h0 : ∀ g, 0 ≤ p g) (k : G) (v : B) : (p k).toNNReal • v = p k • v := by
  rw [NNReal.smul_def, Real.coe_toNNReal _ (h0 k)]

theorem integral_density (hp : Continuous p) (h0 : ∀ g, 0 ≤ p g) (v : G → B) :
    ∫ k, v k ∂density μ p = ∫ k, p k • v k ∂μ := by
  rw [density, integral_withDensity_eq_integral_smul hp.measurable.real_toNNReal]
  exact integral_congr_ae (ae_of_all _ fun k => toNNReal_smul h0 k (v k))

theorem integrable_density (hp : Continuous p) (h0 : ∀ g, 0 ≤ p g) {v : G → B}
    (hv : Integrable (fun k => p k • v k) μ) : Integrable v (density μ p) := by
  rw [density, integrable_withDensity_iff_integrable_smul hp.measurable.real_toNNReal]
  exact hv.congr (ae_of_all _ fun k => (toNNReal_smul h0 k (v k)).symm)

/-- **The power of an average is at most the average of the powers.** -/
theorem power_conv_le [CompleteSpace H] (hr0 : 0 < r) (hr : 2 ≤ r) (hp : Continuous p)
    (hc : HasCompactSupport p) (h0 : ∀ g, 0 ≤ p g) (hp1 : ∫ k, p k ∂μ = 1)
    {u : G → Lp H (ENNReal.ofReal r) m} (hu : Continuous u) (g : G) :
    power hr0 (conv μ p u g) ≤ conv μ p (fun x => power hr0 (u x)) g := by
  haveI := isProbabilityMeasure_density hp hc h0 hp1
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hP : Continuous fun x => power hr0 (u x) := (continuous_power hr0 hr1).comp hu
  have i1 : Integrable (fun k => u (g * k)) (density μ p) :=
    integrable_density hp h0 (integrable_conv hp hc hu g)
  have i2 : Integrable (fun k => power hr0 (u (g * k))) (density μ p) :=
    integrable_density hp h0 (integrable_conv hp hc hP g)
  have h := (convex_epigraph (H := H) (m := m) hr0 hr).integral_mem (μ := density μ p)
    (isClosed_epigraph hr0 hr1) (f := fun k => (u (g * k), power hr0 (u (g * k))))
    (ae_of_all _ fun k => le_refl (power hr0 (u (g * k)))) (i1.prodMk i2)
  rw [integral_pair i1 i2, integral_density hp h0, integral_density hp h0] at h
  exact h

/-- **A contraction of averages in `L ^ 2` gives one in `L ^ r`.** -/
theorem setIntegral_rpow_conv_le [CompleteSpace H] {Γ : Subgroup G} (D : Domain μ Γ)
    (hD : IsCompact (closure D.carrier)) (hr0 : 0 < r) (hr : 2 ≤ r) (hp : Continuous p)
    (hc : HasCompactSupport p) (h0 : ∀ g, 0 ≤ p g) (hp1 : ∫ k, p k ∂μ = 1)
    {π : Γ → Lp ℝ 2 m → Lp ℝ 2 m} {c : ℝ}
    (h2 : ∀ Φ : G → Lp ℝ 2 m, Continuous Φ → (∀ (γ : Γ) (g : G), Φ (γ • g) = π γ (Φ g)) →
      ∫ g in D.carrier, ‖conv μ p Φ g‖ ^ 2 ∂μ ≤ c * ∫ g in D.carrier, ‖Φ g‖ ^ 2 ∂μ)
    {u : G → Lp H (ENNReal.ofReal r) m} (hu : Continuous u)
    (hi : ∀ (γ : Γ) (g : G), power hr0 (u (γ • g)) = π γ (power hr0 (u g))) :
    ∫ g in D.carrier, ‖conv μ p u g‖ ^ r ∂μ ≤ c * ∫ g in D.carrier, ‖u g‖ ^ r ∂μ := by
  have hP : Continuous fun x => power hr0 (u x) :=
    (continuous_power hr0 (one_le_two.trans hr)).comp hu
  have h3 := h2 (fun x => power hr0 (u x)) hP hi
  simp only [norm_power_sq] at h3
  refine le_trans (setIntegral_mono_on
    (integrableOn_domain D hD ((continuous_conv hp hc hu).norm.rpow_const fun _ => Or.inr hr0.le))
    (integrableOn_domain D hD ((continuous_conv hp hc hP).norm.pow 2)) D.measurableSet
    fun g _ => ?_) h3
  rw [← norm_power_sq hr0]
  refine pow_le_pow_left₀ (norm_nonneg _) (Lp.norm_le_norm_of_ae_le ?_) 2
  filter_upwards [(Lp.coeFn_le _ _).2 (power_conv_le hr0 hr hp hc h0 hp1 hu g),
    coeFn_power hr0 (conv μ p u g)] with x h4 h5
  rw [h5] at h4 ⊢
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact h4.trans (le_abs_self _)

end GroupApproximation.Taut.Lr
