import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Convergence in law with bounded second moments

If probability measures on `ℝ ^ ι` converge weakly and their second moments stay bounded, then the
means of every Lipschitz function converge (`tendsto_integral_of_lipschitz`).  The function is cut
off at height `R`; the error is at most the mean of `h ^ 2 / R`.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology

namespace GroupApproximation.Growth.Squeeze

variable {ι : Type} [Fintype ι]

/-- A Lipschitz function grows at most linearly; here in the form with squares. -/
theorem sq_le_of_lipschitz {h : (ι → ℝ) → ℝ} (hh : LipschitzWith 1 h) (x : ι → ℝ) :
    h x ^ 2 ≤ 2 * h 0 ^ 2 + 2 * ‖x‖ ^ 2 := by
  have h1 : |h x - h 0| ≤ ‖x‖ := by
    have h2 := hh.dist_le_mul x 0
    rwa [Real.dist_eq, dist_zero_right, NNReal.coe_one, one_mul] at h2
  have h3 : (h x - h 0) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs (h x - h 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith [sq_nonneg (h x - 2 * h 0)]

section Measure

variable {ρ : ProbabilityMeasure (ι → ℝ)} {M : ℝ}

theorem integrable_sq_norm
    (hM : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(ρ : Measure (ι → ℝ)) ≤ ENNReal.ofReal M) :
    Integrable (fun x : ι → ℝ ↦ ‖x‖ ^ 2) (ρ : Measure (ι → ℝ)) := by
  refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (f := fun x : ι → ℝ ↦ ‖x‖ ^ 2)
    (Eventually.of_forall fun x ↦ sq_nonneg ‖x‖)]
  exact hM.trans_lt ENNReal.ofReal_lt_top

theorem integral_sq_norm_le (hM0 : 0 ≤ M)
    (hM : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(ρ : Measure (ι → ℝ)) ≤ ENNReal.ofReal M) :
    ∫ x, ‖x‖ ^ 2 ∂(ρ : Measure (ι → ℝ)) ≤ M := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x : ι → ℝ ↦ ‖x‖ ^ 2)
    (Eventually.of_forall fun x ↦ sq_nonneg ‖x‖)
    (continuous_norm.pow 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hM0 hM

theorem integrable_of_lipschitz {h : (ι → ℝ) → ℝ} (hh : LipschitzWith 1 h)
    (hM : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(ρ : Measure (ι → ℝ)) ≤ ENNReal.ofReal M) :
    Integrable h (ρ : Measure (ι → ℝ)) := by
  have h1 : Integrable (fun x : ι → ℝ ↦ (1 + 2 * h 0 ^ 2) + 2 * ‖x‖ ^ 2)
      (ρ : Measure (ι → ℝ)) :=
    (integrable_const (1 + 2 * h 0 ^ 2)).add ((integrable_sq_norm hM).const_mul 2)
  refine h1.mono' hh.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have h2 := sq_le_of_lipschitz hh x
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (h x), sq_nonneg (|h x| - 1), abs_nonneg (h x)]

/-- The error of cutting off at height `R`. -/
theorem abs_integral_sub_cut_le {h : (ι → ℝ) → ℝ} (hh : LipschitzWith 1 h) (hM0 : 0 ≤ M)
    (hM : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(ρ : Measure (ι → ℝ)) ≤ ENNReal.ofReal M)
    {R : ℝ} (hR : 0 < R) :
    |∫ x, h x ∂(ρ : Measure (ι → ℝ)) - ∫ x, max (-R) (min (h x) R) ∂(ρ : Measure (ι → ℝ))| ≤
      (2 * h 0 ^ 2 + 2 * M) / R := by
  have h1 := integrable_of_lipschitz hh hM
  have hcut : ∀ x, |h x - max (-R) (min (h x) R)| ≤ h x ^ 2 / R := by
    intro x
    have h0 : 0 ≤ h x ^ 2 / R := by positivity
    rcases le_total (h x) R with h3 | h3
    · rw [min_eq_left h3]
      rcases le_total (-R) (h x) with h4 | h4
      · rwa [max_eq_right h4, sub_self, abs_zero]
      · rw [max_eq_left h4, abs_of_nonpos (by linarith), le_div_iff₀ hR]
        nlinarith [sq_nonneg (h x + R), sq_nonneg (h x), sq_nonneg R]
    · rw [min_eq_right h3, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        le_div_iff₀ hR]
      nlinarith [sq_nonneg (h x - R), sq_nonneg (h x), sq_nonneg R]
  have h2 : Integrable (fun x ↦ max (-R) (min (h x) R)) (ρ : Measure (ι → ℝ)) := by
    refine Integrable.of_bound
      (continuous_const.max (hh.continuous.min continuous_const)).aestronglyMeasurable R
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have h5 : Integrable (fun x : ι → ℝ ↦ (2 * h 0 ^ 2 + 2 * ‖x‖ ^ 2) / R)
      (ρ : Measure (ι → ℝ)) :=
    ((integrable_const (2 * h 0 ^ 2)).add ((integrable_sq_norm hM).const_mul 2)).div_const R
  have h6 : ∫ x : ι → ℝ, (2 * h 0 ^ 2 + 2 * ‖x‖ ^ 2) / R ∂(ρ : Measure (ι → ℝ)) =
      (2 * h 0 ^ 2 + 2 * ∫ x : ι → ℝ, ‖x‖ ^ 2 ∂(ρ : Measure (ι → ℝ))) / R := by
    have h7 : ∫ x : ι → ℝ, (2 * h 0 ^ 2 + 2 * ‖x‖ ^ 2) ∂(ρ : Measure (ι → ℝ)) =
        ∫ _ : ι → ℝ, 2 * h 0 ^ 2 ∂(ρ : Measure (ι → ℝ)) +
          ∫ x : ι → ℝ, 2 * ‖x‖ ^ 2 ∂(ρ : Measure (ι → ℝ)) :=
      integral_add (integrable_const _) ((integrable_sq_norm hM).const_mul 2)
    rw [integral_div, h7, integral_const, integral_const_mul, probReal_univ, one_smul]
  rw [← integral_sub h1 h2]
  calc |∫ x, (h x - max (-R) (min (h x) R)) ∂(ρ : Measure (ι → ℝ))|
      ≤ ∫ x, |h x - max (-R) (min (h x) R)| ∂(ρ : Measure (ι → ℝ)) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x : ι → ℝ, (2 * h 0 ^ 2 + 2 * ‖x‖ ^ 2) / R ∂(ρ : Measure (ι → ℝ)) :=
        integral_mono (h1.sub h2).abs h5 fun x ↦ (hcut x).trans
          (div_le_div_of_nonneg_right (sq_le_of_lipschitz hh x) hR.le)
    _ ≤ (2 * h 0 ^ 2 + 2 * M) / R := by
        rw [h6]
        have h7 := integral_sq_norm_le hM0 hM
        exact div_le_div_of_nonneg_right (by linarith) hR.le

end Measure

section Limit

variable {α : Type*} {l : Filter α} {μ : α → ProbabilityMeasure (ι → ℝ)}
  {ν : ProbabilityMeasure (ι → ℝ)} {M : ℝ}

theorem tendsto_integral_of_bounded (hμ : Tendsto μ l (𝓝 ν)) {f : (ι → ℝ) → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Tendsto (fun t ↦ ∫ x, f x ∂(μ t : Measure (ι → ℝ))) l
      (𝓝 (∫ x, f x ∂(ν : Measure (ι → ℝ)))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC)

/-- The bound for the second moments passes to the limit law. -/
theorem lintegral_sq_norm_le_of_tendsto [NeBot l] (hμ : Tendsto μ l (𝓝 ν)) (hM0 : 0 ≤ M)
    (hM : ∀ᶠ t in l,
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ t : Measure (ι → ℝ)) ≤ ENNReal.ofReal M) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(ν : Measure (ι → ℝ)) ≤ ENNReal.ofReal M := by
  have hcont : ∀ n : ℕ, Continuous fun x : ι → ℝ ↦ min (‖x‖ ^ 2) (n : ℝ) := fun n ↦
    (continuous_norm.pow 2).min continuous_const
  have hnn : ∀ (n : ℕ) (x : ι → ℝ), 0 ≤ min (‖x‖ ^ 2) (n : ℝ) := fun n x ↦
    le_min (sq_nonneg _) (Nat.cast_nonneg n)
  have hbd : ∀ (n : ℕ) (x : ι → ℝ), |min (‖x‖ ^ 2) (n : ℝ)| ≤ n := fun n x ↦ by
    rw [abs_of_nonneg (hnn n x)]
    exact min_le_right _ _
  have hint : ∀ (n : ℕ) (ρ : ProbabilityMeasure (ι → ℝ)),
      Integrable (fun x : ι → ℝ ↦ min (‖x‖ ^ 2) (n : ℝ)) (ρ : Measure (ι → ℝ)) := fun n ρ ↦
    Integrable.of_bound (hcont n).aestronglyMeasurable n (Eventually.of_forall (hbd n))
  -- each cut-off second moment is at most `M`
  have h1 : ∀ n : ℕ, ∫ x : ι → ℝ, min (‖x‖ ^ 2) (n : ℝ) ∂(ν : Measure (ι → ℝ)) ≤ M := by
    intro n
    refine le_of_tendsto (tendsto_integral_of_bounded hμ (hcont n) (hbd n)) ?_
    filter_upwards [hM] with t ht
    exact (integral_mono (hint n (μ t)) (integrable_sq_norm ht) fun x ↦ min_le_left _ _).trans
      (integral_sq_norm_le hM0 ht)
  have h2 : ∀ n : ℕ, ∫⁻ x : ι → ℝ, ENNReal.ofReal (min (‖x‖ ^ 2) (n : ℝ))
      ∂(ν : Measure (ι → ℝ)) ≤ ENNReal.ofReal M := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n ν) (Eventually.of_forall (hnn n))]
    exact ENNReal.ofReal_le_ofReal (h1 n)
  have h3 : Tendsto (fun n : ℕ ↦ ∫⁻ x : ι → ℝ, ENNReal.ofReal (min (‖x‖ ^ 2) (n : ℝ))
      ∂(ν : Measure (ι → ℝ))) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(ν : Measure (ι → ℝ)))) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (ENNReal.continuous_ofReal.comp (hcont n)).measurable.aemeasurable)
      (Eventually.of_forall fun x n m hnm ↦ ENNReal.ofReal_le_ofReal
        (min_le_min le_rfl (Nat.cast_le.2 hnm)))
      (Eventually.of_forall fun x ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge (‖x‖ ^ 2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [min_eq_left (hN.trans (Nat.cast_le.2 hn))]
  exact le_of_tendsto' h3 h2

/-- **Weak convergence with bounded second moments gives convergence of the means of Lipschitz
functions.** -/
theorem tendsto_integral_of_lipschitz (hμ : Tendsto μ l (𝓝 ν))
    (hM : ∀ᶠ t in l,
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ t : Measure (ι → ℝ)) ≤ ENNReal.ofReal M)
    {h : (ι → ℝ) → ℝ} (hh : LipschitzWith 1 h) :
    Tendsto (fun t ↦ ∫ x, h x ∂(μ t : Measure (ι → ℝ))) l
      (𝓝 (∫ x, h x ∂(ν : Measure (ι → ℝ)))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  -- a nonnegative bound
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hM' : ∀ᶠ t in l, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ t : Measure (ι → ℝ)) ≤
      ENNReal.ofReal (max M 0) :=
    hM.mono fun t ht ↦ ht.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hν := lintegral_sq_norm_le_of_tendsto hμ hM0 hM'
  set D := 2 * h 0 ^ 2 + 2 * max M 0 with hD
  have hD0 : 0 ≤ D := by positivity
  refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
  have hR : 0 < 3 * (D + 1) / δ := by positivity
  have hDR : D / (3 * (D + 1) / δ) < δ / 3 := by
    rw [div_lt_iff₀ hR]
    have h1 : δ / 3 * (3 * (D + 1) / δ) = D + 1 := by field_simp
    linarith
  have hcut : Continuous fun x ↦ max (-(3 * (D + 1) / δ)) (min (h x) (3 * (D + 1) / δ)) :=
    continuous_const.max (hh.continuous.min continuous_const)
  have hbd : ∀ x, |max (-(3 * (D + 1) / δ)) (min (h x) (3 * (D + 1) / δ))| ≤
      3 * (D + 1) / δ := fun x ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have h2 := abs_integral_sub_cut_le hh hM0 hν hR
  filter_upwards [hM', Metric.tendsto_nhds.1 (tendsto_integral_of_bounded hμ hcut hbd) (δ / 3)
    (by positivity)] with t ht h3
  have h1 := abs_integral_sub_cut_le hh hM0 ht hR
  rw [Real.dist_eq] at h3 ⊢
  rw [← hD] at h1 h2
  rw [abs_le] at h1 h2
  rw [abs_lt] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end Limit

end GroupApproximation.Growth.Squeeze
