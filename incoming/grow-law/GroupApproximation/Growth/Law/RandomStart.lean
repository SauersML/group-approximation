import GroupApproximation.Growth.Law.Statement
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Sequences

/-!
# From fixed starts to random starts

On a compact set of rescaled starts the difference of the two means is uniformly small: otherwise
there would be starts in this set with a large difference, and some of them would converge.  A tight
family of random starts lies in one compact set, up to a small probability.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology

namespace GroupApproximation.Growth.Law

variable {X : Type} [TopologicalSpace X] [FirstCountableTopology X] {E : ℕ → Type}
  {ι : ∀ n, E n → X} {D : ∀ n, E n → ℝ}

/-- Along convergent starts means uniformly on compact sets. -/
lemma eventually_small_on_compact {K : Set X} (hK : IsCompact K)
    (h : ∀ (φ : ℕ → ℕ) (v : ∀ i, E (φ i)) (f : X), StrictMono φ → (∀ i, ι (φ i) (v i) ∈ K) →
      Tendsto (fun i ↦ ι (φ i) (v i)) atTop (𝓝 f) → Tendsto (fun i ↦ D (φ i) (v i)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ v, ι n v ∈ K → |D n v| ≤ ε := by
  by_contra hne
  have hf : ∃ᶠ n in atTop, ∃ v, ι n v ∈ K ∧ ε < |D n v| := by
    refine (not_eventually.1 hne).mono fun n hn ↦ ?_
    by_contra hv
    exact hn fun v hvK ↦ not_lt.1 fun hlt ↦ hv ⟨v, hvK, hlt⟩
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hf
  choose v hvK hv using hP
  obtain ⟨f, -, ψ, hψ, hlim⟩ := hK.tendsto_subseq hvK
  have h0 := h (fun i ↦ φ (ψ i)) (fun i ↦ v (ψ i)) f (hφ.comp hψ) (fun i ↦ hvK (ψ i)) hlim
  have h1 : Tendsto (fun i ↦ |D (φ (ψ i)) (v (ψ i))|) atTop (𝓝 0) := by
    simpa only [abs_zero] using h0.abs
  obtain ⟨i, hi⟩ := (h1.eventually_lt_const hε).exists
  exact lt_asymm hi (hv (ψ i))

/-- See `MeansOfRandomStarts`. -/
theorem meansOfRandomStarts : MeansOfRandomStarts := by
  intro X _ _ E _ ι D μ _ 𝒦 C hC hK h ht
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    ha.trans_le (integral_nonneg fun v ↦ abs_nonneg (D n v)), fun a ha ↦ ?_⟩
  have hC1 : 0 < |C| + 1 := by positivity
  obtain ⟨K, hK𝒦, hKμ⟩ := ht (a / (3 * (|C| + 1))) (by positivity)
  have ha3 : 0 < a / 3 := by positivity
  filter_upwards [hKμ, eventually_small_on_compact (hK K hK𝒦) (h K hK𝒦) ha3] with n h1 h2
  set T := toMeasurable (μ n) {v | ι n v ∉ K}
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hTμ : (μ n).real T ≤ a / (3 * (|C| + 1)) := by
    rw [measureReal_def, measure_toMeasurable, ← measureReal_def]
    exact h1
  have h3 : ∀ v, |D n v| ≤ a / 3 + T.indicator (fun _ ↦ |C|) v := by
    intro v
    by_cases hv : v ∈ T
    · rw [indicator_of_mem hv]
      linarith [hC n v, le_abs_self C]
    · rw [indicator_of_notMem hv, add_zero]
      refine h2 v (not_not.1 fun hvK ↦ hv ?_)
      exact subset_toMeasurable (μ n) _ hvK
  have hi : Integrable (T.indicator fun _ ↦ |C|) (μ n) := (integrable_const _).indicator hT
  have h4 : ∫ v, |D n v| ∂μ n ≤ ∫ v, (a / 3 + T.indicator (fun _ ↦ |C|) v) ∂μ n :=
    integral_mono_of_nonneg (Eventually.of_forall fun v ↦ abs_nonneg (D n v))
      ((integrable_const _).add hi) (Eventually.of_forall h3)
  have h5 : ∫ v, (a / 3 + T.indicator (fun _ ↦ |C|) v) ∂μ n = a / 3 + (μ n).real T * |C| := by
    rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul,
      integral_indicator_const _ hT, smul_eq_mul]
  have h6 : (μ n).real T * |C| ≤ a / 3 := by
    calc (μ n).real T * |C| ≤ a / (3 * (|C| + 1)) * (|C| + 1) :=
          mul_le_mul hTμ (by linarith) (abs_nonneg C) (by positivity)
      _ = a / 3 := by
          rw [← div_div, div_mul_cancel₀ _ hC1.ne']
  linarith

end GroupApproximation.Growth.Law
