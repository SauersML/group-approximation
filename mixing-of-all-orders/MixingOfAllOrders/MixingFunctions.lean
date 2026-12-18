module

public import MixingOfAllOrders.Time

/-!
# Mixing tested against a function on an extension

Mixing is a statement about pairs of sets in `X`. Here `X` is a factor of a larger space `Y`, and
the correlation of `φ ∘ t n` with an arbitrary bounded function `χ` on `Y` still tends to zero, for
`φ` of mean zero. The function `χ` doesn't have to come from `X`.

The reason is a remark on Hilbert spaces. Let `v n` be a bounded sequence whose terms become
orthogonal to each single `v m`. The vectors `a` with `⟪v n, a⟫ → 0` form a subspace that contains
every `v m`. A vector orthogonal to this subspace is orthogonal to every `v m`, so it lies in the
subspace, so it is zero. The subspace is dense, and `v` tends weakly to zero. For the functions
`1_(A n) - r` this is Rényi's criterion for mixing sequences of events.
-/

@[expose] public section

namespace MixingOfAllOrders

open MeasureTheory Filter
open scoped Topology ComplexConjugate

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded sequence whose terms become orthogonal to each single term tends weakly to zero. -/
theorem tendsto_inner_zero {v : ℕ → H} (hv : ∃ C : ℝ, ∀ n, ‖v n‖ ≤ C)
    (h : ∀ m, Tendsto (fun n => inner ℂ (v n) (v m)) atTop (𝓝 0)) (g : H) :
    Tendsto (fun n => inner ℂ (v n) g) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let W : Submodule ℂ H :=
    { carrier := {a | Tendsto (fun n => inner ℂ (v n) a) atTop (𝓝 0)}
      add_mem' := fun {a b} ha hb => by
        have h1 : Tendsto (fun n => inner ℂ (v n) a) atTop (𝓝 0) := ha
        have h2 : Tendsto (fun n => inner ℂ (v n) b) atTop (𝓝 0) := hb
        have h3 : Tendsto (fun n => inner ℂ (v n) (a + b)) atTop (𝓝 0) := by
          simpa only [inner_add_right, add_zero] using h1.add h2
        exact h3
      zero_mem' := by
        have h1 : Tendsto (fun n => inner ℂ (v n) (0 : H)) atTop (𝓝 0) := by
          simp only [inner_zero_right]
          exact tendsto_const_nhds
        exact h1
      smul_mem' := fun c a ha => by
        have h1 : Tendsto (fun n => inner ℂ (v n) a) atTop (𝓝 0) := ha
        have h2 : Tendsto (fun n => inner ℂ (v n) (c • a)) atTop (𝓝 0) := by
          simpa only [inner_smul_right, mul_zero] using h1.const_mul c
        exact h2 }
  have hvW : ∀ m, v m ∈ W := fun m => h m
  have hperp : W.orthogonal = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro a ha
    have h0 : ∀ n, inner ℂ (v n) a = 0 := fun n =>
      Submodule.inner_right_of_mem_orthogonal (hvW n) ha
    have h1 : Tendsto (fun n => inner ℂ (v n) a) atTop (𝓝 0) := by
      simp only [h0]
      exact tendsto_const_nhds
    have haW : a ∈ W := h1
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp (Submodule.inner_right_of_mem_orthogonal haW ha)
  have hdense : Dense (W : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
    exact hperp
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpos : 0 < 2 * (C + 1) := by linarith
  obtain ⟨w, hw, hgw⟩ := hdense.exists_dist_lt g (div_pos hε hpos)
  have hw' : Tendsto (fun n => inner ℂ (v n) w) atTop (𝓝 0) := hw
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw' (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : ‖inner ℂ (v n) w‖ < ε / 2 := by simpa only [dist_zero_right] using hN n hn
  have h2 : inner ℂ (v n) g = inner ℂ (v n) (g - w) + inner ℂ (v n) w := by
    rw [← inner_add_right, sub_add_cancel]
  have h3 : ‖inner ℂ (v n) (g - w)‖ ≤ C * ‖g - w‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  have h4 : ‖g - w‖ * (2 * (C + 1)) < ε := by
    rw [dist_eq_norm] at hgw
    exact (lt_div_iff₀ hpos).mp hgw
  have h5 : ‖inner ℂ (v n) g‖ ≤ ‖inner ℂ (v n) (g - w)‖ + ‖inner ℂ (v n) w‖ := by
    rw [h2]
    exact norm_add_le _ _
  have h6 : ‖inner ℂ (v n) g‖ < ε := by nlinarith [norm_nonneg (g - w)]
  simpa only [dist_zero_right] using h6

end Hilbert

section Bounded

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ]
  {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E]

/-- A bounded measurable function is integrable for a finite measure. -/
theorem integrable_of_norm_le {f : Z → E} (hf : Measurable f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
    Integrable f ρ :=
  (MemLp.of_bound (p := 2) hf.aestronglyMeasurable C (Eventually.of_forall hC)).integrable
    one_le_two

end Bounded

section Events

variable {Y : Type*} [MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure η]

/-- Rényi's criterion. Events `A n` of the same probability `r`, asymptotically independent of each
single `A m`, are asymptotically independent of every square integrable function. -/
theorem tendsto_setIntegral_of_correlation {A : ℕ → Set Y} {r : ℝ}
    (hA : ∀ n, MeasurableSet (A n)) (hr : ∀ n, η.real (A n) = r)
    (h : ∀ m, Tendsto (fun n => η.real (A m ∩ A n)) atTop (𝓝 (r * r)))
    {χ : Y → ℂ} (hχ : MemLp χ 2 η) :
    Tendsto (fun n => ∫ y in A n, χ y ∂η) atTop (𝓝 ((r : ℂ) * ∫ y, χ y ∂η)) := by
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Y → ℂ,
      ∀ n y, u n y = (A n).indicator (fun _ => (1 : ℂ)) y - (r : ℂ) :=
    ⟨fun n y => (A n).indicator (fun _ => (1 : ℂ)) y - (r : ℂ), fun _ _ => rfl⟩
  have huL : ∀ n, MemLp (u n) 2 η := by
    intro n
    have h1 : MemLp ((A n).indicator (fun _ => (1 : ℂ)) - fun _ => (r : ℂ)) 2 η :=
      (MemLp.indicator (hA n).nullMeasurableSet (memLp_const _)).sub (memLp_const _)
    have h2 : u n = (A n).indicator (fun _ => (1 : ℂ)) - fun _ => (r : ℂ) :=
      funext fun y => hu n y
    rw [h2]
    exact h1
  have hint : ∀ (ρ : Measure Y) [IsFiniteMeasure ρ] (m : ℕ),
      ∫ y, u m y ∂ρ = (ρ.real (A m) : ℂ) - (ρ.real Set.univ : ℂ) * (r : ℂ) := by
    intro ρ _ m
    simp only [hu]
    rw [integral_sub ((integrable_const (μ := ρ) (1 : ℂ)).indicator (hA m))
        (integrable_const (μ := ρ) (r : ℂ)),
      integral_indicator_const _ (hA m), integral_const, Complex.real_smul, Complex.real_smul,
      mul_one]
  have key : ∀ (n : ℕ) {g : Y → ℂ} (hg : MemLp g 2 η),
      inner ℂ ((huL n).toLp (u n)) (hg.toLp g) =
        (∫ y in A n, g y ∂η) - (r : ℂ) * ∫ y, g y ∂η := by
    intro n g hg
    have hgi : Integrable g η := hg.integrable one_le_two
    have h1 : ∀ᵐ y ∂η, inner ℂ (((huL n).toLp (u n) : Y → ℂ) y) ((hg.toLp g : Y → ℂ) y) =
        (A n).indicator g y - (r : ℂ) * g y := by
      filter_upwards [(huL n).coeFn_toLp, hg.coeFn_toLp] with y hy hz
      rw [hy, hz, RCLike.inner_apply, hu]
      by_cases hyA : y ∈ A n
      · rw [Set.indicator_of_mem hyA, Set.indicator_of_mem hyA, map_sub, map_one,
          Complex.conj_ofReal]
        ring
      · rw [Set.indicator_of_notMem hyA, Set.indicator_of_notMem hyA, map_sub, map_zero,
          Complex.conj_ofReal]
        ring
    have h2 : inner ℂ ((huL n).toLp (u n)) (hg.toLp g) =
        ∫ y, ((A n).indicator g y - (r : ℂ) * g y) ∂η := by
      rw [L2.inner_def]
      exact integral_congr_ae h1
    rw [h2, integral_sub (hgi.indicator (hA n)) (hgi.const_mul (r : ℂ)),
      integral_indicator (hA n), integral_const_mul]
  have horth : ∀ m, Tendsto
      (fun n => inner ℂ ((huL n).toLp (u n)) ((huL m).toLp (u m))) atTop (𝓝 0) := by
    intro m
    have e : ∀ n, inner ℂ ((huL n).toLp (u n)) ((huL m).toLp (u m)) =
        ((η.real (A m ∩ A n) - r * r : ℝ) : ℂ) := by
      intro n
      rw [key n (huL m), hint, hint, measureReal_restrict_apply (hA m),
        measureReal_restrict_apply_univ, hr, hr, probReal_univ]
      push_cast
      ring
    have h1 := (h m).sub_const (r * r)
    rw [sub_self] at h1
    have h2 : Tendsto (fun n => ((η.real (A m ∩ A n) - r * r : ℝ) : ℂ)) atTop
        (𝓝 ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto 0).comp h1
    rw [Complex.ofReal_zero] at h2
    simp only [e]
    exact h2
  have hbound : ∃ C : ℝ, ∀ n, ‖(huL n).toLp (u n)‖ ≤ C := by
    refine ⟨_, fun n => Lp.norm_le_of_ae_bound
      (add_nonneg (norm_nonneg (1 : ℂ)) (norm_nonneg (r : ℂ))) ?_⟩
    filter_upwards [(huL n).coeFn_toLp] with y hy
    rw [hy, hu]
    exact (norm_sub_le _ _).trans (add_le_add (norm_indicator_le_norm_self _ _) le_rfl)
  have hlim := tendsto_inner_zero (v := fun n => (huL n).toLp (u n)) hbound horth (hχ.toLp χ)
  have e : ∀ n, inner ℂ ((huL n).toLp (u n)) (hχ.toLp χ) =
      (∫ y in A n, χ y ∂η) - (r : ℂ) * ∫ y, χ y ∂η := fun n => key n hχ
  simp only [e] at hlim
  simpa only [sub_add_cancel, zero_add] using hlim.add_const ((r : ℂ) * ∫ y, χ y ∂η)

end Events

section Extension

variable {X' Y' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
  {μ : Measure X'} [IsProbabilityMeasure μ] {η : Measure Y'} [IsProbabilityMeasure η]
  {x : Y' → X'} {t : ℕ → X' → X'}

/-- Mixing for one set `B`, tested against a square integrable function on the extension. -/
theorem tendsto_setIntegral_of_mixing (hx : MeasurePreserving x η μ)
    (ht : ∀ n, MeasurePreserving (t n) μ μ) (hmix : MixingAlong t μ atTop)
    {B : Set X'} (hB : MeasurableSet B) {χ : Y' → ℂ} (hχ : MemLp χ 2 η) :
    Tendsto (fun n => ∫ y in x ⁻¹' (t n ⁻¹' B), χ y ∂η) atTop
      (𝓝 ((μ.real B : ℂ) * ∫ y, χ y ∂η)) := by
  have hA : ∀ n, MeasurableSet (t n ⁻¹' B) := fun n => (ht n).measurable hB
  refine tendsto_setIntegral_of_correlation (A := fun n => x ⁻¹' (t n ⁻¹' B))
    (fun n => hx.measurable (hA n)) (fun n => ?_) (fun m => ?_) hχ
  · rw [hx.measureReal_preimage (hA n).nullMeasurableSet,
      (ht n).measureReal_preimage hB.nullMeasurableSet]
  · have h1 := (ENNReal.tendsto_toReal (ENNReal.mul_ne_top (measure_ne_top μ (t m ⁻¹' B))
      (measure_ne_top μ B))).comp (hmix (t m ⁻¹' B) B (hA m) hB)
    rw [ENNReal.toReal_mul, (ht m).measure_preimage hB.nullMeasurableSet] at h1
    have e : ∀ n, η.real (x ⁻¹' (t m ⁻¹' B) ∩ x ⁻¹' (t n ⁻¹' B)) =
        (μ (t m ⁻¹' B ∩ t n ⁻¹' B)).toReal := by
      intro n
      rw [← Set.preimage_inter,
        hx.measureReal_preimage ((hA m).inter (hA n)).nullMeasurableSet, measureReal_def]
    simp only [e]
    exact h1

/-- Mixing for a simple function, tested against a bounded function on the extension. -/
theorem tendsto_integral_simpleFunc_comp_mul (hx : MeasurePreserving x η μ)
    (ht : ∀ n, MeasurePreserving (t n) μ μ) (hmix : MixingAlong t μ atTop)
    {χ : Y' → ℂ} (hχ : Measurable χ) (hχb : ∀ y, ‖χ y‖ ≤ 1) (s : SimpleFunc X' ℂ) :
    Tendsto (fun n => ∫ y, s (t n (x y)) * χ y ∂η) atTop
      (𝓝 ((∫ z, s z ∂μ) * ∫ y, χ y ∂η)) := by
  have hχ2 : MemLp χ 2 η :=
    MemLp.of_bound hχ.aestronglyMeasurable 1 (Eventually.of_forall hχb)
  have hχ1 : Integrable χ η := integrable_of_norm_le hχ hχb
  have hint : ∀ (f : SimpleFunc X' ℂ) (n : ℕ),
      Integrable (fun y => f (t n (x y)) * χ y) η := by
    intro f n
    obtain ⟨C, hC⟩ := f.exists_forall_norm_le
    exact hχ1.bdd_mul
      (f.measurable.comp ((ht n).measurable.comp hx.measurable)).aestronglyMeasurable
      (Eventually.of_forall fun y => hC (t n (x y)))
  have hind : ∀ (c : ℂ) {B : Set X'}, MeasurableSet B →
      Tendsto (fun n => ∫ y, B.indicator (fun _ => c) (t n (x y)) * χ y ∂η) atTop
        (𝓝 ((∫ z, B.indicator (fun _ => c) z ∂μ) * ∫ y, χ y ∂η)) := by
    intro c B hB
    have e : ∀ n, ∫ y, B.indicator (fun _ => c) (t n (x y)) * χ y ∂η =
        c * ∫ y in x ⁻¹' (t n ⁻¹' B), χ y ∂η := by
      intro n
      rw [← integral_const_mul, ← integral_indicator (hx.measurable ((ht n).measurable hB))]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : t n (x y) ∈ B
      · have hy' : y ∈ x ⁻¹' (t n ⁻¹' B) := hy
        simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
      · have hy' : y ∉ x ⁻¹' (t n ⁻¹' B) := hy
        simp only [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy', zero_mul]
    have h1 := (tendsto_setIntegral_of_mixing hx ht hmix hB hχ2).const_mul c
    have h2 : (∫ z, B.indicator (fun _ => c) z ∂μ) * ∫ y, χ y ∂η =
        c * ((μ.real B : ℂ) * ∫ y, χ y ∂η) := by
      rw [integral_indicator_const c hB, Complex.real_smul]
      ring
    simp only [e]
    rw [h2]
    exact h1
  induction s using SimpleFunc.induction with
  | @const c B hB => exact hind c hB
  | @add f g _ hf hg =>
    have e1 : ∀ n, ∫ y, (f + g) (t n (x y)) * χ y ∂η =
        (∫ y, f (t n (x y)) * χ y ∂η) + ∫ y, g (t n (x y)) * χ y ∂η := by
      intro n
      rw [← integral_add (hint f n) (hint g n)]
      exact integral_congr_ae (Eventually.of_forall fun y =>
        add_mul (f (t n (x y))) (g (t n (x y))) (χ y))
    have e2 : ∫ z, (f + g) z ∂μ = (∫ z, f z ∂μ) + ∫ z, g z ∂μ :=
      integral_add f.integrable_of_isFiniteMeasure g.integrable_of_isFiniteMeasure
    simp only [e1]
    rw [e2, add_mul]
    exact hf.add hg

/-- Three small distances. -/
theorem norm_lt_of_three {a b c : ℂ} {d ε : ℝ} (h1 : ‖a - b‖ ≤ d) (h2 : ‖b - c‖ < ε / 3)
    (h3 : ‖c‖ ≤ d) (hd : d < ε / 3) : ‖a‖ < ε := by
  have h : a = a - b + (b - c) + c := by ring
  have h4 : ‖a - b + (b - c) + c‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [← h] at h4
  linarith

/-- 5.3 Mixing tested against a function on an extension of the system. -/
theorem tendsto_integral_comp_mul (hx : MeasurePreserving x η μ)
    (ht : ∀ n, MeasurePreserving (t n) μ μ) (hmix : MixingAlong t μ atTop)
    {φ : X' → ℂ} (hφ : Measurable φ) (hb : ∀ z, ‖φ z‖ ≤ 1) (hcenter : ∫ z, φ z ∂μ = 0)
    {χ : Y' → ℂ} (hχ : Measurable χ) (hχb : ∀ y, ‖χ y‖ ≤ 1) :
    Tendsto (fun n => ∫ y, φ (t n (x y)) * χ y ∂η) atTop (𝓝 0) := by
  have hsm : StronglyMeasurable φ := hφ.stronglyMeasurable
  obtain ⟨s, hs1, hs⟩ : ∃ s : ℕ → SimpleFunc X' ℂ, (∀ k z, ‖s k z‖ ≤ 1) ∧
      ∀ z, Tendsto (fun k => s k z) atTop (𝓝 (φ z)) :=
    ⟨hsm.approxBounded 1, fun k z => hsm.norm_approxBounded_le zero_le_one k z,
      fun z => hsm.tendsto_approxBounded_of_norm_le (hb z)⟩
  have hφi : Integrable φ μ := integrable_of_norm_le hφ hb
  have hχ1 : Integrable χ η := integrable_of_norm_le hχ hχb
  have hD : ∀ k, Measurable fun z => ‖φ z - s k z‖ := fun k => (hφ.sub (s k).measurable).norm
  have hD2 : ∀ k z, ‖‖φ z - s k z‖‖ ≤ 2 := by
    intro k z
    rw [norm_norm]
    have h1 := norm_sub_le (φ z) (s k z)
    have h2 := hb z
    have h3 := hs1 k z
    linarith
  -- the simple functions approximate `φ` in the mean
  have hδ : Tendsto (fun k => ∫ z, ‖φ z - s k z‖ ∂μ) atTop (𝓝 0) := by
    have hpt : ∀ z, Tendsto (fun k => ‖φ z - s k z‖) atTop (𝓝 0) := by
      intro z
      have h1 : Tendsto (fun k => φ z - s k z) atTop (𝓝 (φ z - φ z)) :=
        tendsto_const_nhds.sub (hs z)
      have h2 := h1.norm
      rwa [sub_self, norm_zero] at h2
    have h1 := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun k z => ‖φ z - s k z‖) (f := fun _ => (0 : ℝ)) (fun _ => (2 : ℝ))
      (fun k => (hD k).aestronglyMeasurable) (integrable_const _)
      (fun k => Eventually.of_forall (hD2 k)) (Eventually.of_forall hpt)
    rwa [integral_zero] at h1
  have hχn : ‖∫ y, χ y ∂η‖ ≤ 1 := by
    have h1 : ‖∫ y, χ y ∂η‖ ≤ 1 * η.real Set.univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall hχb)
    rwa [probReal_univ, mul_one] at h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hδ (ε / 3) hε3
  have hk' : ∫ z, ‖φ z - s k z‖ ∂μ < ε / 3 := by
    have h1 := hk k le_rfl
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans_lt h1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_integral_simpleFunc_comp_mul hx ht hmix hχ hχb (s k)) (ε / 3) hε3
  refine ⟨N, fun n hn => ?_⟩
  have hc : MeasurePreserving (fun y => t n (x y)) η μ := (ht n).comp hx
  -- replacing `φ` by the simple function costs its distance in the mean
  have h1 : ‖(∫ y, φ (t n (x y)) * χ y ∂η) - ∫ y, s k (t n (x y)) * χ y ∂η‖ ≤
      ∫ z, ‖φ z - s k z‖ ∂μ := by
    have i1 : Integrable (fun y => φ (t n (x y)) * χ y) η :=
      hχ1.bdd_mul (hφ.comp hc.measurable).aestronglyMeasurable
        (Eventually.of_forall fun y => hb (t n (x y)))
    have i2 : Integrable (fun y => s k (t n (x y)) * χ y) η :=
      hχ1.bdd_mul ((s k).measurable.comp hc.measurable).aestronglyMeasurable
        (Eventually.of_forall fun y => hs1 k (t n (x y)))
    have i3 : Integrable (fun y => ‖φ (t n (x y)) - s k (t n (x y))‖) η :=
      integrable_of_norm_le ((hD k).comp hc.measurable) fun y => hD2 k (t n (x y))
    have hle : ∀ y, ‖φ (t n (x y)) * χ y - s k (t n (x y)) * χ y‖ ≤
        ‖φ (t n (x y)) - s k (t n (x y))‖ := by
      intro y
      rw [← sub_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hχb y)
    have hmap : ∫ y, ‖φ (t n (x y)) - s k (t n (x y))‖ ∂η = ∫ z, ‖φ z - s k z‖ ∂μ := by
      have h2 := integral_map hc.measurable.aemeasurable
        (hD k).aestronglyMeasurable (μ := η)
      rw [hc.map_eq] at h2
      exact h2.symm
    rw [← integral_sub i1 i2, ← hmap]
    exact norm_integral_le_of_norm_le i3 (Eventually.of_forall hle)
  have h2 : ‖(∫ y, s k (t n (x y)) * χ y ∂η) - (∫ z, s k z ∂μ) * ∫ y, χ y ∂η‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hN n hn
  -- the mean of the simple function is small, because that of `φ` is zero
  have h3 : ‖(∫ z, s k z ∂μ) * ∫ y, χ y ∂η‖ ≤ ∫ z, ‖φ z - s k z‖ ∂μ := by
    have h4 : ‖∫ z, (φ z - s k z) ∂μ‖ ≤ ∫ z, ‖φ z - s k z‖ ∂μ :=
      norm_integral_le_integral_norm _
    rw [integral_sub hφi (s k).integrable_of_isFiniteMeasure, hcenter, zero_sub, norm_neg] at h4
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hχn).trans h4
  have h4 : ‖∫ y, φ (t n (x y)) * χ y ∂η‖ < ε := norm_lt_of_three h1 h2 h3 hk'
  simpa only [dist_zero_right] using h4

end Extension

end MixingOfAllOrders
