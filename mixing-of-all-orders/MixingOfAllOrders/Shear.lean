module

public import MixingOfAllOrders.Continuity

/-! # Piece 13, first half. Shearing

The idea is that of Mozes: conjugation by a place that is far away can turn a small time into a
large one. No limit laws and no conditional expectations are needed, only the inequality of Cauchy
and Schwarz. Everything here holds in every topological group. -/

@[expose] public section

namespace MixingOfAllOrders

open MeasureTheory Filter
open scoped Topology

/-! ## Products of numbers of absolute value at most 1 -/

section Products

variable {ι : Type*}

theorem abs_prod_le_one (s : Finset ι) {u : ι → ℝ} (hu : ∀ i, |u i| ≤ 1) :
    |∏ i ∈ s, u i| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact abs_one.le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    exact (mul_le_mul (hu a) ih (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem abs_prod_sub_prod_le_sum (s : Finset ι) {u v : ι → ℝ} (hu : ∀ i, |u i| ≤ 1)
    (hv : ∀ i, |v i| ≤ 1) : |∏ i ∈ s, u i - ∏ i ∈ s, v i| ≤ ∑ i ∈ s, |u i - v i| := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Finset.sum_empty, sub_self]
    exact abs_zero.le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 : u a * ∏ i ∈ s, u i - v a * ∏ i ∈ s, v i =
        u a * (∏ i ∈ s, u i - ∏ i ∈ s, v i) + (u a - v a) * ∏ i ∈ s, v i := by ring
    have h2 : |u a * (∏ i ∈ s, u i - ∏ i ∈ s, v i)| ≤ |∏ i ∈ s, u i - ∏ i ∈ s, v i| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hu a)
    have h3 : |(u a - v a) * ∏ i ∈ s, v i| ≤ |u a - v a| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_prod_le_one s hv)
    rw [h1]
    have h4 := abs_add_le (u a * (∏ i ∈ s, u i - ∏ i ∈ s, v i)) ((u a - v a) * ∏ i ∈ s, v i)
    linarith

theorem prod_ne_top_of_forall (s : Finset ι) {u : ι → ENNReal} (hu : ∀ i, u i ≠ ⊤) :
    ∏ i ∈ s, u i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ENNReal.one_ne_top
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact ENNReal.mul_ne_top (hu a) ih

theorem toReal_prod_eq (s : Finset ι) (u : ι → ENNReal) :
    (∏ i ∈ s, u i).toReal = ∏ i ∈ s, (u i).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ENNReal.toReal_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.toReal_mul, ih]

end Products

/-! ## Bounded functions on a probability space -/

section Bounded

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integrable_of_abs_le {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => hC x)

theorem abs_integral_le_of_abs_le {f : Ω → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ| ≤ C := by
  have h1 : ‖∫ x, f x ∂μ‖ ≤ C * μ.real Set.univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ fun x => hC x)
  rw [probReal_univ, mul_one] at h1
  exact h1

omit [IsProbabilityMeasure μ] in
theorem integral_comp_of_mp {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f : Ω → ℝ}
    (hf : Measurable f) : ∫ x, f (T x) ∂μ = ∫ x, f x ∂μ := by
  have h1 : ∫ y, f y ∂(Measure.map T μ) = ∫ x, f (T x) ∂μ :=
    integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hT.map_eq] at h1
  exact h1.symm

/-- The integral of a function of a label that takes finitely many values. -/
theorem integral_label {L : Type*} [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Finset L) {H : Ω → L} (hH : Measurable H) (hT : ∀ x, H x ∈ T) (W : L → ℝ) :
    ∫ x, W (H x) ∂μ = ∑ p ∈ T, μ.real (H ⁻¹' {p}) * W p := by
  classical
  have hm : ∀ p, MeasurableSet (H ⁻¹' {p}) := fun p => hH (measurableSet_singleton p)
  have h1 : ∀ x, W (H x) = ∑ p ∈ T, (H ⁻¹' {p}).indicator (fun _ => W p) x := by
    intro x
    have h2 : ∀ p ∈ T, p ≠ H x → (H ⁻¹' {p}).indicator (fun _ => W p) x = 0 := by
      intro p _ hp
      refine Set.indicator_of_notMem (fun h => hp ?_) _
      have h3 : H x ∈ ({p} : Set L) := h
      exact (Set.mem_singleton_iff.1 h3).symm
    have h3 : x ∈ H ⁻¹' {H x} := Set.mem_singleton (H x)
    have h4 := Finset.sum_eq_single_of_mem (H x) (hT x) h2
    rw [h4, Set.indicator_of_mem h3]
  calc ∫ x, W (H x) ∂μ = ∫ x, ∑ p ∈ T, (H ⁻¹' {p}).indicator (fun _ => W p) x ∂μ :=
        integral_congr_ae (ae_of_all _ h1)
    _ = ∑ p ∈ T, ∫ x, (H ⁻¹' {p}).indicator (fun _ => W p) x ∂μ :=
        integral_finsetSum _ fun p _ => (integrable_const (W p)).indicator (hm p)
    _ = ∑ p ∈ T, μ.real (H ⁻¹' {p}) * W p := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [integral_indicator_const (W p) (hm p), smul_eq_mul]

omit [IsProbabilityMeasure μ] in
/-- The integral of a product of indicator functions. -/
theorem integral_prod_indicator {k : ℕ} {s : Fin k → Ω → Ω} (hs : ∀ i, Measurable (s i))
    {A : Fin k → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    ∫ x, ∏ i, (A i).indicator (fun _ => (1 : ℝ)) (s i x) ∂μ = μ.real (⋂ i, s i ⁻¹' A i) := by
  have h1 : ∀ x, ∏ i, (A i).indicator (fun _ => (1 : ℝ)) (s i x) =
      (⋂ i, s i ⁻¹' A i).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ ⋂ i, s i ⁻¹' A i
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_eq_one fun i _ => ?_
      have h2 : s i x ∈ A i := Set.mem_iInter.1 hx i
      exact Set.indicator_of_mem h2 _
    · rw [Set.indicator_of_notMem hx]
      have h2 : ∃ i, s i x ∉ A i := by
        by_contra h3
        refine hx (Set.mem_iInter.2 fun i => ?_)
        by_contra h4
        exact h3 ⟨i, h4⟩
      obtain ⟨i, hi⟩ := h2
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  have h2 : MeasurableSet (⋂ i, s i ⁻¹' A i) := MeasurableSet.iInter fun i => hs i (hA i)
  refine (integral_congr_ae (ae_of_all μ h1)).trans ?_
  rw [integral_indicator_const (1 : ℝ) h2, smul_eq_mul, mul_one]

/-- The inequality of Cauchy and Schwarz in the form needed below. -/
theorem abs_integral_mul_le {Φ Θ : Ω → ℝ} (hΦ : Measurable Φ) (hΘ : Measurable Θ)
    (h1 : ∀ x, |Φ x| ≤ 1) {C : ℝ} (hC : ∀ x, |Θ x| ≤ C) {l : ℝ} (hl : 0 < l) :
    |∫ x, Φ x * Θ x ∂μ| ≤ ((∫ x, Θ x * Θ x ∂μ) / l + l) / 2 := by
  have hint : Integrable (fun x => Θ x * Θ x) μ :=
    integrable_of_abs_le (hΘ.fun_mul hΘ) (C := C * C) fun x => by
      rw [abs_mul]
      exact mul_le_mul (hC x) (hC x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))
  have hint' : Integrable (fun x => Φ x * Θ x) μ :=
    integrable_of_abs_le (hΦ.fun_mul hΘ) (C := C) fun x => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (h1 x)).trans (hC x)
  have h2 : ∫ x, (Θ x * Θ x * (1 / (2 * l)) + l / 2) ∂μ =
      ((∫ x, Θ x * Θ x ∂μ) / l + l) / 2 := by
    rw [integral_add (hint.mul_const _) (integrable_const _), integral_mul_const, integral_const,
      probReal_univ, one_smul]
    ring
  rw [← h2]
  refine abs_integral_le_integral_abs.trans
    (integral_mono hint'.abs ((hint.mul_const _).add (integrable_const _)) fun x => ?_)
  have h4 : |Φ x * Θ x| ≤ |Θ x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (h1 x)
  have h5 : |Θ x| ≤ Θ x * Θ x * (1 / (2 * l)) + l / 2 := by
    have h6 : |Θ x| * |Θ x| = Θ x * Θ x := abs_mul_abs_self _
    have h7 : l * (1 / (2 * l)) = 1 / 2 := by
      rw [mul_one_div, div_eq_div_iff (by positivity) two_ne_zero]
      ring
    have h8 : 0 ≤ (|Θ x| - l) ^ 2 * (1 / (2 * l)) := by positivity
    have h9 : (|Θ x| - l) ^ 2 * (1 / (2 * l)) = |Θ x| * |Θ x| * (1 / (2 * l)) -
        2 * |Θ x| * (l * (1 / (2 * l))) + l * (l * (1 / (2 * l))) := by ring
    rw [h7, h6] at h9
    linarith
  exact h4.trans h5

/-- 13.1 From sets to bounded functions. Proof. For a large integer `N` replace `f_i` by
`⌊N f_i⌋ / N`, which takes finitely many values. The integral of the product is then a finite sum
over the values, and all errors are at most `k / N`. -/
theorem tendsto_integral_prod_of_sets {k : ℕ} (s : ℕ → Fin k → Ω → Ω)
    (hs : ∀ b i, MeasurePreserving (s b i) μ μ)
    (h : ∀ A : Fin k → Set Ω, (∀ i, MeasurableSet (A i)) →
      Tendsto (fun b => μ (⋂ i, s b i ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i))))
    (f : Fin k → Ω → ℝ) (hf : ∀ i, Measurable (f i)) (hb : ∀ i x, |f i x| ≤ 1) :
    Tendsto (fun b => ∫ x, ∏ i, f i (s b i x) ∂μ) atTop (𝓝 (∏ i, ∫ x, f i x ∂μ)) := by
  classical
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) * (4 / ε))
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hkN : (k : ℝ) * (1 / N) ≤ ε / 4 := by
    have h1 : (k : ℝ) * (4 / ε) * (ε / 4) = k := by
      have h2 : ε * 4 ≠ 0 := mul_ne_zero (ne_of_gt hε) four_ne_zero
      rw [mul_assoc, div_mul_div_comm, mul_comm 4 ε, div_self h2, mul_one]
    have h2 := mul_le_mul_of_nonneg_right hN.le (by positivity : 0 ≤ ε / 4)
    rw [h1] at h2
    rw [mul_one_div, div_le_iff₀ hNpos]
    linarith
  -- the rounded values, as labels
  obtain ⟨c, hc⟩ : ∃ c : Fin k → Ω → ℤ, ∀ i y, c i y = ⌊(N : ℝ) * f i y⌋ :=
    ⟨fun i y => ⌊(N : ℝ) * f i y⌋, fun _ _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℤ → ℝ, ∀ z, w z = (z : ℝ) / N := ⟨fun z => (z : ℝ) / N, fun _ => rfl⟩
  have hcm : ∀ i, Measurable (c i) := fun i => by
    have h1 : c i = fun y => ⌊(N : ℝ) * f i y⌋ := funext (hc i)
    rw [h1]
    exact Int.measurable_floor.comp ((hf i).const_mul (N : ℝ))
  have hrange : ∀ i y, c i y ∈ Finset.Icc (-(N : ℤ)) N := by
    intro i y
    have h1 := abs_le.1 (hb i y)
    have h2 : -(N : ℝ) ≤ N * f i y := by
      have h3 := mul_le_mul_of_nonneg_left h1.1 hNpos.le
      linarith
    have h3 : (N : ℝ) * f i y ≤ N := by
      have h4 := mul_le_mul_of_nonneg_left h1.2 hNpos.le
      linarith
    rw [hc, Finset.mem_Icc]
    constructor
    · refine Int.le_floor.2 ?_
      push_cast
      exact h2
    · have h4 : (⌊(N : ℝ) * f i y⌋ : ℝ) ≤ N := (Int.floor_le _).trans h3
      exact_mod_cast h4
  have hw1 : ∀ i y, |w (c i y)| ≤ 1 := by
    intro i y
    have h1 := Finset.mem_Icc.1 (hrange i y)
    have h2 : -(N : ℝ) ≤ (c i y : ℝ) := by exact_mod_cast h1.1
    have h3 : (c i y : ℝ) ≤ N := by exact_mod_cast h1.2
    rw [hw, abs_div, abs_of_pos hNpos, div_le_one hNpos]
    exact abs_le.2 ⟨h2, h3⟩
  have hfw : ∀ i y, |f i y - w (c i y)| ≤ 1 / N := by
    intro i y
    have h1 : f i y - w (c i y) = ((N : ℝ) * f i y - c i y) / N := by
      rw [hw, sub_div, mul_div_cancel_left₀ _ hNpos.ne']
    have h2 := Int.floor_le ((N : ℝ) * f i y)
    have h3 := Int.lt_floor_add_one ((N : ℝ) * f i y)
    rw [← hc] at h2 h3
    rw [h1, abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hNpos.le
  have hwm : ∀ i, Measurable fun y => w (c i y) := fun i =>
    (Measurable.of_discrete (f := w)).comp (hcm i)
  -- the two errors
  have hsum : ∀ g : Fin k → ℝ, (∀ i, g i ≤ 1 / N) → ∑ i, g i ≤ (k : ℝ) * (1 / N) := fun g hg =>
    (Finset.sum_le_sum fun i _ => hg i).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hI : ∀ b, |∫ x, ∏ i, f i (s b i x) ∂μ - ∫ x, ∏ i, w (c i (s b i x)) ∂μ| ≤ ε / 4 := by
    intro b
    have h1 : Integrable (fun x => ∏ i, f i (s b i x)) μ :=
      integrable_of_abs_le
        (Finset.measurable_fun_prod _ fun i _ => (hf i).comp (hs b i).measurable)
        fun x => abs_prod_le_one _ fun i => hb i _
    have h2 : Integrable (fun x => ∏ i, w (c i (s b i x))) μ :=
      integrable_of_abs_le
        (Finset.measurable_fun_prod _ fun i _ => (hwm i).comp (hs b i).measurable)
        fun x => abs_prod_le_one _ fun i => hw1 i _
    rw [← integral_sub h1 h2]
    exact (abs_integral_le_of_abs_le fun x => (abs_prod_sub_prod_le_sum _ (fun i => hb i _)
      fun i => hw1 i _).trans (hsum _ fun i => hfw i _)).trans hkN
  have hL : |∏ i, ∫ x, f i x ∂μ - ∏ i, ∫ x, w (c i x) ∂μ| ≤ ε / 4 := by
    refine ((abs_prod_sub_prod_le_sum _ (fun i => abs_integral_le_of_abs_le (hb i))
      fun i => abs_integral_le_of_abs_le (hw1 i)).trans (hsum _ fun i => ?_)).trans hkN
    rw [← integral_sub (integrable_of_abs_le (hf i) (hb i)) (integrable_of_abs_le (hwm i) (hw1 i))]
    exact abs_integral_le_of_abs_le fun x => hfw i x
  -- the limit for the rounded functions
  have hlim : Tendsto (fun b => ∫ x, ∏ i, w (c i (s b i x)) ∂μ) atTop
      (𝓝 (∏ i, ∫ x, w (c i x) ∂μ)) := by
    let T : Fin k → Finset ℤ := fun _ => Finset.Icc (-(N : ℤ)) N
    have h1 : ∀ b, ∑ p ∈ Fintype.piFinset T,
        μ.real (⋂ i, s b i ⁻¹' (c i ⁻¹' {p i})) * ∏ i, w (p i) =
        ∫ x, ∏ i, w (c i (s b i x)) ∂μ := by
      intro b
      have h2 : Measurable fun x => fun i => c i (s b i x) :=
        Measurable.of_eval fun i => (hcm i).comp (hs b i).measurable
      have h3 := integral_label (μ := μ) (Fintype.piFinset T) h2
        (fun x => Fintype.mem_piFinset.2 fun i => hrange i _) fun p => ∏ i, w (p i)
      refine (Finset.sum_congr rfl fun p _ => ?_).trans h3.symm
      have h4 : (⋂ i, s b i ⁻¹' (c i ⁻¹' {p i})) = (fun x => fun i => c i (s b i x)) ⁻¹' {p} := by
        ext x
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
      rw [h4]
    have h5 : ∑ p ∈ Fintype.piFinset T, (∏ i, μ.real (c i ⁻¹' {p i})) * ∏ i, w (p i) =
        ∏ i, ∫ x, w (c i x) ∂μ := by
      have h6 : ∀ i, ∫ x, w (c i x) ∂μ = ∑ z ∈ T i, μ.real (c i ⁻¹' {z}) * w z := fun i =>
        integral_label (T i) (hcm i) (hrange i) w
      have h7 : ∏ i, ∫ x, w (c i x) ∂μ = ∏ i, ∑ z ∈ T i, μ.real (c i ⁻¹' {z}) * w z :=
        Finset.prod_congr rfl fun i _ => h6 i
      rw [h7, Finset.prod_univ_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.prod_mul_distrib.symm
    rw [← h5]
    refine Tendsto.congr h1 (tendsto_finsetSum _ fun p _ => Tendsto.mul_const _ ?_)
    have h7 : ∏ i, μ.real (c i ⁻¹' {p i}) = (∏ i, μ (c i ⁻¹' {p i})).toReal :=
      (toReal_prod_eq Finset.univ fun i => μ (c i ⁻¹' {p i})).symm
    rw [h7]
    exact (ENNReal.tendsto_toReal (prod_ne_top_of_forall _ fun i => measure_ne_top μ _)).comp
      (h (fun i => c i ⁻¹' {p i}) fun i => hcm i (measurableSet_singleton _))
  filter_upwards [Metric.tendsto_nhds.1 hlim (ε / 2) (by positivity)] with b hb'
  rw [Real.dist_eq] at hb' ⊢
  have h1 := abs_le.1 (hI b)
  have h2 := abs_le.1 hL
  have h3 := abs_lt.1 hb'
  exact abs_lt.2 ⟨by linarith [h1.1, h2.2, h3.1], by linarith [h1.2, h2.1, h3.2]⟩

end Bounded

/-! ## The shear -/

section Shear

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [MulAction G Ω]

/-- A convergent time moves a bounded function almost as its limit does. -/
theorem tendsto_integral_shift (hmp : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ)
    (hcont : ContinuousTime (fun (g : G) (x : Ω) => g • x) μ) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) {u : ℕ → G} {w : G} (hu : Tendsto u atTop (𝓝 w)) :
    Tendsto (fun b => ∫ y, |f (u b • y) - f (w • y)| ∂μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b => u b * w⁻¹) atTop (𝓝 1) := by
    have h2 := hu.mul_const w⁻¹
    rw [mul_inv_cancel] at h2
    exact h2
  have h2 : Tendsto (fun g : G => ∫ y, ‖((f (g • y) : ℝ) : ℂ) - ((f y : ℝ) : ℂ)‖ ∂μ) (𝓝 1) (𝓝 0) :=
    hcont.tendsto_integral_norm_sub hmp (f := fun y => ((f y : ℝ) : ℂ))
      (Complex.measurable_ofReal.comp hf) (C := 1) fun y =>
        (Complex.norm_real (f y)).le.trans (hb y)
  refine (h2.comp h1).congr fun b => ?_
  have h3 : ∫ y, |f ((u b * w⁻¹) • (w • y)) - f (w • y)| ∂μ =
      ∫ y, |f ((u b * w⁻¹) • y) - f y| ∂μ :=
    integral_comp_of_mp (hmp w) (f := fun y => |f ((u b * w⁻¹) • y) - f y|)
      (continuous_abs.measurable.comp ((hf.comp (hmp (u b * w⁻¹)).measurable).fun_sub hf))
  have h4 : ∀ y, ‖((f ((u b * w⁻¹) • y) : ℝ) : ℂ) - ((f y : ℝ) : ℂ)‖ =
      |f ((u b * w⁻¹) • y) - f y| := fun y => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h5 : ∀ y : Ω, |f ((u b * w⁻¹) • (w • y)) - f (w • y)| = |f (u b • y) - f (w • y)| :=
    fun y => by rw [smul_smul, inv_mul_cancel_right]
  exact ((integral_congr_ae (ae_of_all μ h4)).trans h3.symm).trans
    (integral_congr_ae (ae_of_all μ h5))

omit [IsTopologicalGroup G] in
/-- The lower orders of mixing, for bounded functions and for some of the places. -/
theorem tendsto_integral_prod_subset (hmp : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ)
    {k : ℕ} (hlow : ∀ j < k, ∀ a : ℕ → Fin j → G,
      (∀ p q, p ≠ q → Tendsto (fun b => a b p * (a b q)⁻¹) atTop (cocompact G)) →
      ∀ A : Fin j → Set Ω, (∀ i, MeasurableSet (A i)) →
        Tendsto (fun b => μ (⋂ i, (fun x => a b i • x) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i))))
    (a : ℕ → Fin k → G)
    (hfar : ∀ i j, i ≠ j → Tendsto (fun b => a b i * (a b j)⁻¹) atTop (cocompact G))
    (s : Finset (Fin k)) (hs : s.card < k) (f : Fin k → Ω → ℝ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i x, |f i x| ≤ 1) :
    Tendsto (fun b => ∫ x, ∏ i ∈ s, f i (a b i • x) ∂μ) atTop (𝓝 (∏ i ∈ s, ∫ x, f i x ∂μ)) := by
  let e : Fin s.card ≃ s := s.equivFin.symm
  have h1 : Tendsto (fun b => ∫ x, ∏ j, f (e j) (a b (e j) • x) ∂μ) atTop
      (𝓝 (∏ j, ∫ x, f (e j) x ∂μ)) :=
    tendsto_integral_prod_of_sets (fun b j x => a b (e j) • x) (fun b j => hmp _)
      (fun A hA => hlow s.card hs (fun b j => a b (e j))
        (fun p q hpq => hfar _ _ fun h => hpq (e.injective (Subtype.ext h))) A hA)
      (fun j => f (e j)) (fun j => hf _) fun j => hb _
  have h2 : ∀ F : Fin k → ℝ, ∏ j : Fin s.card, F (e j) = ∏ i ∈ s, F i := fun F =>
    (Equiv.prod_comp e fun i : s => F i).trans (Finset.prod_coe_sort s F)
  have h3 : ∏ j, ∫ x, f (e j) x ∂μ = ∏ i ∈ s, ∫ x, f i x ∂μ := h2 fun i => ∫ x, f i x ∂μ
  rw [h3] at h1
  exact h1.congr fun b => integral_congr_ae (ae_of_all μ fun x => h2 fun i => f i (a b i • x))

omit [IsTopologicalGroup G] in
/-- Mixing, for one bounded function and the powers of one element. -/
theorem tendsto_correlation (hmp : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ)
    (hmix : MixingAlong (fun (g : G) (x : Ω) => g • x) μ (cocompact G)) {f : Ω → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) {v : G}
    (hv : Tendsto (fun m : ℕ => v ^ m) atTop (cocompact G)) :
    Tendsto (fun m : ℕ => ∫ y, f y * f (v ^ m • y) ∂μ) atTop
      (𝓝 ((∫ y, f y ∂μ) * ∫ y, f y ∂μ)) := by
  let s : ℕ → Fin 2 → Ω → Ω := fun m => ![id, fun x => v ^ m • x]
  have hs : ∀ m i, MeasurePreserving (s m i) μ μ := fun m =>
    Fin.forall_fin_two.2 ⟨MeasurePreserving.id μ, hmp (v ^ m)⟩
  have hsets : ∀ A : Fin 2 → Set Ω, (∀ i, MeasurableSet (A i)) →
      Tendsto (fun m => μ (⋂ i, s m i ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i))) := by
    intro A hA
    rw [Fin.prod_univ_two]
    refine ((hmix (A 0) (A 1) (hA 0) (hA 1)).comp hv).congr fun m => congrArg μ ?_
    exact Set.ext fun x =>
      ⟨fun hx => Set.mem_iInter.2 (Fin.forall_fin_two.2 ⟨hx.1, hx.2⟩),
        fun hx => ⟨Set.mem_iInter.1 hx 0, Set.mem_iInter.1 hx 1⟩⟩
  have h1 := tendsto_integral_prod_of_sets s hs hsets (fun _ => f) (fun _ => hf) fun _ => hb
  rw [Fin.prod_univ_two] at h1
  refine h1.congr fun m => integral_congr_ae (ae_of_all μ fun y => ?_)
  exact Fin.prod_univ_two fun i => f (s m i y)

/-- The heart of 13.2: the case of functions one of which has integral 0. -/
theorem tendsto_zero_of_shear (hmp : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ)
    (hcont : ContinuousTime (fun (g : G) (x : Ω) => g • x) μ)
    (hmix : MixingAlong (fun (g : G) (x : Ω) => g • x) μ (cocompact G)) {k : ℕ}
    (hlow : ∀ j < k, ∀ a : ℕ → Fin j → G,
      (∀ p q, p ≠ q → Tendsto (fun b => a b p * (a b q)⁻¹) atTop (cocompact G)) →
      ∀ A : Fin j → Set Ω, (∀ i, MeasurableSet (A i)) →
        Tendsto (fun b => μ (⋂ i, (fun x => a b i • x) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i))))
    (a : ℕ → Fin k → G)
    (hfar : ∀ i j, i ≠ j → Tendsto (fun b => a b i * (a b j)⁻¹) atTop (cocompact G))
    (x : ℕ → G) (v : Fin k → G)
    (hv : ∀ i, Tendsto (fun b => a b i * x b * (a b i)⁻¹) atTop (𝓝 (v i)))
    (hpow : ∀ i, v i ≠ 1 → Tendsto (fun m : ℕ => v i ^ m) atTop (cocompact G))
    (hone : ∃ i, v i = 1) (f : Fin k → Ω → ℝ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i y, |f i y| ≤ 1) {i₀ : Fin k} (hi₀ : v i₀ ≠ 1) (h0 : ∫ y, f i₀ y ∂μ = 0) :
    Tendsto (fun b => ∫ y, ∏ i, f i (a b i • y) ∂μ) atTop (𝓝 0) := by
  classical
  have hfm : ∀ (g : G) i, Measurable fun y => f i (g • y) := fun g i =>
    (hf i).comp (hmp g).measurable
  have hfm2 : ∀ (g h : G) i, Measurable fun y => f i (g • h • y) := fun g h i =>
    (hfm g i).comp (hmp h).measurable
  have hff : ∀ i y z, |f i y * f i z| ≤ 1 := fun i y z => by
    rw [abs_mul]
    exact (mul_le_mul (hb i y) (hb i z) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  -- first step: for fixed `m` the shift by `x b ^ m` puts `v i ^ m` in front of `a b i`
  have happ : ∀ m : ℕ, Tendsto (fun b => |∫ y, ∏ i, f i (a b i • y) ∂μ -
      ∫ y, ∏ i, f i (v i ^ m • a b i • y) ∂μ|) atTop (𝓝 0) := by
    intro m
    obtain ⟨u, hu⟩ : ∃ u : ℕ → Fin k → G, ∀ b i, u b i = (a b i * x b * (a b i)⁻¹) ^ m :=
      ⟨fun b i => (a b i * x b * (a b i)⁻¹) ^ m, fun _ _ => rfl⟩
    have h1 : ∀ i, Tendsto (fun b => u b i) atTop (𝓝 (v i ^ m)) := fun i =>
      ((hv i).pow m).congr fun b => (hu b i).symm
    have h2 : Tendsto (fun b => ∑ i, ∫ y, |f i (u b i • y) - f i (v i ^ m • y)| ∂μ) atTop
        (𝓝 0) := by
      have h3 : Tendsto (fun b => ∑ i, ∫ y, |f i (u b i • y) - f i (v i ^ m • y)| ∂μ) atTop
          (𝓝 (∑ _i : Fin k, (0 : ℝ))) :=
        tendsto_finsetSum _ fun i _ => tendsto_integral_shift hmp hcont (hf i) (hb i) (h1 i)
      rw [Finset.sum_const_zero] at h3
      exact h3
    refine squeeze_zero (fun _ => abs_nonneg _) (fun b => ?_) h2
    have h4 : ∫ y, ∏ i, f i (a b i • y) ∂μ = ∫ y, ∏ i, f i (u b i • a b i • y) ∂μ := by
      refine (integral_comp_of_mp (hmp (x b ^ m)) (f := fun y => ∏ i, f i (a b i • y))
        (Finset.measurable_fun_prod _ fun i _ => hfm _ i)).symm.trans ?_
      refine integral_congr_ae (ae_of_all μ fun y => Finset.prod_congr rfl fun i _ => ?_)
      have h5 : a b i • x b ^ m • y = u b i • a b i • y := by
        rw [hu, conj_pow, smul_smul, smul_smul, inv_mul_cancel_right]
      exact congrArg (f i) h5
    have h5 : ∀ i, ∫ y, |f i (u b i • a b i • y) - f i (v i ^ m • a b i • y)| ∂μ =
        ∫ y, |f i (u b i • y) - f i (v i ^ m • y)| ∂μ := fun i =>
      integral_comp_of_mp (hmp (a b i)) (f := fun y => |f i (u b i • y) - f i (v i ^ m • y)|)
        (continuous_abs.measurable.comp ((hfm _ i).fun_sub (hfm _ i)))
    have h6 : Integrable (fun y => ∏ i, f i (u b i • a b i • y)) μ :=
      integrable_of_abs_le (Finset.measurable_fun_prod _ fun i _ => hfm2 _ _ i)
        fun y => abs_prod_le_one _ fun i => hb i _
    have h7 : Integrable (fun y => ∏ i, f i (v i ^ m • a b i • y)) μ :=
      integrable_of_abs_le (Finset.measurable_fun_prod _ fun i _ => hfm2 _ _ i)
        fun y => abs_prod_le_one _ fun i => hb i _
    have h8 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        Integrable (fun y => |f i (u b i • a b i • y) - f i (v i ^ m • a b i • y)|) μ := fun i _ =>
      ((integrable_of_abs_le (hfm2 _ _ i) fun y => hb i _).sub'
        (integrable_of_abs_le (hfm2 _ _ i) fun y => hb i _)).abs
    rw [h4, ← integral_sub h6 h7]
    calc |∫ y, (∏ i, f i (u b i • a b i • y) - ∏ i, f i (v i ^ m • a b i • y)) ∂μ|
        ≤ ∫ y, |∏ i, f i (u b i • a b i • y) - ∏ i, f i (v i ^ m • a b i • y)| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, ∑ i, |f i (u b i • a b i • y) - f i (v i ^ m • a b i • y)| ∂μ :=
          integral_mono (h6.sub' h7).abs (integrable_finsetSum _ h8) fun y =>
            abs_prod_sub_prod_le_sum _ (fun i => hb i _) fun i => hb i _
      _ = ∑ i, ∫ y, |f i (u b i • a b i • y) - f i (v i ^ m • a b i • y)| ∂μ :=
          integral_finsetSum _ h8
      _ = ∑ i, ∫ y, |f i (u b i • y) - f i (v i ^ m • y)| ∂μ := Finset.sum_congr rfl fun i _ => h5 i
  -- second step: the factors with `v i = 1` don't feel the shift
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin k), S = Finset.univ.filter fun i => v i ≠ 1 := ⟨_, rfl⟩
  have hiS : i₀ ∈ S := by
    rw [hS]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩
  have hcard : S.card < k := by
    obtain ⟨j, hj⟩ := hone
    have h1 : j ∉ S := by
      rw [hS]
      exact fun h => (Finset.mem_filter.1 h).2 hj
    have h2 := Finset.card_lt_univ_of_notMem h1
    rw [Fintype.card_fin] at h2
    exact h2
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → Ω → ℝ, ∀ b y, Φ b y =
      ∏ i ∈ Finset.univ.filter (fun i => ¬ v i ≠ 1), f i (a b i • y) :=
    ⟨fun b y => ∏ i ∈ Finset.univ.filter (fun i => ¬ v i ≠ 1), f i (a b i • y), fun _ _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℕ → ℕ → Ω → ℝ, ∀ b m y, Ψ b m y =
      ∏ i ∈ S, f i (v i ^ m • a b i • y) :=
    ⟨fun b m y => ∏ i ∈ S, f i (v i ^ m • a b i • y), fun _ _ _ => rfl⟩
  have hΦm : ∀ b, Measurable (Φ b) := fun b => by
    rw [funext (hΦ b)]
    exact Finset.measurable_fun_prod _ fun i _ => hfm _ i
  have hΨm : ∀ b m, Measurable (Ψ b m) := fun b m => by
    rw [funext (hΨ b m)]
    exact Finset.measurable_fun_prod _ fun i _ => hfm2 _ _ i
  have hΦ1 : ∀ b y, |Φ b y| ≤ 1 := fun b y => by
    rw [hΦ]
    exact abs_prod_le_one _ fun i => hb i _
  have hΨ1 : ∀ b m y, |Ψ b m y| ≤ 1 := fun b m y => by
    rw [hΨ]
    exact abs_prod_le_one _ fun i => hb i _
  have hΨΨ : ∀ b m m' y, |Ψ b m y * Ψ b m' y| ≤ 1 := fun b m m' y => by
    rw [abs_mul]
    exact (mul_le_mul (hΨ1 b m y) (hΨ1 b m' y) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hsplit : ∀ b m y, ∏ i, f i (v i ^ m • a b i • y) = Φ b y * Ψ b m y := by
    intro b m y
    rw [hΦ, hΨ, hS, mul_comm,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => v i ≠ 1)]
    refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i hi => ?_)
    have h1 : v i = 1 := not_not.1 (Finset.mem_filter.1 hi).2
    rw [h1, one_pow, one_smul]
  -- third step: the constants
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ 3 * η < ε := ⟨ε / 4, by positivity, by linarith⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / η ^ 2)
  have hη2 : 0 < η ^ 2 := by positivity
  have hMpos : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hM' : (M : ℝ) ≤ M ^ 2 * η ^ 2 := by
    have h1 : 1 < (M : ℝ) * η ^ 2 := (div_lt_iff₀ hη2).1 hM
    calc (M : ℝ) = M * 1 := (mul_one _).symm
      _ ≤ M * (M * η ^ 2) := mul_le_mul_of_nonneg_left h1.le hMpos.le
      _ = M ^ 2 * η ^ 2 := by ring
  obtain ⟨r, hr1, hR⟩ : ∃ r : ℕ, 0 < r ∧
      ∀ m, r ≤ m → |∫ y, f i₀ y * f i₀ (v i₀ ^ m • y) ∂μ| ≤ η ^ 2 := by
    have h1 := tendsto_correlation hmp hmix (hf i₀) (hb i₀) (hpow i₀ hi₀)
    rw [h0, mul_zero] at h1
    obtain ⟨R, hR⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h1 (η ^ 2) hη2)
    refine ⟨R + 1, Nat.succ_pos R, fun m hm => ?_⟩
    have h2 := hR m ((Nat.le_succ R).trans hm)
    rw [Real.dist_eq, sub_zero] at h2
    exact h2.le
  -- the limits of the correlations of `Ψ b (r * q)` and `Ψ b (r * q')`
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℝ, ∀ q q', c q q' =
      ∏ i ∈ S, ∫ y, f i (v i ^ (r * q) • y) * f i (v i ^ (r * q') • y) ∂μ :=
    ⟨fun q q' => ∏ i ∈ S, ∫ y, f i (v i ^ (r * q) • y) * f i (v i ^ (r * q') • y) ∂μ,
      fun _ _ => rfl⟩
  have hc1 : ∀ q q', |c q q'| ≤ 1 := fun q q' => by
    rw [hc]
    exact abs_prod_le_one _ fun i => abs_integral_le_of_abs_le fun y => hff i _ _
  have hlt : ∀ q q', q < q' →
      |∫ y, f i₀ (v i₀ ^ (r * q) • y) * f i₀ (v i₀ ^ (r * q') • y) ∂μ| ≤ η ^ 2 := by
    intro q q' hq
    have h1 : r * q' = r * (q' - q) + r * q := by rw [← mul_add, Nat.sub_add_cancel hq.le]
    have h2 : ∫ y, f i₀ (v i₀ ^ (r * q) • y) * f i₀ (v i₀ ^ (r * q') • y) ∂μ =
        ∫ y, f i₀ y * f i₀ (v i₀ ^ (r * (q' - q)) • y) ∂μ := by
      refine Eq.trans ?_ (integral_comp_of_mp (hmp (v i₀ ^ (r * q)))
        (f := fun y => f i₀ y * f i₀ (v i₀ ^ (r * (q' - q)) • y)) ((hf i₀).fun_mul (hfm _ i₀)))
      refine integral_congr_ae (ae_of_all μ fun y => ?_)
      have h3 : v i₀ ^ (r * q') • y = v i₀ ^ (r * (q' - q)) • v i₀ ^ (r * q) • y := by
        rw [h1, pow_add, mul_smul]
      exact congrArg (fun z => f i₀ (v i₀ ^ (r * q) • y) * f i₀ z) h3
    rw [h2]
    exact hR _ (Nat.le_mul_of_pos_right r (Nat.sub_pos_of_lt hq))
  have hc2 : ∀ q q', q ≠ q' → |c q q'| ≤ η ^ 2 := by
    intro q q' hq
    have h1 : |∫ y, f i₀ (v i₀ ^ (r * q) • y) * f i₀ (v i₀ ^ (r * q') • y) ∂μ| ≤ η ^ 2 := by
      rcases lt_or_gt_of_ne hq with h | h
      · exact hlt q q' h
      · have h2 : ∫ y, f i₀ (v i₀ ^ (r * q) • y) * f i₀ (v i₀ ^ (r * q') • y) ∂μ =
            ∫ y, f i₀ (v i₀ ^ (r * q') • y) * f i₀ (v i₀ ^ (r * q) • y) ∂μ :=
          integral_congr_ae (ae_of_all μ fun y => mul_comm _ _)
        rw [h2]
        exact hlt q' q h
    rw [hc, ← Finset.mul_prod_erase S _ hiS, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (abs_prod_le_one _ fun i => abs_integral_le_of_abs_le fun y => hff i _ _)).trans h1
  have hL : ∑ q ∈ Finset.range M, ∑ q' ∈ Finset.range M, c q q' ≤ M + M ^ 2 * η ^ 2 := by
    have h1 : ∀ q ∈ Finset.range M, ∑ q' ∈ Finset.range M, c q q' ≤ 1 + M * η ^ 2 := by
      intro q hq
      calc ∑ q' ∈ Finset.range M, c q q'
          ≤ ∑ q' ∈ Finset.range M, ((if q = q' then (1 : ℝ) else 0) + η ^ 2) := by
            refine Finset.sum_le_sum fun q' _ => ?_
            by_cases h : q = q'
            · rw [ite_eq_left h]
              linarith [(abs_le.1 (hc1 q q')).2]
            · rw [ite_eq_right h]
              linarith [(abs_le.1 (hc2 q q' h)).2]
        _ = 1 + M * η ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hq, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
    refine (Finset.sum_le_sum h1).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hJ : Tendsto (fun b => ∑ q ∈ Finset.range M, ∑ q' ∈ Finset.range M,
      ∫ y, Ψ b (r * q) y * Ψ b (r * q') y ∂μ) atTop
      (𝓝 (∑ q ∈ Finset.range M, ∑ q' ∈ Finset.range M, c q q')) := by
    refine tendsto_finsetSum _ fun q _ => tendsto_finsetSum _ fun q' _ => ?_
    have h1 := tendsto_integral_prod_subset hmp hlow a hfar S hcard
      (fun i y => f i (v i ^ (r * q) • y) * f i (v i ^ (r * q') • y))
      (fun i => (hfm _ i).fun_mul (hfm _ i)) fun i y => hff i _ _
    rw [hc]
    refine h1.congr fun b => integral_congr_ae (ae_of_all μ fun y => ?_)
    have h2 : Ψ b (r * q) y * Ψ b (r * q') y =
        ∏ i ∈ S, f i (v i ^ (r * q) • a b i • y) * f i (v i ^ (r * q') • a b i • y) := by
      rw [hΨ, hΨ]
      exact Finset.prod_mul_distrib.symm
    exact h2.symm
  have hJev : ∀ᶠ b in atTop, ∑ q ∈ Finset.range M, ∑ q' ∈ Finset.range M,
      ∫ y, Ψ b (r * q) y * Ψ b (r * q') y ∂μ < 3 * (M ^ 2 * η ^ 2) := by
    refine hJ.eventually_lt_const (lt_of_le_of_lt hL ?_)
    have h1 : 0 < (M : ℝ) ^ 2 * η ^ 2 := by positivity
    linarith
  have hAev : ∀ᶠ b in atTop, ∀ q ∈ Finset.range M,
      |∫ y, ∏ i, f i (a b i • y) ∂μ - ∫ y, Φ b y * Ψ b (r * q) y ∂μ| ≤ η := by
    refine (eventually_all_finset (Finset.range M)).2 fun q _ => ?_
    refine ((happ (r * q)).eventually_le_const hη).mono fun b hb' => ?_
    have h1 : ∫ y, ∏ i, f i (v i ^ (r * q) • a b i • y) ∂μ = ∫ y, Φ b y * Ψ b (r * q) y ∂μ :=
      integral_congr_ae (ae_of_all μ fun y => hsplit b (r * q) y)
    rw [← h1]
    exact hb'
  -- last step: the mean over `q`, and Cauchy and Schwarz
  filter_upwards [hJev, hAev] with b hJb hAb
  rw [Real.dist_eq, sub_zero]
  have hΦΨ : ∀ q ∈ Finset.range M, Integrable (fun y => Φ b y * Ψ b (r * q) y) μ := fun q _ =>
    integrable_of_abs_le ((hΦm b).fun_mul (hΨm b _)) (C := 1) fun y => by
      rw [abs_mul]
      exact (mul_le_mul (hΦ1 b y) (hΨ1 b _ y) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hint : ∀ q q', Integrable (fun y => Ψ b (r * q) y * Ψ b (r * q') y) μ := fun q q' =>
    integrable_of_abs_le ((hΨm b _).fun_mul (hΨm b _)) fun y => hΨΨ b _ _ y
  have h1 : ∑ q ∈ Finset.range M, ∫ y, Φ b y * Ψ b (r * q) y ∂μ =
      ∫ y, Φ b y * ∑ q ∈ Finset.range M, Ψ b (r * q) y ∂μ := by
    rw [← integral_finsetSum _ hΦΨ]
    exact integral_congr_ae (ae_of_all μ fun y => (Finset.mul_sum _ _ _).symm)
  have h2 : ∫ y, (∑ q ∈ Finset.range M, Ψ b (r * q) y) * ∑ q ∈ Finset.range M, Ψ b (r * q) y ∂μ =
      ∑ q ∈ Finset.range M, ∑ q' ∈ Finset.range M, ∫ y, Ψ b (r * q) y * Ψ b (r * q') y ∂μ := by
    calc ∫ y, (∑ q ∈ Finset.range M, Ψ b (r * q) y) * ∑ q ∈ Finset.range M, Ψ b (r * q) y ∂μ
        = ∫ y, ∑ q ∈ Finset.range M, ∑ q' ∈ Finset.range M,
            Ψ b (r * q) y * Ψ b (r * q') y ∂μ :=
          integral_congr_ae (ae_of_all μ fun y => Finset.sum_mul_sum _ _ _ _)
      _ = ∑ q ∈ Finset.range M, ∫ y, ∑ q' ∈ Finset.range M,
            Ψ b (r * q) y * Ψ b (r * q') y ∂μ :=
          integral_finsetSum _ fun q _ => integrable_finsetSum _ fun q' _ => hint q q'
      _ = _ := Finset.sum_congr rfl fun q _ => integral_finsetSum _ fun q' _ => hint q q'
  have h3 : |∫ y, Φ b y * ∑ q ∈ Finset.range M, Ψ b (r * q) y ∂μ| ≤
      ((∫ y, (∑ q ∈ Finset.range M, Ψ b (r * q) y) * ∑ q ∈ Finset.range M, Ψ b (r * q) y ∂μ) /
        (M * η) + M * η) / 2 := abs_integral_mul_le (hΦm b)
    (Finset.measurable_fun_sum (Finset.range M) fun q _ => hΨm b (r * q)) (hΦ1 b) (C := M)
    (fun y => (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun q _ => hΨ1 b (r * q) y).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one])))
    (l := M * η) (by positivity)
  rw [h2, ← h1] at h3
  have h4 : (∑ q ∈ Finset.range M, ∑ q' ∈ Finset.range M,
      ∫ y, Ψ b (r * q) y * Ψ b (r * q') y ∂μ) / (M * η) ≤ 3 * (M * η) := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ 3 * ((M : ℝ) ^ 2 * η ^ 2) := hJb.le
      _ = 3 * (M * η) * (M * η) := by ring
  have h5 : (M : ℝ) * ∫ y, ∏ i, f i (a b i • y) ∂μ =
      ∑ q ∈ Finset.range M, (∫ y, ∏ i, f i (a b i • y) ∂μ - ∫ y, Φ b y * Ψ b (r * q) y ∂μ) +
        ∑ q ∈ Finset.range M, ∫ y, Φ b y * Ψ b (r * q) y ∂μ := by
    rw [Finset.sum_sub_distrib, sub_add_cancel, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h6 : |∑ q ∈ Finset.range M,
      (∫ y, ∏ i, f i (a b i • y) ∂μ - ∫ y, Φ b y * Ψ b (r * q) y ∂μ)| ≤ M * η :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hAb).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
  have h7 : (M : ℝ) * |∫ y, ∏ i, f i (a b i • y) ∂μ| ≤ M * (3 * η) := by
    calc (M : ℝ) * |∫ y, ∏ i, f i (a b i • y) ∂μ|
        = |(M : ℝ) * ∫ y, ∏ i, f i (a b i • y) ∂μ| := by rw [abs_mul, abs_of_pos hMpos]
      _ ≤ M * η + ((3 * (M * η) + M * η) / 2) := by
          rw [h5]
          refine (abs_add_le _ _).trans (add_le_add h6 (h3.trans ?_))
          linarith
      _ = M * (3 * η) := by ring
  exact (le_of_mul_le_mul_left h7 hMpos).trans_lt hηε

/-- 13.2 **The shear.** `x b` is a time that the places `a b i` turn into `v i`, in the limit. Some
`v i` are 1, the powers of the others go far away, and there are some of both kinds. If all lower
orders of mixing hold, then the order `k` holds along `a`. Proof.
Let `S = {i | v i ≠ 1}`, so `0 < |S| < k`, and `i₀ ∈ S`. It is enough to show `I b = ∫ ∏ f_i (a_i x)
→ 0` for `|f_i| ≤ 1` and `∫ f_(i₀) = 0`; the difference to the general case is a product of `k - 1`
functions. For fixed `m` replace `x` by `x_b ^ m x`: as `a_i x_b ^ m = (a_i x_b a_i⁻¹) ^ m a_i`,
continuity gives `I b = ∫ ∏_(i ∈ S) f_i (v_i ^ m a_i x) ∏_(i ∉ S) f_i (a_i x) + o(1)`.
Take the mean over `m = 0, r, 2r, ..., (M - 1) r`. By Cauchy and Schwarz `|I b|² ≤ J b + o(1)` with
`J b = M⁻² ∑_(m, m') ∫ ∏_(i ∈ S) (f_i (v_i ^ m ·) f_i (v_i ^ m' ·)) (a_i x)`.
As `|S| < k`, the lower orders give `lim J b = M⁻² ∑_(m, m') ∏_(i ∈ S) ∫ f_i (v_i ^ m ·) f_i (v_i ^
m' ·)`. The terms with `m = m'` are at most 1. For `m ≠ m'` the factor of `i₀` is `∫ f (v ^ (m - m')
·) f`, and that is small if `r` is large, by mixing. So `lim sup |I b|² ≤ 1 / M + η`. -/
theorem tendsto_of_shear (hmp : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ)
    (hcont : ContinuousTime (fun (g : G) (x : Ω) => g • x) μ)
    (hmix : MixingAlong (fun (g : G) (x : Ω) => g • x) μ (cocompact G)) {k : ℕ}
    (hlow : ∀ j < k, ∀ a : ℕ → Fin j → G,
      (∀ p q, p ≠ q → Tendsto (fun b => a b p * (a b q)⁻¹) atTop (cocompact G)) →
      ∀ A : Fin j → Set Ω, (∀ i, MeasurableSet (A i)) →
        Tendsto (fun b => μ (⋂ i, (fun x => a b i • x) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i))))
    (a : ℕ → Fin k → G)
    (hfar : ∀ i j, i ≠ j → Tendsto (fun b => a b i * (a b j)⁻¹) atTop (cocompact G))
    (x : ℕ → G) (v : Fin k → G)
    (hv : ∀ i, Tendsto (fun b => a b i * x b * (a b i)⁻¹) atTop (𝓝 (v i)))
    (hpow : ∀ i, v i ≠ 1 → Tendsto (fun m : ℕ => v i ^ m) atTop (cocompact G))
    (hone : ∃ i, v i = 1) (hne : ∃ i, v i ≠ 1)
    {A : Fin k → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun b => μ (⋂ i, (fun x => a b i • x) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i))) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨f, hfdef⟩ : ∃ f : Fin k → Ω → ℝ, ∀ i, f i = (A i).indicator fun _ => (1 : ℝ) :=
    ⟨fun i => (A i).indicator fun _ => (1 : ℝ), fun _ => rfl⟩
  have hf : ∀ i, Measurable (f i) := fun i => by
    rw [hfdef]
    exact measurable_const.indicator (hA i)
  have hf01 : ∀ i y, 0 ≤ f i y ∧ f i y ≤ 1 := by
    intro i y
    rw [hfdef]
    by_cases hy : y ∈ A i
    · rw [Set.indicator_of_mem hy]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [Set.indicator_of_notMem hy]
      exact ⟨le_rfl, zero_le_one⟩
  have hb : ∀ i y, |f i y| ≤ 1 := fun i y =>
    abs_le.2 ⟨by linarith [(hf01 i y).1], (hf01 i y).2⟩
  have hint : ∀ i, ∫ y, f i y ∂μ = μ.real (A i) := fun i => by
    rw [hfdef, integral_indicator_const (1 : ℝ) (hA i), smul_eq_mul, mul_one]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = μ.real (A i₀) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact measureReal_nonneg
  have ht1 : t ≤ 1 := by
    rw [← hint] at ht
    rw [ht]
    exact (abs_le.1 (abs_integral_le_of_abs_le (hb i₀))).2
  -- subtract the mean of the function at the place `i₀`
  obtain ⟨F, hF⟩ : ∃ F : Fin k → Ω → ℝ, ∀ i y, F i y = if i = i₀ then f i y - t else f i y :=
    ⟨fun i y => if i = i₀ then f i y - t else f i y, fun _ _ => rfl⟩
  have hF0 : ∀ y, F i₀ y = f i₀ y - t := fun y => by rw [hF, ite_eq_left rfl]
  have hF1 : ∀ i, i ≠ i₀ → F i = f i := fun i hi => funext fun y => by rw [hF, ite_eq_right hi]
  have hFm : ∀ i, Measurable (F i) := by
    intro i
    by_cases hi : i = i₀
    · rw [hi, funext hF0]
      exact (hf i₀).fun_sub measurable_const
    · rw [hF1 i hi]
      exact hf i
  have hFb : ∀ i y, |F i y| ≤ 1 := by
    intro i y
    by_cases hi : i = i₀
    · rw [hi, hF0]
      exact abs_le.2 ⟨by linarith [(hf01 i₀ y).1], by linarith [(hf01 i₀ y).2]⟩
    · rw [hF1 i hi]
      exact hb i y
  have hFint : ∫ y, F i₀ y ∂μ = 0 := by
    have h1 : ∫ y, F i₀ y ∂μ = ∫ y, (f i₀ y - t) ∂μ := integral_congr_ae (ae_of_all μ hF0)
    rw [h1, integral_sub (integrable_of_abs_le (hf i₀) (hb i₀)) (integrable_const t), hint,
      integral_const, probReal_univ, one_smul, ht, sub_self]
  have h1 := tendsto_zero_of_shear hmp hcont hmix hlow a hfar x v hv hpow hone F hFm hFb hi₀ hFint
  have hcard : (Finset.univ.erase i₀).card < k := by
    have h2 := Finset.card_lt_univ_of_notMem (Finset.notMem_erase i₀ Finset.univ)
    rw [Fintype.card_fin] at h2
    exact h2
  have h2 := tendsto_integral_prod_subset hmp hlow a hfar (Finset.univ.erase i₀) hcard f hf hb
  have hsplit : ∀ b y, ∏ i, f i (a b i • y) =
      ∏ i, F i (a b i • y) + t * ∏ i ∈ Finset.univ.erase i₀, f i (a b i • y) := by
    intro b y
    rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (a b i • y)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i => F i (a b i • y)) (Finset.mem_univ i₀)]
    have h3 : ∏ i ∈ Finset.univ.erase i₀, F i (a b i • y) =
        ∏ i ∈ Finset.univ.erase i₀, f i (a b i • y) :=
      Finset.prod_congr rfl fun i hi => congrFun (hF1 i (Finset.ne_of_mem_erase hi)) _
    rw [h3, hF0]
    ring
  have hfm : ∀ (g : G) i, Measurable fun y => f i (g • y) := fun g i =>
    (hf i).comp (hmp g).measurable
  have hFm' : ∀ (g : G) i, Measurable fun y => F i (g • y) := fun g i =>
    (hFm i).comp (hmp g).measurable
  have h3 : ∀ b, ∫ y, ∏ i, F i (a b i • y) ∂μ +
      t * ∫ y, ∏ i ∈ Finset.univ.erase i₀, f i (a b i • y) ∂μ =
      μ.real (⋂ i, (fun x => a b i • x) ⁻¹' A i) := by
    intro b
    have h4 : Integrable (fun y => ∏ i, F i (a b i • y)) μ :=
      integrable_of_abs_le (Finset.measurable_fun_prod _ fun i _ => hFm' _ i)
        fun y => abs_prod_le_one _ fun i => hFb i _
    have h5 : Integrable (fun y => ∏ i ∈ Finset.univ.erase i₀, f i (a b i • y)) μ :=
      integrable_of_abs_le (Finset.measurable_fun_prod _ fun i _ => hfm _ i)
        fun y => abs_prod_le_one _ fun i => hb i _
    rw [← integral_prod_indicator (s := fun i y => a b i • y) (fun i => (hmp _).measurable) hA,
      ← integral_const_mul, ← integral_add h4 (h5.const_mul t)]
    refine integral_congr_ae (ae_of_all μ fun y => (hsplit b y).symm.trans ?_)
    exact Finset.prod_congr rfl fun i _ => congrFun (hfdef i) _
  have h4 : ∏ i, μ.real (A i) = 0 + t * ∏ i ∈ Finset.univ.erase i₀, ∫ y, f i y ∂μ := by
    rw [zero_add, ← Finset.mul_prod_erase Finset.univ (fun i => μ.real (A i)) (Finset.mem_univ i₀),
      ht]
    exact congrArg (μ.real (A i₀) * ·) (Finset.prod_congr rfl fun i _ => (hint i).symm)
  have h5 : Tendsto (fun b => μ.real (⋂ i, (fun x => a b i • x) ⁻¹' A i)) atTop
      (𝓝 (∏ i, μ.real (A i))) := by
    rw [h4]
    exact (h1.add (h2.const_mul t)).congr h3
  have h6 : ∏ i, μ.real (A i) = (∏ i, μ (A i)).toReal :=
    (toReal_prod_eq Finset.univ fun i => μ (A i)).symm
  rw [h6] at h5
  exact (ENNReal.tendsto_toReal_iff (fun b => measure_ne_top μ _)
    (prod_ne_top_of_forall _ fun i => measure_ne_top μ _)).1 h5

end Shear

end MixingOfAllOrders
