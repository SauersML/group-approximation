import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.TietzeExtension
import GroupApproximation.KExclusion.Equilibrium.Rows

/-!
# A random motion on a compact set has a law that stays

`X` is a space of states, `W` a space of clocks with a law `P`, and `G t (x, w)` is the state at the
time `t`, if the start is `x` and the clocks show `w`.  A `Motion` on a set `Q` of states stays in
`Q`, its means depend continuously on the start in `Q` and on the time, and after the time `s` it
goes on like a new motion with fresh clocks.

`Motion.exists_still`: let `Q` be compact, let `S` be a symmetry of the motion, and let the start
have a law `μ` on `Q` that `S` keeps.  Then there is a law `ν` on `Q` that the motion and `S` keep,
and every bound on the mean of a bounded continuous function that holds at all times for the start
`μ` holds for `ν`, too.

*Proof* (N. Kryloff and N. Bogoliouboff).  Take the mean of the laws at the times `j / 2 ^ n`,
`j < 4 ^ n`, and a limit `ν` of these means.  To wait for the time `k / 2 ^ m` moves the list of
times by `k * 2 ^ (n - m)` places, which is little compared with `4 ^ n`.  So `ν` stays the same at
these times, and by continuity at all times.  Averages over a continuous time are not needed, so
nothing has to be measurable in the time.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace GroupApproximation.KExclusion.Equilibrium

/-! ### Motions -/

variable {X W : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace W]

/-- A random motion on the set `Q`: the state at the time `t` is `G t (x, w)`, if the start is `x`
and the clocks show `w`.  The clocks have the law `P`. -/
structure Motion (P : Measure W) (Q : Set X) (G : ℝ≥0 → X × W → X) : Prop where
  measurable : ∀ t, Measurable (G t)
  /-- The motion stays in `Q`. -/
  mem : ∀ t, ∀ x ∈ Q, ∀ᵐ w ∂P, G t (x, w) ∈ Q
  /-- The means depend continuously on the start. -/
  cont : ∀ t, ∀ f : X →ᵇ ℝ, ContinuousOn (fun x ↦ ∫ w, f (G t (x, w)) ∂P) Q
  /-- The means depend continuously on the time. -/
  time : ∀ x ∈ Q, ∀ f : X →ᵇ ℝ, Continuous fun t ↦ ∫ w, f (G t (x, w)) ∂P
  /-- After the time `s` the motion goes on with fresh clocks. -/
  add : ∀ s t, ∀ x ∈ Q, ∀ f : X →ᵇ ℝ,
    ∫ w, f (G (s + t) (x, w)) ∂P = ∫ w, ∫ w', f (G t (G s (x, w), w')) ∂P ∂P

/-- The law at the time `t`, if the start has the law `μ` and is independent of the clocks. -/
noncomputable def lawAt (μ : Measure X) (P : Measure W) (G : ℝ≥0 → X × W → X) (t : ℝ≥0) :
    Measure X :=
  (μ.prod P).map (G t)

namespace Motion

variable {P : Measure W} [IsProbabilityMeasure P] {Q : Set X} {G : ℝ≥0 → X × W → X}

omit [PolishSpace X] [BorelSpace X] in
theorem isProbabilityMeasure_lawAt (h : Motion P Q G) (μ : Measure X) [IsProbabilityMeasure μ]
    (t : ℝ≥0) : IsProbabilityMeasure (lawAt μ P G t) :=
  Measure.isProbabilityMeasure_map (h.measurable t).aemeasurable

omit [PolishSpace X] [BorelSpace X] in
theorem stronglyMeasurable_mean (h : Motion P Q G) (t : ℝ≥0) {g : X → ℝ}
    (hg : StronglyMeasurable g) : StronglyMeasurable fun x ↦ ∫ w, g (G t (x, w)) ∂P :=
  (hg.comp_measurable (h.measurable t)).integral_prod_right'

omit [BorelSpace X] in
/-- The mean at the time `t` is the mean over the start of the mean over the clocks. -/
theorem integral_lawAt (h : Motion P Q G) (μ : Measure X) [IsProbabilityMeasure μ] (t : ℝ≥0)
    {g : X → ℝ} (hg : StronglyMeasurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    ∫ y, g y ∂lawAt μ P G t = ∫ x, ∫ w, g (G t (x, w)) ∂P ∂μ := by
  have hi : Integrable (fun z : X × W ↦ g (G t z)) (μ.prod P) :=
    integrable_of_abs_le (hg.comp_measurable (h.measurable t)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ hC (G t z))
  rw [lawAt, integral_map (h.measurable t).aemeasurable hg.aestronglyMeasurable]
  exact integral_prod _ hi

omit [PolishSpace X] in
theorem lawAt_compl (h : Motion P Q G) (hQ : IsClosed Q) {μ : Measure X} (hμ : μ Qᶜ = 0)
    (t : ℝ≥0) : lawAt μ P G t Qᶜ = 0 := by
  have hm : MeasurableSet Qᶜ := hQ.measurableSet.compl
  rw [lawAt, Measure.map_apply (h.measurable t) hm,
    Measure.measure_prod_null (h.measurable t hm)]
  filter_upwards [ae_mem_of_compl_null hμ] with x hx
  exact measure_eq_zero_iff_ae_notMem.2 ((h.mem t x hx).mono fun w hw ↦ notMem_compl_iff.2 hw)

/-- To wait for the time `s + t` is to wait for `s` and then for `t`. -/
theorem integral_lawAt_add (h : Motion P Q G) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : μ Qᶜ = 0) (s t : ℝ≥0) (f : X →ᵇ ℝ) :
    ∫ y, f y ∂lawAt μ P G (s + t) = ∫ y, ∫ w, f (G t (y, w)) ∂P ∂lawAt μ P G s := by
  have hf := f.continuous.stronglyMeasurable
  have hb : ∀ x, |f x| ≤ ‖f‖ := fun x ↦ f.norm_coe_le_norm x
  rw [h.integral_lawAt μ (s + t) hf hb, h.integral_lawAt μ s (h.stronglyMeasurable_mean t hf)
    (C := ‖f‖) fun x ↦ abs_integral_le_of_abs_le fun w ↦ hb _]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_of_compl_null hμ] with x hx
  exact h.add s t x hx f

omit [BorelSpace X] in
/-- On `Q` the mean at the time `t` is a bounded continuous function of the start. -/
theorem exists_extension (h : Motion P Q G) (hQ : IsClosed Q) (t : ℝ≥0) (f : X →ᵇ ℝ) :
    ∃ g : X →ᵇ ℝ, ∀ x ∈ Q, g x = ∫ w, f (G t (x, w)) ∂P := by
  let g₀ : Q →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Q ↦ ∫ w, f (G t ((x : X), w)) ∂P)
    (continuousOn_iff_continuous_restrict.1 (h.cont t f)) ‖f‖
    fun x ↦ abs_integral_le_of_abs_le fun w ↦ f.norm_coe_le_norm _
  obtain ⟨g, -, hg⟩ :=
    g₀.exists_extension_norm_eq_of_isClosedEmbedding hQ.isClosedEmbedding_subtypeVal
  exact ⟨g, fun x hx ↦ congrFun hg ⟨x, hx⟩⟩

end Motion

/-! ### The mean of finitely many laws -/

/-- The mean of the first `N` laws. -/
noncomputable def average (m : ℕ → Measure X) (N : ℕ) : Measure X :=
  (N : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range N, m j

omit [TopologicalSpace X] [PolishSpace X] [BorelSpace X] in
theorem isProbabilityMeasure_average {m : ℕ → Measure X} (hm : ∀ j, IsProbabilityMeasure (m j))
    {N : ℕ} (hN : N ≠ 0) : IsProbabilityMeasure (average m N) := by
  refine ⟨?_⟩
  rw [average, Measure.smul_apply, Measure.finsetSum_apply,
    Finset.sum_congr rfl fun j _ ↦ (hm j).measure_univ, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hN) (ENNReal.natCast_ne_top N)

omit [TopologicalSpace X] [PolishSpace X] [BorelSpace X] in
theorem average_null {m : ℕ → Measure X} {s : Set X} (hm : ∀ j, m j s = 0) (N : ℕ) :
    average m N s = 0 := by
  rw [average, Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_eq_zero fun j _ ↦ hm j,
    smul_zero]

omit [TopologicalSpace X] [PolishSpace X] [BorelSpace X] in
theorem integral_average {m : ℕ → Measure X} {g : X → ℝ} (hg : ∀ j, Integrable g (m j)) (N : ℕ) :
    ∫ x, g x ∂average m N = (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ∫ x, g x ∂m j := by
  rw [average, integral_smul_measure, integral_finsetSum_measure fun j _ ↦ hg j,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

/-- Moving a list of numbers by `r` places changes the sum of the first `N` of them by at most `2 r`
times their bound. -/
theorem abs_sum_shift_sub_le {a : ℕ → ℝ} {C : ℝ} (ha : ∀ j, |a j| ≤ C) (N r : ℕ) :
    |∑ j ∈ Finset.range N, a (j + r) - ∑ j ∈ Finset.range N, a j| ≤ 2 * r * C := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : ∑ j ∈ Finset.range N, a (j + (r + 1)) - ∑ j ∈ Finset.range N, a (j + r) =
        a (N + r) - a (0 + r) := by
      rw [← Finset.sum_sub_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
        (Finset.sum_range_sub (fun j ↦ a (j + r)) N)
      have h2 : j + (r + 1) = j + 1 + r := by omega
      rw [h2]
    have h2 := abs_le.1 (ha (N + r))
    have h3 := abs_le.1 (ha (0 + r))
    have h4 := abs_le.1 ih
    rw [abs_le]
    push_cast
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-! ### Averages over the time -/

/-- The mean of the laws at the times `j / 2 ^ n`, `j < 4 ^ n`. -/
noncomputable def timeAverage (μ : Measure X) (P : Measure W) (G : ℝ≥0 → X × W → X) (n : ℕ) :
    Measure X :=
  average (fun j ↦ lawAt μ P G ((j : ℝ≥0) / 2 ^ n)) (4 ^ n)

namespace Motion

variable {P : Measure W} [IsProbabilityMeasure P] {Q : Set X} {G : ℝ≥0 → X × W → X}

/-- The averages hardly change if one waits for the time `k / 2 ^ m`. -/
theorem abs_timeAverage_sub_le (h : Motion P Q G) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : μ Qᶜ = 0) (f : X →ᵇ ℝ) (k : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    |∫ y, ∫ w, f (G ((k : ℝ≥0) / 2 ^ m) (y, w)) ∂P ∂timeAverage μ P G n -
      ∫ y, f y ∂timeAverage μ P G n| ≤ 2 * k * ‖f‖ * (2⁻¹ : ℝ) ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hl := h.isProbabilityMeasure_lawAt μ
  have hf := f.continuous.stronglyMeasurable
  have hb : ∀ x, |f x| ≤ ‖f‖ := fun x ↦ f.norm_coe_le_norm x
  let a : ℕ → ℝ := fun j ↦ ∫ y, f y ∂lawAt μ P G ((j : ℝ≥0) / 2 ^ (m + d))
  have ha : ∀ j, |a j| ≤ ‖f‖ := fun j ↦ abs_integral_le_of_abs_le hb
  have h1 : ∫ y, f y ∂timeAverage μ P G (m + d) =
      ((4 ^ (m + d) : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (4 ^ (m + d)), a j :=
    integral_average (fun j ↦ integrable_of_abs_le hf.aestronglyMeasurable
      (Eventually.of_forall hb)) _
  have h2 : ∫ y, ∫ w, f (G ((k : ℝ≥0) / 2 ^ m) (y, w)) ∂P ∂timeAverage μ P G (m + d) =
      ((4 ^ (m + d) : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (4 ^ (m + d)), a (j + k * 2 ^ d) := by
    refine (integral_average (fun j ↦ integrable_of_abs_le (C := ‖f‖)
      (h.stronglyMeasurable_mean _ hf).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ abs_integral_le_of_abs_le fun w ↦ hb _)) _).trans ?_
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    have ht : (j : ℝ≥0) / 2 ^ (m + d) + (k : ℝ≥0) / 2 ^ m =
        ((j + k * 2 ^ d : ℕ) : ℝ≥0) / 2 ^ (m + d) := by
      push_cast
      rw [add_div, pow_add, mul_div_mul_right _ _ (pow_ne_zero d two_ne_zero)]
    exact (h.integral_lawAt_add hμ _ _ f).symm.trans
      (congrArg (fun s ↦ ∫ y, f y ∂lawAt μ P G s) ht)
  have hc : (0 : ℝ) ≤ ((4 ^ (m + d) : ℕ) : ℝ)⁻¹ := by positivity
  rw [h1, h2, ← mul_sub, abs_mul, abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left (abs_sum_shift_sub_le ha _ _) hc).trans ?_
  have h3 : ((4 ^ (m + d) : ℕ) : ℝ) = 2 ^ (m + d) * 2 ^ (m + d) := by
    push_cast
    rw [← mul_pow]
    norm_num
  have h4 : (2 : ℝ) ^ d * (2 ^ (m + d))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (pow_pos two_pos _)]
    exact pow_le_pow_right₀ one_le_two (Nat.le_add_left d m)
  rw [h3, mul_inv, inv_pow]
  push_cast
  calc ((2 : ℝ) ^ (m + d))⁻¹ * (2 ^ (m + d))⁻¹ * (2 * (k * 2 ^ d) * ‖f‖)
      = 2 * k * ‖f‖ * (2 ^ (m + d))⁻¹ * (2 ^ d * (2 ^ (m + d))⁻¹) := by ring
    _ ≤ 2 * k * ‖f‖ * (2 ^ (m + d))⁻¹ * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 2 * k * ‖f‖ * (2 ^ (m + d))⁻¹ := mul_one _

/-- A symmetry of the motion that keeps the law of the start keeps the law at each time. -/
theorem integral_comp_lawAt (h : Motion P Q G) {S : X → X} (hS : Continuous S)
    (hcomm : ∀ t, ∀ x ∈ Q, ∀ f : X →ᵇ ℝ,
      ∫ w, f (S (G t (x, w))) ∂P = ∫ w, f (G t (S x, w)) ∂P)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμQ : μ Qᶜ = 0) (hμS : μ.map S = μ) (t : ℝ≥0)
    (f : X →ᵇ ℝ) : ∫ y, f (S y) ∂lawAt μ P G t = ∫ y, f y ∂lawAt μ P G t := by
  have hf := f.continuous.stronglyMeasurable
  have hb : ∀ x, |f x| ≤ ‖f‖ := fun x ↦ f.norm_coe_le_norm x
  have hg := h.stronglyMeasurable_mean t hf
  calc ∫ y, f (S y) ∂lawAt μ P G t
      = ∫ x, ∫ w, f (S (G t (x, w))) ∂P ∂μ :=
        h.integral_lawAt μ t (hf.comp_measurable hS.measurable) fun x ↦ hb (S x)
    _ = ∫ x, ∫ w, f (G t (S x, w)) ∂P ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_mem_of_compl_null hμQ] with x hx
        exact hcomm t x hx f
    _ = ∫ x, ∫ w, f (G t (x, w)) ∂P ∂μ.map S :=
        (integral_map hS.measurable.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ y, f y ∂lawAt μ P G t := by rw [hμS, h.integral_lawAt μ t hf hb]

/-- **A motion on a compact set has a law that stays,** and it can be chosen so that it keeps the
symmetries of the start and all bounds on means that hold at all times. -/
theorem exists_still (h : Motion P Q G) (hQ : IsCompact Q) {S : X → X} (hS : Continuous S)
    (hcomm : ∀ t, ∀ x ∈ Q, ∀ f : X →ᵇ ℝ,
      ∫ w, f (S (G t (x, w))) ∂P = ∫ w, f (G t (S x, w)) ∂P)
    (μ : Measure X) [IsProbabilityMeasure μ] (hμQ : μ Qᶜ = 0) (hμS : μ.map S = μ) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν Qᶜ = 0 ∧ ν.map S = ν ∧
      (∀ t, (ν.prod P).map (G t) = ν) ∧
      ∀ (f : X →ᵇ ℝ) (C : ℝ), (∀ t, ∫ x, f x ∂(μ.prod P).map (G t) ≤ C) → ∫ x, f x ∂ν ≤ C := by
  have hl := h.isProbabilityMeasure_lawAt μ
  have hA : ∀ n, IsProbabilityMeasure (timeAverage μ P G n) := fun n ↦
    isProbabilityMeasure_average (fun j ↦ hl _) (pow_ne_zero n (by norm_num))
  have hAQ : ∀ n, timeAverage μ P G n Qᶜ = 0 := fun n ↦
    average_null (fun j ↦ h.lawAt_compl hQ.isClosed hμQ _) _
  have hint : ∀ (f : X →ᵇ ℝ) (n : ℕ), ∫ x, f x ∂timeAverage μ P G n = ((4 ^ n : ℕ) : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (4 ^ n), ∫ x, f x ∂lawAt μ P G ((j : ℝ≥0) / 2 ^ n) := fun f n ↦
    integral_average (fun j ↦ integrable_of_abs_le
      f.continuous.stronglyMeasurable.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)) _
  -- a limit `ν` of the averages
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let F : ℕ → FiniteMeasure X := fun n ↦ ⟨timeAverage μ P G n, inferInstance⟩
  have hF : ∀ n, F n ∈ {ν : FiniteMeasure X | ν.mass ≤ 1 ∧ ν Qᶜ = 0} := by
    refine fun n ↦ ⟨ENNReal.coe_le_coe.1 ?_, (FiniteMeasure.null_iff_toMeasure_null _ _).2 (hAQ n)⟩
    rw [FiniteMeasure.ennreal_mass, ENNReal.coe_one]
    exact (hA n).measure_univ.le
  obtain ⟨ν', ⟨-, hν'Q⟩, hν'U⟩ := isCompact_iff_ultrafilter_le_nhds'.1
    (isCompact_setOf_finiteMeasure_le_of_isCompact 1 hQ) (U.map F)
    (Ultrafilter.mem_map.2 (Filter.univ_mem' (f := (U : Filter ℕ)) hF))
  have hT : Tendsto F U (𝓝 ν') := hν'U
  obtain ⟨ν, hν⟩ : ∃ ν : Measure X, ν = (ν' : Measure X) := ⟨_, rfl⟩
  have hL : ∀ f : X →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ x, f x ∂timeAverage μ P G n) U (𝓝 (∫ x, f x ∂ν)) := by
    rw [hν]
    exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hT
  have hνQ : ν Qᶜ = 0 := by
    rw [hν]
    exact (FiniteMeasure.null_iff_toMeasure_null _ _).1 hν'Q
  have hνf : IsFiniteMeasure ν := by
    rw [hν]
    infer_instance
  have hν1 : IsProbabilityMeasure ν := by
    have h1 := hL (BoundedContinuousFunction.const X 1)
    have h2 : ∀ m : Measure X, ∫ x, BoundedContinuousFunction.const X (1 : ℝ) x ∂m =
        m.real univ := fun m ↦ by simp
    have h3 : Tendsto (fun n ↦ ∫ x, BoundedContinuousFunction.const X (1 : ℝ) x
        ∂timeAverage μ P G n) U (𝓝 1) :=
      tendsto_const_nhds.congr fun n ↦ ((h2 _).trans probReal_univ).symm
    rw [isProbabilityMeasure_iff_real, ← h2]
    exact tendsto_nhds_unique h1 h3
  -- the symmetry
  have hνS : ν.map S = ν := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    rw [integral_map hS.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    refine tendsto_nhds_unique (hL (f.compContinuous ⟨S, hS⟩)) ((hL f).congr fun n ↦ ?_)
    rw [hint, hint]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦
      (h.integral_comp_lawAt hS hcomm hμQ hμS _ f).symm)
  -- the times `k / 2 ^ m`
  have hstill : ∀ (f : X →ᵇ ℝ) (k m : ℕ),
      ∫ y, ∫ w, f (G ((k : ℝ≥0) / 2 ^ m) (y, w)) ∂P ∂ν = ∫ y, f y ∂ν := by
    intro f k m
    obtain ⟨g, hg⟩ := h.exists_extension hQ.isClosed ((k : ℝ≥0) / 2 ^ m) f
    have hg' : ∀ n : Measure X, n Qᶜ = 0 →
        ∫ y, g y ∂n = ∫ y, ∫ w, f (G ((k : ℝ≥0) / 2 ^ m) (y, w)) ∂P ∂n := fun n hn ↦
      integral_congr_ae ((ae_mem_of_compl_null hn).mono fun x hx ↦ hg x hx)
    have h1 := (hL g).sub (hL f)
    have h2 : Tendsto (fun n ↦ ∫ x, g x ∂timeAverage μ P G n - ∫ x, f x ∂timeAverage μ P G n) U
        (𝓝 0) := by
      have h4 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h3 : Tendsto (fun n : ℕ ↦ 2 * k * ‖f‖ * (2⁻¹ : ℝ) ^ n) U (𝓝 (2 * k * ‖f‖ * 0)) :=
        (h4.const_mul _).mono_left hU
      rw [mul_zero] at h3
      refine squeeze_zero_norm' (Eventually.filter_mono hU ?_) h3
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [hg' _ (hAQ n), Real.norm_eq_abs]
      exact h.abs_timeAverage_sub_le hμQ f k hn
    rw [← hg' ν hνQ]
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)
  -- all times
  have hall : ∀ (f : X →ᵇ ℝ) (t : ℝ≥0), ∫ y, ∫ w, f (G t (y, w)) ∂P ∂ν = ∫ y, f y ∂ν := by
    intro f t
    have hf := f.continuous.stronglyMeasurable
    have hc : Continuous fun t ↦ ∫ y, ∫ w, f (G t (y, w)) ∂P ∂ν :=
      continuous_of_dominated (bound := fun _ ↦ ‖f‖)
        (fun t ↦ (h.stronglyMeasurable_mean t hf).aestronglyMeasurable)
        (fun t ↦ Eventually.of_forall fun x ↦
          abs_integral_le_of_abs_le fun w ↦ f.norm_coe_le_norm _)
        (integrable_const _) ((ae_mem_of_compl_null hνQ).mono fun x hx ↦ h.time x hx f)
    have ht : Tendsto (fun m : ℕ ↦ ((⌊(t : ℝ) * 2 ^ m⌋₊ : ℕ) : ℝ≥0) / 2 ^ m) atTop (𝓝 t) := by
      rw [← NNReal.tendsto_coe]
      refine ((tendsto_nat_floor_mul_div_atTop t.coe_nonneg).comp
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).congr fun m ↦ ?_
      simp
    exact tendsto_nhds_unique ((hc.tendsto t).comp ht)
      (tendsto_const_nhds.congr fun m ↦ (hstill f _ m).symm)
  refine ⟨ν, hν1, hνQ, hνS, fun t ↦ ?_, fun f C hC ↦ ?_⟩
  · have := h.isProbabilityMeasure_lawAt ν t
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := lawAt ν P G t) fun f ↦ ?_
    rw [h.integral_lawAt ν t f.continuous.stronglyMeasurable fun x ↦ f.norm_coe_le_norm x]
    exact hall f t
  · refine le_of_tendsto (hL f) (Eventually.of_forall fun n ↦ ?_)
    rw [hint]
    have h1 : ∑ j ∈ Finset.range (4 ^ n), ∫ x, f x ∂lawAt μ P G ((j : ℝ≥0) / 2 ^ n) ≤
        ((4 ^ n : ℕ) : ℝ) * C := by
      refine (Finset.sum_le_card_nsmul _ _ C fun j _ ↦ hC _).trans_eq ?_
      rw [Finset.card_range, nsmul_eq_mul]
    rw [inv_mul_le_iff₀ (by positivity)]
    exact h1

end Motion

end GroupApproximation.KExclusion.Equilibrium
