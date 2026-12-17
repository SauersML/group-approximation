import GroupApproximation.Taut.Quotient.Statement
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# One map with the area formula: preimages counted with signs

From the area formula without signs we get the one with signs: the integral of `J · g(Q)` is the
integral of `g` against the signed number of preimages. If Stokes' theorem makes these integrals
vanish on all test functions, then the signed number is constant almost everywhere.
-/

set_option autoImplicit false

open MeasureTheory Set Function
open scoped ENNReal

namespace GroupApproximation.Taut.Quotient

variable {H₁ H₂ : Type*} [MeasurableSpace H₁] [MeasurableSpace H₂]
  {μ₁ : Measure H₁} {μ₂ : Measure H₂} {Q : H₁ → H₂} {J : H₁ → ℝ}

theorem toReal_encard {α : Type*} (s : Set α) : ((s.encard : ℝ≥0∞)).toReal = (s.ncard : ℝ) := by
  rcases s.finite_or_infinite with hs | hs
  · rw [← hs.cast_ncard_eq, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  · rw [hs.encard_eq, hs.ncard, ENat.toENNReal_top, ENNReal.toReal_top, Nat.cast_zero]

/-- The part of `|J|` over the points where `J` is positive is mapped to the measure whose density is
the number of preimages with positive Jacobian. -/
theorem AreaFormula.map_ofReal (h : AreaFormula μ₁ μ₂ Q J) (hQ : Measurable Q)
    (hJ : Measurable J) :
    (μ₁.withDensity fun y => ENNReal.ofReal (J y)).map Q =
      μ₂.withDensity fun z => ((Q ⁻¹' {z} ∩ {y | 0 < J y}).encard : ℝ≥0∞) := by
  have hP : MeasurableSet {y | 0 < J y} := measurableSet_lt measurable_const hJ
  ext T hT
  rw [Measure.map_apply hQ hT, withDensity_apply _ (hQ hT), withDensity_apply _ hT]
  have h1 : ∀ y, ENNReal.ofReal (J y) = {y | 0 < J y}.indicator (fun y => ‖J y‖ₑ) y := by
    intro y
    by_cases hy : 0 < J y
    · rw [indicator_of_mem (show y ∈ {y | 0 < J y} from hy), Real.enorm_eq_ofReal hy.le]
    · rw [indicator_of_notMem (show y ∉ {y | 0 < J y} from hy),
        ENNReal.ofReal_of_nonpos (not_lt.mp hy)]
  have h2 : ∀ z, ((Q ⁻¹' {z} ∩ ({y | 0 < J y} ∩ Q ⁻¹' T)).encard : ℝ≥0∞) =
      T.indicator (fun z => ((Q ⁻¹' {z} ∩ {y | 0 < J y}).encard : ℝ≥0∞)) z := by
    intro z
    by_cases hz : z ∈ T
    · rw [indicator_of_mem hz]
      have h3 : Q ⁻¹' {z} ∩ ({y | 0 < J y} ∩ Q ⁻¹' T) = Q ⁻¹' {z} ∩ {y | 0 < J y} := by
        ext y
        constructor
        · rintro ⟨a, b, _⟩
          exact ⟨a, b⟩
        · rintro ⟨a, b⟩
          have a' : Q y = z := a
          exact ⟨a, b, by rw [mem_preimage, a']; exact hz⟩
      rw [h3]
    · rw [indicator_of_notMem hz]
      have h3 : Q ⁻¹' {z} ∩ ({y | 0 < J y} ∩ Q ⁻¹' T) = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro y ⟨a, _, c⟩
        have a' : Q y = z := a
        rw [mem_preimage, a'] at c
        exact hz c
      rw [h3, encard_empty, ENat.toENNReal_zero]
  calc ∫⁻ y in Q ⁻¹' T, ENNReal.ofReal (J y) ∂μ₁
      = ∫⁻ y in Q ⁻¹' T, {y | 0 < J y}.indicator (fun y => ‖J y‖ₑ) y ∂μ₁ :=
        lintegral_congr fun y => h1 y
    _ = ∫⁻ y in {y | 0 < J y} ∩ Q ⁻¹' T, ‖J y‖ₑ ∂μ₁ := by
        rw [lintegral_indicator hP, Measure.restrict_restrict hP]
    _ = ∫⁻ z, ((Q ⁻¹' {z} ∩ ({y | 0 < J y} ∩ Q ⁻¹' T)).encard : ℝ≥0∞) ∂μ₂ :=
        (h _ (hP.inter (hQ hT))).2
    _ = ∫⁻ z, T.indicator (fun z => ((Q ⁻¹' {z} ∩ {y | 0 < J y}).encard : ℝ≥0∞)) z ∂μ₂ :=
        lintegral_congr fun z => h2 z
    _ = ∫⁻ z in T, ((Q ⁻¹' {z} ∩ {y | 0 < J y}).encard : ℝ≥0∞) ∂μ₂ := lintegral_indicator hT _

/-- The area formula for `-J`. -/
theorem AreaFormula.neg (h : AreaFormula μ₁ μ₂ Q J) : AreaFormula μ₁ μ₂ Q fun y => -J y := by
  intro P hP
  simpa only [enorm_neg] using h P hP

/-- Sets of measure zero in the target do not matter where `J ≠ 0`. -/
theorem AreaFormula.lintegral_preimage_null (h : AreaFormula μ₁ μ₂ Q J) (hQ : Measurable Q)
    {T : Set H₂} (hT : MeasurableSet T) (h0 : μ₂ T = 0) : ∫⁻ y in Q ⁻¹' T, ‖J y‖ₑ ∂μ₁ = 0 := by
  rw [(h _ (hQ hT)).2, lintegral_eq_zero_iff' (h _ (hQ hT)).1]
  have h1 : ∀ᵐ z ∂μ₂, z ∉ T := measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [h1] with z hz
  have h3 : Q ⁻¹' {z} ∩ Q ⁻¹' T = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro y ⟨a, c⟩
    have a' : Q y = z := a
    rw [mem_preimage, a'] at c
    exact hz c
  rw [h3, encard_empty, ENat.toENNReal_zero, Pi.zero_apply]

/-- If the Jacobian is integrable over the preimages of a sequence of sets that cover the target,
then almost every point has finitely many preimages. -/
theorem AreaFormula.ae_encard_lt_top (h : AreaFormula μ₁ μ₂ Q J) (hQ : Measurable Q)
    {K : ℕ → Set H₂} (hKm : ∀ j, MeasurableSet (K j)) (hKu : ⋃ j, K j = univ)
    (hJK : ∀ j, IntegrableOn J (Q ⁻¹' K j) μ₁) :
    ∀ᵐ z ∂μ₂, ∀ P : Set H₁, ((Q ⁻¹' {z} ∩ P).encard : ℝ≥0∞) < ∞ := by
  have h1 : ∀ j, ∀ᵐ z ∂μ₂, ((Q ⁻¹' {z} ∩ Q ⁻¹' K j).encard : ℝ≥0∞) < ∞ := by
    intro j
    obtain ⟨h2, h3⟩ := h _ (hQ (hKm j))
    refine ae_lt_top' h2 ?_
    rw [← h3]
    exact (hJK j).2.ne
  filter_upwards [ae_all_iff.2 h1] with z hz P
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hKu.symm ▸ mem_univ z : z ∈ ⋃ j, K j)
  refine lt_of_le_of_lt (ENat.toENNReal_le.2 (encard_le_encard ?_)) (hz j)
  rintro y ⟨a, _⟩
  have a' : Q y = z := a
  exact ⟨a, by rw [mem_preimage, a']; exact hj⟩

/-- The part of the signed area formula that belongs to the points where `J` is positive. -/
theorem AreaFormula.integral_pos (h : AreaFormula μ₁ μ₂ Q J) (hQ : Measurable Q)
    (hJ : Measurable J)
    (hfin : ∀ᵐ z ∂μ₂, ∀ P : Set H₁, ((Q ⁻¹' {z} ∩ P).encard : ℝ≥0∞) < ∞) {g : H₂ → ℝ}
    (hg : Measurable g) (hint : Integrable (fun y => J y * g (Q y)) μ₁) :
    Integrable (fun y => (ENNReal.ofReal (J y)).toReal * g (Q y)) μ₁ ∧
      Integrable (fun z => ((Q ⁻¹' {z} ∩ {y | 0 < J y}).ncard : ℝ) * g z) μ₂ ∧
      ∫ y, (ENNReal.ofReal (J y)).toReal * g (Q y) ∂μ₁ =
        ∫ z, ((Q ⁻¹' {z} ∩ {y | 0 < J y}).ncard : ℝ) * g z ∂μ₂ := by
  have hP : MeasurableSet {y | 0 < J y} := measurableSet_lt measurable_const hJ
  have hn := (h _ hP).1
  have hnlt : ∀ᵐ z ∂μ₂, ((Q ⁻¹' {z} ∩ {y | 0 < J y}).encard : ℝ≥0∞) < ∞ :=
    hfin.mono fun z hz => hz _
  have hJm : AEMeasurable (fun y => ENNReal.ofReal (J y)) μ₁ := hJ.ennreal_ofReal.aemeasurable
  have hJlt : ∀ᵐ y ∂μ₁, ENNReal.ofReal (J y) < ∞ := ae_of_all _ fun y => ENNReal.ofReal_lt_top
  have I1 : Integrable (fun y => (ENNReal.ofReal (J y)).toReal * g (Q y)) μ₁ := by
    refine hint.mono
      ((hJ.ennreal_ofReal.ennreal_toReal).mul (hg.comp hQ)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [ENNReal.toReal_ofReal', Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have I2 : Integrable (g ∘ Q) (μ₁.withDensity fun y => ENNReal.ofReal (J y)) :=
    (integrable_withDensity_iff_integrable_smul₀' hJm hJlt).2 I1
  have I3 : Integrable g ((μ₁.withDensity fun y => ENNReal.ofReal (J y)).map Q) :=
    (integrable_map_measure hg.aestronglyMeasurable hQ.aemeasurable).2 I2
  rw [h.map_ofReal hQ hJ] at I3
  have I4 := (integrable_withDensity_iff_integrable_smul₀' hn hnlt).1 I3
  refine ⟨I1, by simpa only [toReal_encard, smul_eq_mul] using I4, ?_⟩
  calc ∫ y, (ENNReal.ofReal (J y)).toReal * g (Q y) ∂μ₁
      = ∫ y, g (Q y) ∂(μ₁.withDensity fun y => ENNReal.ofReal (J y)) :=
        (integral_withDensity_eq_integral_toReal_smul₀ hJm hJlt fun y => g (Q y)).symm
    _ = ∫ z, g z ∂((μ₁.withDensity fun y => ENNReal.ofReal (J y)).map Q) :=
        (integral_map hQ.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ z, g z ∂(μ₂.withDensity fun z => ((Q ⁻¹' {z} ∩ {y | 0 < J y}).encard : ℝ≥0∞)) := by
        rw [h.map_ofReal hQ hJ]
    _ = ∫ z, ((Q ⁻¹' {z} ∩ {y | 0 < J y}).encard : ℝ≥0∞).toReal • g z ∂μ₂ :=
        integral_withDensity_eq_integral_toReal_smul₀ hn hnlt g
    _ = ∫ z, ((Q ⁻¹' {z} ∩ {y | 0 < J y}).ncard : ℝ) * g z ∂μ₂ := by
        simp only [toReal_encard, smul_eq_mul]

omit [MeasurableSpace H₁] [MeasurableSpace H₂] in
theorem signedCount_eq (Q : H₁ → H₂) (J : H₁ → ℝ) (z : H₂) :
    (signedCount Q J z : ℝ) = ((Q ⁻¹' {z} ∩ {y | 0 < J y}).ncard : ℝ) -
      ((Q ⁻¹' {z} ∩ {y | 0 < -J y}).ncard : ℝ) := by
  simp only [signedCount, neg_pos, Int.cast_sub, Int.cast_natCast]

/-- **The area formula with signs.** -/
theorem AreaFormula.integral_signed (h : AreaFormula μ₁ μ₂ Q J) (hQ : Measurable Q)
    (hJ : Measurable J)
    (hfin : ∀ᵐ z ∂μ₂, ∀ P : Set H₁, ((Q ⁻¹' {z} ∩ P).encard : ℝ≥0∞) < ∞) {g : H₂ → ℝ}
    (hg : Measurable g) (hint : Integrable (fun y => J y * g (Q y)) μ₁) :
    Integrable (fun z => (signedCount Q J z : ℝ) * g z) μ₂ ∧
      ∫ y, J y * g (Q y) ∂μ₁ = ∫ z, (signedCount Q J z : ℝ) * g z ∂μ₂ := by
  obtain ⟨a1, a2, a3⟩ := h.integral_pos hQ hJ hfin hg hint
  have hint' : Integrable (fun y => -J y * g (Q y)) μ₁ := by
    simpa only [neg_mul] using hint.neg
  obtain ⟨b1, b2, b3⟩ := h.neg.integral_pos hQ hJ.neg hfin hg hint'
  have h1 : ∀ z, (signedCount Q J z : ℝ) * g z = ((Q ⁻¹' {z} ∩ {y | 0 < J y}).ncard : ℝ) * g z -
      ((Q ⁻¹' {z} ∩ {y | 0 < -J y}).ncard : ℝ) * g z := fun z => by
    rw [signedCount_eq, sub_mul]
  have h2 : ∀ y, J y * g (Q y) = (ENNReal.ofReal (J y)).toReal * g (Q y) -
      (ENNReal.ofReal (-J y)).toReal * g (Q y) := fun y => by
    rw [← sub_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
    congr 1
    rcases le_total 0 (J y) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.2 h0), sub_zero]
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.2 h0), zero_sub, neg_neg]
  simp only [h1, h2]
  exact ⟨a2.sub b2, by rw [integral_sub a1 b1, integral_sub a2 b2, a3, b3]⟩

/-- A bounded function that vanishes outside one of the sets `K j` can be integrated against the
pulled back Jacobian. -/
theorem integrable_jac_mul (hQ : Measurable Q) (hJ : Measurable J) {A : Set H₂}
    (hA : MeasurableSet A) (hJA : IntegrableOn J (Q ⁻¹' A) μ₁) {φ : H₂ → ℝ} (hφ : Measurable φ)
    {C : ℝ} (hC : ∀ z, |φ z| ≤ C) (hφA : ∀ z, z ∉ A → φ z = 0) :
    Integrable (fun y => J y * φ (Q y)) μ₁ := by
  have h1 : Integrable ((Q ⁻¹' A).indicator J) μ₁ := (integrable_indicator_iff (hQ hA)).2 hJA
  refine (h1.norm.const_mul C).mono' (hJ.mul (hφ.comp hQ)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  by_cases hy : Q y ∈ A
  · rw [indicator_of_mem (show y ∈ Q ⁻¹' A from hy), norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · rw [indicator_of_notMem (show y ∉ Q ⁻¹' A from hy), hφA _ hy, mul_zero, norm_zero, mul_zero]

/-- **The signed number of preimages is constant**, if the integrals of `J · φ(Q)` vanish for all
test functions `φ`. -/
theorem AreaFormula.exists_const (h : AreaFormula μ₁ μ₂ Q J) (hQ : Measurable Q)
    (hJ : Measurable J) (T : TestSystem μ₂) (hJK : ∀ j, IntegrableOn J (Q ⁻¹' T.K j) μ₁)
    (h0 : ∀ φ ∈ T.tests, ∫ y, J y * φ (Q y) ∂μ₁ = 0) :
    ∃ c : ℝ, ∀ᵐ z ∂μ₂, (signedCount Q J z : ℝ) = c := by
  have hfin := h.ae_encard_lt_top hQ T.measurableSet_K T.iUnion_K hJK
  refine T.const _ (fun j => ?_) fun φ hφ => ?_
  · have h1 : Measurable ((T.K j).indicator fun _ => (1 : ℝ)) :=
      measurable_const.indicator (T.measurableSet_K j)
    have h2 : Integrable (fun y => J y * (T.K j).indicator (fun _ => (1 : ℝ)) (Q y)) μ₁ := by
      refine integrable_jac_mul hQ hJ (T.measurableSet_K j) (hJK j) h1 (C := 1) (fun z => ?_)
        fun z hz => indicator_of_notMem hz _
      by_cases hz : z ∈ T.K j
      · rw [indicator_of_mem hz, abs_one]
      · rw [indicator_of_notMem hz, abs_zero]
        exact zero_le_one
    have h3 := (h.integral_signed hQ hJ hfin h1 h2).1
    rw [← integrable_indicator_iff (T.measurableSet_K j)]
    refine h3.congr (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ T.K j
    · simp only [indicator_of_mem hz, mul_one]
    · simp only [indicator_of_notMem hz, mul_zero]
  · obtain ⟨C, hC⟩ := T.bounded_of_mem φ hφ
    obtain ⟨j, hj⟩ := T.support_of_mem φ hφ
    have hm := T.measurable_of_mem φ hφ
    rw [← (h.integral_signed hQ hJ hfin hm
      (integrable_jac_mul hQ hJ (T.measurableSet_K j) (hJK j) hm hC hj)).2]
    exact h0 φ hφ

end GroupApproximation.Taut.Quotient
