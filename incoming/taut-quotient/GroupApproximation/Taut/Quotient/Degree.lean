import GroupApproximation.Taut.Quotient.Exchange

/-!
# The degree of an equivariant family is one integer

The proof goes map by map. For almost every `ω` the Jacobian and the minors of `Q ω` are integrable
over the preimages of all sets `K j` (`ae_integrableOn_preimage`). So Stokes' theorem applies to this
single map, and the signed number of preimages is constant on `H₂` (`AreaFormula.exists_const`). The
constant depends on `ω` in a measurable and invariant way, so it is the same for almost all `ω`. The
formula for the integrals is `setIntegral_jac_mul`.
-/

set_option autoImplicit false

open MeasureTheory Set Function
open scoped ENNReal

namespace GroupApproximation.Taut.Quotient

variable {G Ω H₁ H₂ : Type*} [Group G] [Countable G]
  [MeasurableSpace Ω] [MeasurableSpace H₁] [MeasurableSpace H₂]
  [MulAction G Ω] [MulAction G H₁] [MulAction G H₂]
  [MeasurableConstSMul G Ω] [MeasurableConstSMul G H₁] [MeasurableConstSMul G H₂]
  {m : Measure Ω} {μ₁ : Measure H₁} {μ₂ : Measure H₂} [SFinite m] [SFinite μ₁] [SFinite μ₂]
  [ErgodicSMul G Ω m] [SMulInvariantMeasure G H₁ μ₁] [SMulInvariantMeasure G H₂ μ₂]

/-- One set of positive finite measure gives the value of the constant: if the signed number of
preimages is almost everywhere equal to a constant depending on `ω`, then this constant does not
depend on `ω`. -/
theorem exists_const_of_forall_const {Q : Ω → H₁ → H₂} {J : Ω → H₁ → ℝ}
    (hQ : Measurable (uncurry Q)) (hJ : Measurable (uncurry J))
    (hQs : ∀ g : G, ∀ᵐ x ∂m.prod μ₁, Q (g • x.1) (g • x.2) = g • Q x.1 x.2)
    (hJs : ∀ g : G, ∀ᵐ x ∂m.prod μ₁, J (g • x.1) (g • x.2) = J x.1 x.2)
    (area : ∀ᵐ ω ∂m, AreaFormula μ₁ μ₂ (Q ω) (J ω))
    (hfin : ∀ᵐ ω ∂m, ∀ᵐ z ∂μ₂, ∀ P : Set H₁, ((Q ω ⁻¹' {z} ∩ P).encard : ℝ≥0∞) < ∞)
    {A : Set H₂} (hA : MeasurableSet A) (hA0 : μ₂ A ≠ 0) (hAt : μ₂ A ≠ ∞)
    (hJA : ∀ᵐ ω ∂m, IntegrableOn (J ω) (Q ω ⁻¹' A) μ₁)
    (hc : ∀ᵐ ω ∂m, ∃ c : ℝ, ∀ᵐ z ∂μ₂, (signedCount (Q ω) (J ω) z : ℝ) = c) :
    ∃ c : ℝ, ∀ᵐ ω ∂m, ∀ᵐ z ∂μ₂, (signedCount (Q ω) (J ω) z : ℝ) = c := by
  let a : H₂ → ℝ := A.indicator fun _ => 1
  have ha : Measurable a := measurable_const.indicator hA
  have ha1 : ∀ z, |a z| ≤ 1 := by
    intro z
    by_cases hz : z ∈ A
    · exact le_of_eq (by rw [show a z = 1 from indicator_of_mem hz _, abs_one])
    · rw [show a z = 0 from indicator_of_notMem hz _, abs_zero]
      exact zero_le_one
  have ha0 : ∀ z, z ∉ A → a z = 0 := fun z hz => indicator_of_notMem hz _
  have hai : ∫ z, a z ∂μ₂ = μ₂.real A := by
    have h1 := integral_indicator_const (μ := μ₂) (1 : ℝ) hA
    rw [smul_eq_mul, mul_one] at h1
    exact h1
  have hv : μ₂.real A ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.2 ⟨hA0, hAt⟩
  -- the integral that shows the constant
  let I : Ω → ℝ := fun ω => ∫ y, J ω y * a (Q ω y) ∂μ₁
  have hI : Measurable I := by
    have h1 : Measurable fun x : Ω × H₁ => J x.1 x.2 * a (Q x.1 x.2) := hJ.mul (ha.comp hQ)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  have good : ∀ᵐ ω ∂m, Integrable (fun y => J ω y * a (Q ω y)) μ₁ ∧
      ∀ᵐ z ∂μ₂, (signedCount (Q ω) (J ω) z : ℝ) = I ω / μ₂.real A := by
    filter_upwards [area, hfin, hJA, hc] with ω h1 h2 h3 ⟨c, h4⟩
    have hQω : Measurable (Q ω) := hQ.of_uncurry_left
    have hJω : Measurable (J ω) := hJ.of_uncurry_left
    have h5 := integrable_jac_mul hQω hJω hA h3 ha ha1 ha0
    refine ⟨h5, ?_⟩
    have h6 : I ω = c * μ₂.real A := by
      calc I ω = ∫ z, (signedCount (Q ω) (J ω) z : ℝ) * a z ∂μ₂ :=
            (h1.integral_signed hQω hJω h2 ha h5).2
        _ = ∫ z, c * a z ∂μ₂ :=
            integral_congr_ae (h4.mono fun z hz => congrArg (fun t => t * a z) hz)
        _ = c * μ₂.real A := by rw [integral_const_mul, hai]
    rw [h6, mul_div_cancel_right₀ _ hv]
    exact h4
  have hinv : ∀ g : G, ∀ᵐ ω ∂m, I (g • ω) = I ω := by
    intro g
    have b1 : ∀ᵐ ω ∂m, ∀ᵐ y ∂μ₁, Q (g • ω) (g • y) = g • Q ω y :=
      Measure.ae_ae_of_ae_prod (hQs g)
    have b2 : ∀ᵐ ω ∂m, ∀ᵐ y ∂μ₁, J (g • ω) (g • y) = J ω y :=
      Measure.ae_ae_of_ae_prod (hJs g)
    have b3 := (measurePreserving_smul g m).quasiMeasurePreserving.ae good
    filter_upwards [area, hfin, good, b1, b2, b3] with ω h1 h2 h3 h4 h5 h6
    have hQω : Measurable (Q ω) := hQ.of_uncurry_left
    have hJω : Measurable (J ω) := hJ.of_uncurry_left
    have hag : Measurable fun z => a (g • z) := ha.comp (measurable_const_smul g)
    have h7 : (fun y => J (g • ω) (g • y) * a (Q (g • ω) (g • y))) =ᵐ[μ₁]
        fun y => J ω y * a (g • Q ω y) := by
      filter_upwards [h4, h5] with y c1 c2
      rw [c1, c2]
    have h8 : Integrable (fun y => J ω y * a (g • Q ω y)) μ₁ := by
      have c1 : Integrable (fun y => J (g • ω) (g • y) * a (Q (g • ω) (g • y))) μ₁ :=
        ((measurePreserving_smul g μ₁).integrable_comp h6.1.aestronglyMeasurable).2 h6.1
      exact c1.congr h7
    calc I (g • ω) = ∫ y, J (g • ω) (g • y) * a (Q (g • ω) (g • y)) ∂μ₁ :=
          (integral_smul_eq_self (μ := μ₁) (fun y => J (g • ω) y * a (Q (g • ω) y)) (g := g)).symm
      _ = ∫ y, J ω y * a (g • Q ω y) ∂μ₁ := integral_congr_ae h7
      _ = ∫ z, (signedCount (Q ω) (J ω) z : ℝ) * a (g • z) ∂μ₂ :=
          (h1.integral_signed hQω hJω h2 hag h8).2
      _ = ∫ z, I ω / μ₂.real A * a (g • z) ∂μ₂ :=
          integral_congr_ae (h3.2.mono fun z hz => congrArg (fun t => t * a (g • z)) hz)
      _ = I ω / μ₂.real A * ∫ z, a (g • z) ∂μ₂ := integral_const_mul _ _
      _ = I ω / μ₂.real A * μ₂.real A := by rw [integral_smul_eq_self a, hai]
      _ = I ω := div_mul_cancel₀ _ hv
  obtain ⟨c, h1⟩ := ae_eq_const_of_ergodic G hI hinv
  refine ⟨c / μ₂.real A, ?_⟩
  filter_upwards [good, h1] with ω h2 h3
  rw [← h3]
  exact h2.2

/-- **The degree is one integer.** -/
theorem EquivariantFamily.exists_degree {F₁ : Set (Ω × H₁)} {F₂ : Set (Ω × H₂)}
    (hF₁ : IsFundamentalDomain G F₁ (m.prod μ₁)) (hF₂ : IsFundamentalDomain G F₂ (m.prod μ₂))
    (hF₂' : m.prod μ₂ F₂ ≠ ∞) {T : TestSystem μ₂} {Q : Ω → H₁ → H₂} {J M : Ω → H₁ → ℝ}
    (h : EquivariantFamily G m μ₁ μ₂ F₁ T Q J M) (hK : BoundedMultiplicity G m T.K) :
    ∃ d : ℤ, IsDegree G m μ₁ μ₂ F₁ F₂ Q J d := by
  have hQ := h.measurable_map
  have hJ := h.measurable_jac
  have hJK := ae_integrableOn_preimage hF₁ hQ h.map_smul T.measurableSet_K hK hJ h.jac_smul
    h.integrable_jac
  have hMK := ae_integrableOn_preimage hF₁ hQ h.map_smul T.measurableSet_K hK h.measurable_minor
    h.minor_smul h.integrable_minor
  have hfin : ∀ᵐ ω ∂m, ∀ᵐ z ∂μ₂, ∀ P : Set H₁, ((Q ω ⁻¹' {z} ∩ P).encard : ℝ≥0∞) < ∞ := by
    filter_upwards [h.area, hJK] with ω h1 h2
    exact h1.ae_encard_lt_top hQ.of_uncurry_left T.measurableSet_K T.iUnion_K h2
  have hc : ∀ᵐ ω ∂m, ∃ c : ℝ, ∀ᵐ z ∂μ₂, (signedCount (Q ω) (J ω) z : ℝ) = c := by
    filter_upwards [h.area, h.stokes, hJK, hMK] with ω h1 h2 h3 h4
    exact h1.exists_const hQ.of_uncurry_left hJ.of_uncurry_left T h3 (h2 h3 h4)
  have hd : ∃ d : ℤ, ∀ᵐ ω ∂m, ∀ᵐ z ∂μ₂, signedCount (Q ω) (J ω) z = d := by
    by_cases hμ : μ₂ = 0
    · refine ⟨0, ae_of_all _ fun ω => ?_⟩
      rw [hμ, ae_zero]
      exact Filter.eventually_bot
    by_cases hm : m = 0
    · refine ⟨0, ?_⟩
      rw [hm, ae_zero]
      exact Filter.eventually_bot
    obtain ⟨j, hj⟩ : ∃ j, μ₂ (T.K j) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hμ (Measure.measure_univ_eq_zero.1 ?_)
      rw [← T.iUnion_K]
      exact measure_iUnion_null hcon
    obtain ⟨c, h1⟩ := exists_const_of_forall_const hQ hJ h.map_smul h.jac_smul h.area hfin
      (T.measurableSet_K j) hj (T.measure_K_ne_top j) (hJK.mono fun ω h2 => h2 j) hc
    haveI : (ae m).NeBot := ae_neBot.2 hm
    haveI : (ae μ₂).NeBot := ae_neBot.2 hμ
    obtain ⟨ω, h2⟩ := h1.exists
    obtain ⟨z, h3⟩ := h2.exists
    refine ⟨signedCount (Q ω) (J ω) z, ?_⟩
    filter_upwards [h1] with ω' h4
    filter_upwards [h4] with z' h5
    exact Int.cast_injective (α := ℝ) (h5.trans h3.symm)
  obtain ⟨d, hd⟩ := hd
  refine ⟨d, hd, fun q hq ⟨C, hC⟩ hqs => ?_⟩
  have hd' : ∀ᵐ ω ∂m, ∀ᵐ z ∂μ₂, (signedCount (Q ω) (J ω) z : ℝ) = (d : ℝ) :=
    hd.mono fun ω h1 => h1.mono fun z h2 => by rw [h2]
  have hR : Measurable fun x : Ω × H₁ => (x.1, Q x.1 x.2) := measurable_fst.prodMk hQ
  refine setIntegral_jac_mul hF₁ hF₂ hQ hJ h.map_smul h.jac_smul h.area hfin hd' hq hqs
    (Measure.integrableOn_of_bounded hF₂' hq.aestronglyMeasurable
      (ae_of_all _ fun x => hC x)) ?_
  have h1 : Integrable (fun x : Ω × H₁ => C * ‖J x.1 x.2‖) ((m.prod μ₁).restrict F₁) :=
    h.integrable_jac.norm.const_mul C
  refine h1.mono' (hJ.mul (hq.comp hR)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

end GroupApproximation.Taut.Quotient
