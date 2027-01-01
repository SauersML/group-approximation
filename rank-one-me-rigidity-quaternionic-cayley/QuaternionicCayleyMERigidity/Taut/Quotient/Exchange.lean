/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Quotient.SingleMap
public import QuaternionicCayleyMERigidity.Taut.Quotient.Unfold

/-!
# The exchange between the two quotients

The map `(ω, y) ↦ (ω, Q ω y)` is equivariant. So the preimage of a fundamental domain `F₂` in
`Ω × H₂` is a fundamental domain in `Ω × H₁`, not for the product measure, but for the product measure
with the density `|J|`: null sets of `Ω × H₂` have preimages on which `J` is zero almost everywhere.
Together with the area formula for every single map this gives the integral of `J · q(ω, Q ω y)` over
the first quotient as an integral over the second one.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal Pointwise

namespace QuaternionicCayleyMERigidity.Lib.Taut.Quotient

section Graph

variable {Ω H₁ H₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace H₁] [MeasurableSpace H₂]
  {m : Measure Ω} {μ₁ : Measure H₁} {μ₂ : Measure H₂} [SFinite μ₁] [SFinite μ₂]
  {Q : Ω → H₁ → H₂} {J : Ω → H₁ → ℝ} {D : Ω → H₂ → ℤ}

/-- With the density `|J|` on the source, `(ω, y) ↦ (ω, Q ω y)` pulls null sets back to null sets. -/
theorem quasiMeasurePreserving_graph (hQ : Measurable (uncurry Q)) (hJ : Measurable (uncurry J))
    (area : ∀ᵐ ω ∂m, AreaFormula μ₁ μ₂ (Q ω) (J ω) (D ω)) :
    MeasureTheory.QuasiMeasurePreserving (fun x : Ω × H₁ => (x.1, Q x.1 x.2))
      ((m.prod μ₁).withDensity fun x => ‖J x.1 x.2‖ₑ) (m.prod μ₂) := by
  have hR : Measurable fun x : Ω × H₁ => (x.1, Q x.1 x.2) := measurable_fst.prodMk hQ
  have hJe : Measurable fun x : Ω × H₁ => ‖J x.1 x.2‖ₑ := hJ.enorm
  refine ⟨hR.aemeasurable, Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_⟩
  rw [Measure.map_apply hR hS, withDensity_apply _ (hR hS), ← lintegral_indicator (hR hS),
    lintegral_prod _ (hJe.indicator (hR hS)).aemeasurable]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [Measure.measure_ae_null_of_prod_null h0, area] with ω h2 h3
  have hQω : Measurable (Q ω) := hQ.of_uncurry_left
  have hSω : MeasurableSet (Prod.mk ω ⁻¹' S) := measurable_prodMk_left hS
  have h4 := h3.null _ hSω h2
  rw [← lintegral_indicator (hQω hSω)] at h4
  rw [← h4]
  refine lintegral_congr fun y => ?_
  by_cases hy : (ω, Q ω y) ∈ S
  · rw [indicator_of_mem (show y ∈ Q ω ⁻¹' (Prod.mk ω ⁻¹' S) from hy)]
    exact indicator_of_mem (show (ω, y) ∈ (fun x : Ω × H₁ => (x.1, Q x.1 x.2)) ⁻¹' S from hy) _
  · rw [indicator_of_notMem (show y ∉ Q ω ⁻¹' (Prod.mk ω ⁻¹' S) from hy)]
    exact indicator_of_notMem
      (show (ω, y) ∉ (fun x : Ω × H₁ => (x.1, Q x.1 x.2)) ⁻¹' S from hy) _

/-- The preimage of a fundamental domain is a fundamental domain for the measure with density
`|J|`. -/
theorem isFundamentalDomain_preimage {G : Type*} [Group G] [Countable G] [MulAction G Ω]
    [MulAction G H₁] [MulAction G H₂] {F₂ : Set (Ω × H₂)} (hF₂ : IsFundamentalDomain G F₂ (m.prod μ₂))
    (hQ : Measurable (uncurry Q)) (hJ : Measurable (uncurry J))
    (hQs : ∀ g : G, ∀ᵐ x ∂m.prod μ₁, Q (g • x.1) (g • x.2) = g • Q x.1 x.2)
    (area : ∀ᵐ ω ∂m, AreaFormula μ₁ μ₂ (Q ω) (J ω) (D ω)) :
    IsFundamentalDomain G ((fun x : Ω × H₁ => (x.1, Q x.1 x.2)) ⁻¹' F₂)
      ((m.prod μ₁).withDensity fun x => ‖J x.1 x.2‖ₑ) := by
  have hR := quasiMeasurePreserving_graph hQ hJ area
  have hs : ∀ᵐ x ∂(m.prod μ₁).withDensity fun x => ‖J x.1 x.2‖ₑ,
      ∀ g : G, Q (g • x.1) (g • x.2) = g • Q x.1 x.2 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_all_iff.2 hQs)
  refine ⟨hF₂.nullMeasurableSet.preimage hR, ?_, fun a b hab => ?_⟩
  · filter_upwards [hR.ae hF₂.ae_covers, hs] with x ⟨g, hg⟩ hx
    refine ⟨g, ?_⟩
    change (g • x.1, Q (g • x.1) (g • x.2)) ∈ F₂
    rw [hx g]
    exact hg
  · have h0 : AEDisjoint (m.prod μ₂) (a • F₂) (b • F₂) := hF₂.aedisjoint hab
    refine measure_mono_null_ae ?_ (hR.preimage_null h0)
    filter_upwards [hs] with x hx
    have h1 : ∀ c : G, x ∈ c • ((fun x : Ω × H₁ => (x.1, Q x.1 x.2)) ⁻¹' F₂) →
        (x.1, Q x.1 x.2) ∈ c • F₂ := by
      intro c hc
      rw [mem_smul_set_iff_inv_smul_mem] at hc ⊢
      have h2 : (c⁻¹ • x.1, Q (c⁻¹ • x.1) (c⁻¹ • x.2)) ∈ F₂ := hc
      rw [hx c⁻¹] at h2
      exact h2
    exact fun h2 => ⟨h1 a h2.1, h1 b h2.2⟩

end Graph

variable {G Ω H₁ H₂ : Type*} [Group G] [Countable G]
  [MeasurableSpace Ω] [MeasurableSpace H₁] [MeasurableSpace H₂]
  [MulAction G Ω] [MulAction G H₁] [MulAction G H₂]
  [MeasurableConstSMul G Ω] [MeasurableConstSMul G H₁] [MeasurableConstSMul G H₂]
  {m : Measure Ω} {μ₁ : Measure H₁} {μ₂ : Measure H₂} [SFinite m] [SFinite μ₁] [SFinite μ₂]
  [SMulInvariantMeasure G Ω m] [SMulInvariantMeasure G H₁ μ₁] [SMulInvariantMeasure G H₂ μ₂]
  {F₁ : Set (Ω × H₁)} {F₂ : Set (Ω × H₂)} {Q : Ω → H₁ → H₂} {J : Ω → H₁ → ℝ} {D : Ω → H₂ → ℤ}

/-- **The exchange.** If the signed number of preimages is `d` almost everywhere, then the integral
of `J · q(ω, Q ω y)` over the first quotient is `d` times the integral of `q` over the second. -/
theorem setIntegral_jac_mul (hF₁ : IsFundamentalDomain G F₁ (m.prod μ₁))
    (hF₂ : IsFundamentalDomain G F₂ (m.prod μ₂))
    (hQ : Measurable (uncurry Q)) (hJ : Measurable (uncurry J))
    (hQs : ∀ g : G, ∀ᵐ x ∂m.prod μ₁, Q (g • x.1) (g • x.2) = g • Q x.1 x.2)
    (hJs : ∀ g : G, ∀ᵐ x ∂m.prod μ₁, J (g • x.1) (g • x.2) = J x.1 x.2)
    (area : ∀ᵐ ω ∂m, AreaFormula μ₁ μ₂ (Q ω) (J ω) (D ω))
    {d : ℝ} (hd : ∀ᵐ ω ∂m, ∀ᵐ z ∂μ₂, (D ω z : ℝ) = d)
    {q : Ω × H₂ → ℝ} (hq : Measurable q) (hqs : ∀ g : G, ∀ᵐ x ∂m.prod μ₂, q (g • x) = q x)
    (hqi : IntegrableOn q F₂ (m.prod μ₂))
    (hJq : IntegrableOn (fun x : Ω × H₁ => J x.1 x.2 * q (x.1, Q x.1 x.2)) F₁ (m.prod μ₁)) :
    ∫ x in F₁, J x.1 x.2 * q (x.1, Q x.1 x.2) ∂m.prod μ₁ = d * ∫ x in F₂, q x ∂m.prod μ₂ := by
  obtain ⟨F, hFm, hFe, hF⟩ := exists_measurable_fundamentalDomain hF₂
  rw [← setIntegral_congr_set hFe]
  replace hqi : IntegrableOn q F (m.prod μ₂) := hqi.congr_set_ae hFe
  have hR : Measurable fun x : Ω × H₁ => (x.1, Q x.1 x.2) := measurable_fst.prodMk hQ
  have hJe : Measurable fun x : Ω × H₁ => ‖J x.1 x.2‖ₑ := hJ.enorm
  have hRq := quasiMeasurePreserving_graph hQ hJ area
  have hRF := isFundamentalDomain_preimage hF hQ hJ hQs area
  have hac : (m.prod μ₁).withDensity (fun x => ‖J x.1 x.2‖ₑ) ≪ m.prod μ₁ :=
    withDensity_absolutelyContinuous _ _
  have hinv : SMulInvariantMeasure G (Ω × H₁)
      ((m.prod μ₁).withDensity fun x => ‖J x.1 x.2‖ₑ) := by
    refine smulInvariantMeasure_withDensity hJe fun g => ?_
    filter_upwards [hJs g] with x hx
    change ‖J (g • x.1) (g • x.2)‖ₑ = _
    rw [hx]
  have hF₁ν := hF₁.mono hac
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (m.prod μ₁).withDensity fun x => ‖J x.1 x.2‖ₑ := ⟨_, rfl⟩
  rw [← hν] at hRq hRF hac hinv hF₁ν
  -- the sign of `J` times `q`, as a function for the measure with density `|J|`
  let f : Ω × H₁ → ℝ := fun x => ‖J x.1 x.2‖⁻¹ * J x.1 x.2 * q (x.1, Q x.1 x.2)
  have hf : ∀ x, (‖J x.1 x.2‖ₑ).toReal • f x = J x.1 x.2 * q (x.1, Q x.1 x.2) := by
    intro x
    change (‖J x.1 x.2‖ₑ).toReal * (‖J x.1 x.2‖⁻¹ * J x.1 x.2 * q (x.1, Q x.1 x.2)) = _
    rw [toReal_enorm]
    by_cases h0 : J x.1 x.2 = 0
    · rw [h0, mul_zero, zero_mul, mul_zero]
    · rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_mul]
  have hlt : ∀ S : Set (Ω × H₁), ∀ᵐ x ∂(m.prod μ₁).restrict S, ‖J x.1 x.2‖ₑ < ∞ :=
    fun S => ae_of_all _ fun x => enorm_lt_top
  have e1 : ∀ S : Set (Ω × H₁),
      ∫ x in S, f x ∂ν = ∫ x in S, J x.1 x.2 * q (x.1, Q x.1 x.2) ∂m.prod μ₁ := by
    intro S
    rw [hν, restrict_withDensity',
      integral_withDensity_eq_integral_toReal_smul₀ hJe.aemeasurable (hlt S)]
    exact integral_congr_ae (ae_of_all _ hf)
  have e2 : ∀ S : Set (Ω × H₁), IntegrableOn f S ν ↔
      IntegrableOn (fun x : Ω × H₁ => J x.1 x.2 * q (x.1, Q x.1 x.2)) S (m.prod μ₁) := by
    intro S
    unfold IntegrableOn
    rw [hν, restrict_withDensity',
      integrable_withDensity_iff_integrable_smul₀' hJe.aemeasurable (hlt S)]
    exact integrable_congr (ae_of_all _ hf)
  have hfs : ∀ g : G, ∀ᵐ x ∂ν, f (g • x) = f x := by
    intro g
    filter_upwards [hac.ae_le (hJs g), hac.ae_le (hQs g), hRq.ae (hqs g)] with x a b c
    change ‖J (g • x.1) (g • x.2)‖⁻¹ * J (g • x.1) (g • x.2) *
      q (g • x.1, Q (g • x.1) (g • x.2)) = ‖J x.1 x.2‖⁻¹ * J x.1 x.2 * q (x.1, Q x.1 x.2)
    rw [a, b]
    exact congrArg (fun t => ‖J x.1 x.2‖⁻¹ * J x.1 x.2 * t) c
  obtain ⟨f', hf', hf's⟩ := exists_invariant_ae_eq f hfs
  let S₂ : Set (Ω × H₁) := (fun x : Ω × H₁ => (x.1, Q x.1 x.2)) ⁻¹' F
  have hS₂ : MeasurableSet S₂ := hR hFm
  have e3 : ∫ x in F₁, J x.1 x.2 * q (x.1, Q x.1 x.2) ∂m.prod μ₁ =
      ∫ x in S₂, J x.1 x.2 * q (x.1, Q x.1 x.2) ∂m.prod μ₁ := by
    rw [← e1, ← e1, ← integral_congr_ae (ae_restrict_of_ae hf'),
      ← integral_congr_ae (ae_restrict_of_ae hf')]
    exact hF₁ν.setIntegral_eq hRF hf's
  have e4 : IntegrableOn (fun x : Ω × H₁ => J x.1 x.2 * q (x.1, Q x.1 x.2)) S₂ (m.prod μ₁) := by
    rw [← e2] at hJq ⊢
    have h0 : f' =ᵐ[ν.restrict F₁] f := ae_restrict_of_ae hf'
    have h1 : IntegrableOn f' F₁ ν := Integrable.congr hJq h0.symm
    exact ((hF₁ν.integrableOn_iff hRF hf's).1 h1).congr (ae_restrict_of_ae hf')
  -- now everything on `Ω × H₂`, map by map
  let p : Ω × H₂ → ℝ := F.indicator q
  have hp : Measurable p := hq.indicator hFm
  have hpi : Integrable p (m.prod μ₂) := (integrable_indicator_iff hFm).2 hqi
  have e5 : ∀ x : Ω × H₁, S₂.indicator (fun x => J x.1 x.2 * q (x.1, Q x.1 x.2)) x =
      J x.1 x.2 * p (x.1, Q x.1 x.2) := by
    intro x
    by_cases hx : (x.1, Q x.1 x.2) ∈ F
    · rw [indicator_of_mem (show x ∈ S₂ from hx)]
      exact congrArg (fun t => J x.1 x.2 * t) (indicator_of_mem hx q).symm
    · rw [indicator_of_notMem (show x ∉ S₂ from hx), ← mul_zero (J x.1 x.2)]
      exact congrArg (fun t => J x.1 x.2 * t) (indicator_of_notMem hx q).symm
  have e6 : Integrable (fun x : Ω × H₁ => J x.1 x.2 * p (x.1, Q x.1 x.2)) (m.prod μ₁) :=
    ((integrable_indicator_iff hS₂).2 e4).congr (ae_of_all _ e5)
  have e7 : ∀ᵐ ω ∂m, ∫ y, J ω y * p (ω, Q ω y) ∂μ₁ = d * ∫ z, p (ω, z) ∂μ₂ := by
    filter_upwards [e6.prod_right_ae, area, hd] with ω a b e
    have h1 := (b.signed (fun z => p (ω, z)) (hp.comp measurable_prodMk_left) a).2
    rw [h1, ← integral_const_mul]
    exact integral_congr_ae (e.mono fun z hz => congrArg (fun t => t * p (ω, z)) hz)
  calc ∫ x in F₁, J x.1 x.2 * q (x.1, Q x.1 x.2) ∂m.prod μ₁
      = ∫ x in S₂, J x.1 x.2 * q (x.1, Q x.1 x.2) ∂m.prod μ₁ := e3
    _ = ∫ x, S₂.indicator (fun x => J x.1 x.2 * q (x.1, Q x.1 x.2)) x ∂m.prod μ₁ :=
        (integral_indicator hS₂).symm
    _ = ∫ x : Ω × H₁, J x.1 x.2 * p (x.1, Q x.1 x.2) ∂m.prod μ₁ :=
        integral_congr_ae (ae_of_all _ e5)
    _ = ∫ ω, ∫ y, J ω y * p (ω, Q ω y) ∂μ₁ ∂m := integral_prod _ e6
    _ = ∫ ω, d * ∫ z, p (ω, z) ∂μ₂ ∂m := integral_congr_ae e7
    _ = d * ∫ ω, ∫ z, p (ω, z) ∂μ₂ ∂m := integral_const_mul _ _
    _ = d * ∫ x, p x ∂m.prod μ₂ := by rw [integral_prod _ hpi]
    _ = d * ∫ x in F, q x ∂m.prod μ₂ := by rw [integral_indicator hFm]

end QuaternionicCayleyMERigidity.Lib.Taut.Quotient
