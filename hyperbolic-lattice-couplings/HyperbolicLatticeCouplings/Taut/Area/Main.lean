/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Area.Family

/-!
# The area formula with multiplicity and with signs

The statements are in `Statement.lean`. Here a family that is locally Lipschitz for almost every
parameter is changed on a null set of parameters, and one map is seen as a family over a point.
`CriticalValuesNull`, `CountMeasurable` and `SignedCountMeasurable` are proved in `Null.lean`,
`Count.lean` and `Family.lean`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace HyperbolicLatticeCouplings.Lib.Taut.Area

section Family

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E]

omit [NormedSpace ℝ E] in
/-- Change a family on a null set of parameters so that all its maps are locally Lipschitz. -/
theorem exists_locallyLipschitzOn {P : Measure Ω} {U : Set E} {Q : Ω → E → E}
    (hm : Measurable fun p : Ω × E => Q p.1 p.2) (hL : ∀ᵐ ω ∂P, LocallyLipschitzOn U (Q ω)) :
    ∃ Q' : Ω → E → E, Measurable (fun p : Ω × E => Q' p.1 p.2) ∧
      (∀ ω, LocallyLipschitzOn U (Q' ω)) ∧ ∀ᵐ ω ∂P, Q' ω = Q ω := by
  classical
  obtain ⟨t, hst, ht, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 hL)
  refine ⟨fun ω y => if ω ∈ t then 0 else Q ω y, .ite (measurable_fst ht) measurable_const hm,
    fun ω => ?_, ?_⟩
  · by_cases hω : ω ∈ t
    · simp only [ite_eq_left hω]
      exact (LocallyLipschitz.const (0 : E)).locallyLipschitzOn
    · simp only [ite_eq_right hω]
      exact by_contra fun h => hω (hst h)
  · filter_upwards [compl_mem_ae_iff.2 ht0] with ω hω
    exact funext fun y => ite_eq_right hω

variable [StandardBorelSpace Ω] [FiniteDimensional ℝ E] [BorelSpace E] (P : Measure Ω)
  (μ : Measure E)

theorem familyAEMeasurable : FamilyAEMeasurable P μ := by
  intro U Q hU hm hL
  obtain ⟨Q', hm', hL', hQ⟩ := exists_locallyLipschitzOn hm hL
  have hc : ∀ ω, ContinuousOn (Q' ω) U := fun ω => (hL' ω).continuousOn
  have h₁ : ∀ᵐ p ∂P.prod μ, Q' p.1 = Q p.1 := Measure.quasiMeasurePreserving_fst.ae hQ
  have h₂ : ∀ᵐ p ∂P.prod (μ.restrict U), Q' p.1 = Q p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hQ
  have h₃ : ∀ᵐ p ∂P.prod (μ.restrict U), p.2 ∈ U :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hU.measurableSet)
  obtain ⟨D, hD, hDQ⟩ := exists_measurable_fderiv hU hm' hc
  have hy : ∀ y ∈ U, Measurable fun ω => Q' ω y := fun y _ =>
    hm'.comp (measurable_id.prodMk measurable_const)
  refine ⟨⟨fun p => count (Q' p.1) U p.2, countMeasurable Ω E hU hy hc, h₁.mono fun p hp => ?_⟩,
    ⟨fun p => signedCount (Q' p.1) U p.2, signedCountMeasurable Ω E hU hm' hc,
      h₁.mono fun p hp => ?_⟩, ⟨fun p => (D p).det, measurable_det.comp hD, ?_⟩⟩
  · simp only [hp]
  · simp only [hp]
  · filter_upwards [h₂, h₃] with p hp hpU
    rw [hDQ p hpU, hp]

variable [SFinite P] [μ.IsAddHaarMeasure]

theorem familyAreaFormula : FamilyAreaFormula P μ := by
  intro U Q hU hm hL f hf
  obtain ⟨Q', hm', hL', hQ⟩ := exists_locallyLipschitzOn hm hL
  have h₁ : ∀ᵐ p ∂P.prod μ, Q' p.1 = Q p.1 := Measure.quasiMeasurePreserving_fst.ae hQ
  have h₂ : ∀ᵐ p ∂P.prod (μ.restrict U), Q' p.1 = Q p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hQ
  refine Eq.trans ?_ ((area_of_locallyLipschitzOn P μ hU hm' hL' hf).trans ?_)
  · exact lintegral_congr_ae (h₂.mono fun p hp => by simp only [hp])
  · exact lintegral_congr_ae (h₁.mono fun p hp => by simp only [hp])

theorem familySignedAreaFormula (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    FamilySignedAreaFormula P μ F := by
  intro U Q hU hm hL f hf hint
  obtain ⟨Q', hm', hL', hQ⟩ := exists_locallyLipschitzOn hm hL
  have h₁ : ∀ᵐ p ∂P.prod μ, Q' p.1 = Q p.1 := Measure.quasiMeasurePreserving_fst.ae hQ
  have h₂ : ∀ᵐ p ∂P.prod (μ.restrict U), Q' p.1 = Q p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hQ
  have h₃ : (fun p : Ω × E => (fderiv ℝ (Q' p.1) p.2).det • f (p.1, Q' p.1 p.2)) =ᵐ[
      P.prod (μ.restrict U)] fun p => (fderiv ℝ (Q p.1) p.2).det • f (p.1, Q p.1 p.2) :=
    h₂.mono fun p hp => by simp only [hp]
  have h₄ : (fun p : Ω × E => (signedCount (Q' p.1) U p.2 : ℝ) • f p) =ᵐ[P.prod μ]
      fun p => (signedCount (Q p.1) U p.2 : ℝ) • f p :=
    h₁.mono fun p hp => by simp only [hp]
  obtain ⟨hi, he⟩ := signedArea_of_continuousOn P μ hU hm' (fun ω => (hL' ω).continuousOn) hf
    (hint.congr h₃.symm)
  exact ⟨hi.congr h₄, (integral_congr_ae h₃).symm.trans (he.trans (integral_congr_ae h₄))⟩

end Family

section OneMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Outside `U` a map can be changed without any effect. -/
theorem exists_measurable_eqOn [MeasurableSpace E] [BorelSpace E] {U : Set E} {Q : E → E}
    (hU : IsOpen U) (hQ : LocallyLipschitzOn U Q) :
    ∃ Q' : E → E, Measurable Q' ∧ LocallyLipschitzOn U Q' ∧ (∀ y ∈ U, Q' y = Q y) ∧
      (∀ y ∈ U, fderiv ℝ Q' y = fderiv ℝ Q y) ∧ (∀ z, count Q' U z = count Q U z) ∧
        ∀ z, signedCount Q' U z = signedCount Q U z := by
  classical
  have heq : ∀ y ∈ U, U.piecewise Q (fun _ => 0) y = Q y := fun y hy => piecewise_eq_of_mem _ _ _ hy
  have hder : ∀ y ∈ U, fderiv ℝ (U.piecewise Q fun _ => 0) y = fderiv ℝ Q y := fun y hy =>
    Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (hU.mem_nhds hy) heq)
  have hset : ∀ z, U ∩ (U.piecewise Q fun _ => 0) ⁻¹' {z} = U ∩ Q ⁻¹' {z} := by
    intro z
    ext y
    refine and_congr_right fun hy => ?_
    rw [mem_preimage, mem_preimage, heq y hy]
  refine ⟨U.piecewise Q fun _ => 0, hQ.continuousOn.measurable_piecewise continuousOn_const
    hU.measurableSet, fun x hx => ?_, heq, hder, fun z => congrArg encard (hset z), fun z =>
      finsum_mem_congr (hset z) fun y hy => by rw [hder y hy.1]⟩
  obtain ⟨K, t, ht, hK⟩ := hQ hx
  refine ⟨K, t ∩ U, Filter.inter_mem ht self_mem_nhdsWithin, fun a ha b hb => ?_⟩
  rw [heq a ha.2, heq b hb.2]
  exact hK ha.1 hb.1

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

theorem areaFormula : AreaFormula μ := by
  intro U Q hU hQ f hf
  obtain ⟨Q', hm, hL, heq, hder, hcount, -⟩ := exists_measurable_eqOn hU hQ
  have h := area_of_locallyLipschitzOn (Measure.dirac ()) μ hU (Q := fun _ => Q')
    (hm.comp measurable_snd) (fun _ => hL) (f := fun p => f p.2) hf.comp_snd
  rw [Measure.dirac_prod, Measure.dirac_prod, (measurableEmbedding_prodMk_left ()).lintegral_map,
    (measurableEmbedding_prodMk_left ()).lintegral_map] at h
  calc ∫⁻ y in U, ENNReal.ofReal |(fderiv ℝ Q y).det| * f (Q y) ∂μ
      = ∫⁻ y in U, ENNReal.ofReal |(fderiv ℝ Q' y).det| * f (Q' y) ∂μ :=
        setLIntegral_congr_fun hU.measurableSet fun y hy => by simp only [heq y hy, hder y hy]
    _ = ∫⁻ z, count Q' U z * f z ∂μ := h
    _ = ∫⁻ z, count Q U z * f z ∂μ := by simp only [hcount]

theorem signedAreaFormula (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    SignedAreaFormula μ F := by
  intro U Q hU hQ f hf hint
  obtain ⟨Q', hm, hL, heq, hder, -, hcount⟩ := exists_measurable_eqOn hU hQ
  have hfun : EqOn (fun y => (fderiv ℝ Q' y).det • f (Q' y))
      (fun y => (fderiv ℝ Q y).det • f (Q y)) U := fun y hy => by
    simp only [heq y hy, hder y hy]
  have hint' : Integrable (fun y => (fderiv ℝ Q' y).det • f (Q' y)) (μ.restrict U) :=
    Integrable.congr hint (ae_restrict_of_forall_mem hU.measurableSet fun y hy => (hfun hy).symm)
  have h := signedArea_of_continuousOn (Measure.dirac ()) μ hU (Q := fun _ => Q')
    (hm.comp measurable_snd) (fun _ => hL.continuousOn) (f := fun p => f p.2) hf.comp_snd (by
      rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left ()).integrable_map_iff]
      exact hint')
  rw [Measure.dirac_prod, Measure.dirac_prod,
    (measurableEmbedding_prodMk_left ()).integrable_map_iff,
    (measurableEmbedding_prodMk_left ()).integral_map,
    (measurableEmbedding_prodMk_left ()).integral_map] at h
  have h' : Integrable (fun z => (signedCount Q' U z : ℝ) • f z) μ ∧
      ∫ y in U, (fderiv ℝ Q' y).det • f (Q' y) ∂μ = ∫ z, (signedCount Q' U z : ℝ) • f z ∂μ := h
  simp only [hcount] at h'
  exact ⟨h'.1, (setIntegral_congr_fun hU.measurableSet hfun).symm.trans h'.2⟩

end OneMap

end HyperbolicLatticeCouplings.Lib.Taut.Area
