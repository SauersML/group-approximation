/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Quotient.Statement
public import Mathlib.Order.Filter.CountableSeparatingOn

/-!
# Unfolding over a fundamental domain

An invariant function on `Ω × H₁` that is integrable over a fundamental domain is integrable over
the whole of `H₁` for almost every fixed `ω`, if one keeps only the points `y` that `Q ω` sends into
a fixed set `K j`. This is the step that turns integrability over the quotient, a statement on the
average over `ω`, into a statement about single maps `Q ω`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal Pointwise

namespace QuaternionicCayleyMERigidity.Lib.Taut.Quotient

section Product

variable {G α β : Type*} [SMul G α] [SMul G β] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableConstSMul G α] [MeasurableConstSMul G β]

instance prod_measurableConstSMul : MeasurableConstSMul G (α × β) :=
  ⟨fun g => ((measurable_const_smul g).comp measurable_fst).prodMk
    ((measurable_const_smul g).comp measurable_snd)⟩

instance prod_smulInvariantMeasure {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    [SMulInvariantMeasure G α μ] [SMulInvariantMeasure G β ν] :
    SMulInvariantMeasure G (α × β) (μ.prod ν) :=
  ⟨fun g _ hs => ((measurePreserving_smul g μ).prod (measurePreserving_smul g ν)).measure_preimage
    hs.nullMeasurableSet⟩

end Product

section General

variable {G X : Type*} [Group G] [Countable G] [MeasurableSpace X] [MulAction G X]

/-- A function that is invariant almost everywhere is almost everywhere equal to one that is
invariant everywhere. -/
theorem exists_invariant_ae_eq {E : Type*} [Zero E] {ν : Measure X} (f : X → E)
    (hf : ∀ g : G, ∀ᵐ x ∂ν, f (g • x) = f x) :
    ∃ f' : X → E, f' =ᵐ[ν] f ∧ ∀ (g : G) (x : X), f' (g • x) = f' x := by
  classical
  let F : X → E := fun x => if ∀ g : G, f (g • x) = f x then f x else 0
  have hpos : ∀ x, (∀ g : G, f (g • x) = f x) → F x = f x := fun x hx => ite_eq_left hx
  have hneg : ∀ x, (¬ ∀ g : G, f (g • x) = f x) → F x = 0 := fun x hx => ite_eq_right hx
  refine ⟨F, ?_, fun g x => ?_⟩
  · filter_upwards [ae_all_iff.2 hf] with x hx
    exact hpos x hx
  · have h1 : (∀ k : G, f (k • g • x) = f (g • x)) ↔ ∀ k : G, f (k • x) = f x := by
      constructor
      · intro h k
        have a := h (k * g⁻¹)
        have b := h g⁻¹
        rw [smul_smul, inv_mul_cancel_right] at a
        rw [inv_smul_smul] at b
        rw [a, b]
      · intro h k
        rw [smul_smul, h, h]
    by_cases hx : ∀ k : G, f (k • x) = f x
    · rw [hpos x hx, hpos (g • x) (h1.2 hx), hx g]
    · rw [hneg x hx, hneg (g • x) (mt h1.1 hx)]

omit [Countable G] in
/-- A measure with an invariant density is invariant. -/
theorem smulInvariantMeasure_withDensity [MeasurableConstSMul G X] {μ : Measure X}
    [SMulInvariantMeasure G X μ] {W : X → ℝ≥0∞} (hW : Measurable W)
    (h : ∀ g : G, ∀ᵐ x ∂μ, W (g • x) = W x) : SMulInvariantMeasure G X (μ.withDensity W) := by
  refine ⟨fun g s hs => ?_⟩
  have hg := measurePreserving_smul g μ
  rw [withDensity_apply _ (hg.measurable hs), withDensity_apply _ hs,
    ← hg.setLIntegral_comp_preimage hs hW]
  exact lintegral_congr_ae (ae_restrict_of_ae ((h g).mono fun x hx => hx.symm))

/-- Every fundamental domain contains a measurable one that is almost equal to it. -/
theorem exists_measurable_fundamentalDomain [MeasurableConstSMul G X] {μ : Measure X}
    [SMulInvariantMeasure G X μ] {s : Set X} (hs : IsFundamentalDomain G s μ) :
    ∃ t, MeasurableSet t ∧ t =ᵐ[μ] s ∧ IsFundamentalDomain G t μ := by
  obtain ⟨t, hts, ht, hte⟩ := hs.nullMeasurableSet.exists_measurable_subset_ae_eq
  have h0 : ∀ᵐ x ∂μ, x ∈ s → x ∈ t := hte.mono fun x hx hs => hx.mpr hs
  have h1 : ∀ᵐ x ∂μ, ∀ g : G, g • x ∈ s → g • x ∈ t :=
    ae_all_iff.2 fun g => (measurePreserving_smul g μ).quasiMeasurePreserving.ae h0
  refine ⟨t, ht, hte, ht.nullMeasurableSet, ?_, fun a b hab => ?_⟩
  · filter_upwards [hs.ae_covers, h1] with x ⟨g, hg⟩ hx
    exact ⟨g, hx g hg⟩
  · have h2 : AEDisjoint μ (a • s) (b • s) := hs.aedisjoint hab
    exact h2.mono (smul_set_mono hts) (smul_set_mono hts)

end General

/-- A function that is invariant under an ergodic action is constant almost everywhere. -/
theorem ae_eq_const_of_ergodic (G : Type*) {Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] {m : Measure Ω} [ErgodicSMul G Ω m] {f : Ω → ℝ} (hf : Measurable f)
    (h : ∀ g : G, ∀ᵐ ω ∂m, f (g • ω) = f ω) : ∃ c : ℝ, ∀ᵐ ω ∂m, f ω = c := by
  have h1 : ∀ U : Set ℝ, MeasurableSet U → (∀ᵐ ω ∂m, f ω ∈ U) ∨ (∀ᵐ ω ∂m, f ω ∉ U) := by
    intro U hU
    have h2 : Filter.EventuallyEmptyOrUniv (f ⁻¹' U) (ae m) := by
      refine aeconst_of_forall_preimage_smul_ae_eq G (hf hU).nullMeasurableSet fun g => ?_
      filter_upwards [h g] with ω hω
      change (f (g • ω) ∈ U) ↔ (f ω ∈ U)
      rw [hω]
    exact Filter.eventuallyEmptyOrUniv_iff.1 h2
  obtain ⟨c, hc⟩ := Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet h1
  exact ⟨c, hc⟩

section Families

variable {G Ω H₁ H₂ : Type*} [Group G] [Countable G]
  [MeasurableSpace Ω] [MeasurableSpace H₁] [MeasurableSpace H₂]
  [MulAction G Ω] [MulAction G H₁] [MulAction G H₂]
  [MeasurableConstSMul G Ω] [MeasurableConstSMul G H₁]
  {m : Measure Ω} {μ₁ : Measure H₁} [SFinite m] [SFinite μ₁]
  [SMulInvariantMeasure G Ω m] [SMulInvariantMeasure G H₁ μ₁]
  {F₁ : Set (Ω × H₁)} {Q : Ω → H₁ → H₂}

/-- **Integrability over the quotient gives integrability for single maps.** -/
theorem ae_integrableOn_preimage (hF₁ : IsFundamentalDomain G F₁ (m.prod μ₁))
    (hQ : Measurable (uncurry Q))
    (hQs : ∀ g : G, ∀ᵐ x ∂m.prod μ₁, Q (g • x.1) (g • x.2) = g • Q x.1 x.2)
    {K : ℕ → Set H₂} (hKm : ∀ j, MeasurableSet (K j)) (hK : BoundedMultiplicity G m K)
    {W : Ω → H₁ → ℝ} (hW : Measurable (uncurry W))
    (hWs : ∀ g : G, ∀ᵐ x ∂m.prod μ₁, W (g • x.1) (g • x.2) = W x.1 x.2)
    (hWi : IntegrableOn (uncurry W) F₁ (m.prod μ₁)) :
    ∀ᵐ ω ∂m, ∀ j, IntegrableOn (W ω) (Q ω ⁻¹' K j) μ₁ := by
  obtain ⟨A, hAm, hAc, hAK⟩ := hK
  have key : ∀ i j, ∀ᵐ ω ∂m, ω ∈ A i → IntegrableOn (W ω) (Q ω ⁻¹' K j) μ₁ := by
    intro i j
    obtain ⟨C, hC⟩ := hAK i j
    let S : Set (Ω × H₁) := {x | x.1 ∈ A i ∧ Q x.1 x.2 ∈ K j}
    have hS : MeasurableSet S := (measurable_fst (hAm i)).inter (hQ (hKm j))
    let f : Ω × H₁ → ℝ≥0∞ := S.indicator fun x => ‖W x.1 x.2‖ₑ
    have hWe : Measurable fun x : Ω × H₁ => ‖W x.1 x.2‖ₑ := hW.enorm
    have hf : Measurable f := hWe.indicator hS
    have h1 : ∀ᵐ x ∂m.prod μ₁, ∀ g : G, Q (g • x.1) (g • x.2) = g • Q x.1 x.2 :=
      ae_all_iff.2 hQs
    have h2 : ∀ᵐ x ∂m.prod μ₁, ∀ g : G, W (g • x.1) (g • x.2) = W x.1 x.2 := ae_all_iff.2 hWs
    have h3 : ∀ᵐ x ∂m.prod μ₁, ∀ z : H₂, {g : G | g • x.1 ∈ A i ∧ g • z ∈ K j}.encard ≤ C :=
      Measure.quasiMeasurePreserving_fst.ae hC
    have h4 : ∀ᵐ x ∂m.prod μ₁, ∑' g : G, f (g • x) ≤ (C : ℝ≥0∞) * ‖W x.1 x.2‖ₑ := by
      filter_upwards [h1, h2, h3] with x h1 h2 h3
      let P : Set G := {g : G | g • x.1 ∈ A i ∧ g • Q x.1 x.2 ∈ K j}
      have h5 : ∀ g : G, f (g • x) = P.indicator (fun _ => ‖W x.1 x.2‖ₑ) g := by
        intro g
        have h6 : g • x ∈ S ↔ g ∈ P := by
          change (g • x.1 ∈ A i ∧ Q (g • x.1) (g • x.2) ∈ K j) ↔
            (g • x.1 ∈ A i ∧ g • Q x.1 x.2 ∈ K j)
          rw [h1 g]
        by_cases h7 : g ∈ P
        · rw [indicator_of_mem h7]
          refine (indicator_of_mem (h6.2 h7) _).trans ?_
          change ‖W (g • x.1) (g • x.2)‖ₑ = _
          rw [h2 g]
        · rw [indicator_of_notMem h7]
          exact indicator_of_notMem (mt h6.1 h7) _
      have h8 : ((P.encard : ℕ∞) : ℝ≥0∞) ≤ (C : ℝ≥0∞) := by
        rw [← ENat.toENNReal_coe]
        exact ENat.toENNReal_le.2 (h3 _)
      calc ∑' g : G, f (g • x) = ∑' g : G, P.indicator (fun _ => ‖W x.1 x.2‖ₑ) g :=
            tsum_congr h5
        _ = ∑' _ : P, ‖W x.1 x.2‖ₑ := (tsum_subtype P fun _ => ‖W x.1 x.2‖ₑ).symm
        _ = P.encard * ‖W x.1 x.2‖ₑ := ENNReal.tsum_set_const _ _
        _ ≤ C * ‖W x.1 x.2‖ₑ := mul_le_mul' h8 le_rfl
    have h9 : ∫⁻ x, f x ∂m.prod μ₁ < ∞ := by
      calc ∫⁻ x, f x ∂m.prod μ₁ = ∑' g : G, ∫⁻ x in F₁, f (g • x) ∂m.prod μ₁ :=
            hF₁.lintegral_eq_tsum'' f
        _ = ∫⁻ x in F₁, ∑' g : G, f (g • x) ∂m.prod μ₁ :=
            (lintegral_tsum fun g => (hf.comp (measurable_const_smul g)).aemeasurable).symm
        _ ≤ ∫⁻ x in F₁, (C : ℝ≥0∞) * ‖W x.1 x.2‖ₑ ∂m.prod μ₁ :=
            lintegral_mono_ae (ae_restrict_of_ae h4)
        _ = C * ∫⁻ x in F₁, ‖W x.1 x.2‖ₑ ∂m.prod μ₁ :=
            lintegral_const_mul' _ _ (ENNReal.natCast_ne_top C)
        _ < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top C) hWi.2
    rw [lintegral_prod _ hf.aemeasurable] at h9
    filter_upwards [ae_lt_top hf.lintegral_prod_right' h9.ne] with ω hω hωA
    have hQω : Measurable (Q ω) := hQ.of_uncurry_left
    have hWω : Measurable (W ω) := hW.of_uncurry_left
    refine ⟨hWω.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← lintegral_indicator (hQω (hKm j))]
    refine lt_of_eq_of_lt (lintegral_congr fun y => ?_) hω
    by_cases hy : Q ω y ∈ K j
    · rw [indicator_of_mem (show y ∈ Q ω ⁻¹' K j from hy)]
      exact (indicator_of_mem (show (ω, y) ∈ S from ⟨hωA, hy⟩)
        fun x : Ω × H₁ => ‖W x.1 x.2‖ₑ).symm
    · rw [indicator_of_notMem (show y ∉ Q ω ⁻¹' K j from hy)]
      exact (indicator_of_notMem (show (ω, y) ∉ S from fun h => hy h.2)
        fun x : Ω × H₁ => ‖W x.1 x.2‖ₑ).symm
  filter_upwards [hAc, ae_all_iff.2 fun i => ae_all_iff.2 (key i)] with ω ⟨i, hi⟩ h j
  exact h i j hi

end Families

end QuaternionicCayleyMERigidity.Lib.Taut.Quotient
