/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Counting over a fundamental domain

A countable group `K` acts on a measure space and preserves the measure. If `W₂` is a fundamental
domain and `W₁` any measurable set, then the integral of an invariant function over `W₁` is its
integral over `W₂`, where each point counts as often as its orbit meets `W₁` (`lintegral_count`).
This one formula gives every exchange of fundamental domains that is needed for couplings.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace QuaternionicCayleyMERigidity.Lib.Taut.Couplings

variable {K Z : Type*} [Group K] [MulAction K Z] {W₁ W₂ : Set Z}

theorem tsum_indicator_eq_one {z : Z} (h : ∃! k : K, k • z ∈ W₁) :
    ∑' k : K, W₁.indicator (1 : Z → ℝ≥0∞) (k • z) = 1 := by
  obtain ⟨k, hk, hu⟩ := h
  have hk' : k • z ∈ W₁ := hk
  rw [tsum_eq_single k fun k' hne => indicator_of_notMem (fun h' => hne (hu k' h')) _,
    indicator_of_mem hk', Pi.one_apply]

variable [MeasurableSpace Z] {M : Measure Z}

theorem isFundamentalDomain_of_ae (hW : MeasurableSet W₂)
    (h : ∀ᵐ z ∂M, ∃! k : K, k • z ∈ W₂) : IsFundamentalDomain K W₂ M where
  nullMeasurableSet := hW.nullMeasurableSet
  ae_covers := h.mono fun z hz => hz.exists
  aedisjoint := by
    intro a b hab
    change M (a • W₂ ∩ b • W₂) = 0
    refine measure_mono_null (t := {z | ¬ ∃! k : K, k • z ∈ W₂}) ?_ (ae_iff.1 h)
    rintro z ⟨ha, hb⟩
    rw [mem_setOf_eq]
    intro hz
    rw [mem_smul_set_iff_inv_smul_mem] at ha hb
    exact hab (inv_injective (hz.unique ha hb))

variable [Countable K]

/-- The integral of an invariant function over any set `W₁`, computed on a fundamental domain. -/
theorem lintegral_count (hK : ∀ k : K, MeasurePreserving (fun z : Z => k • z) M M)
    (h₁ : MeasurableSet W₁) (h₂ : MeasurableSet W₂) (hW₂ : ∀ᵐ z ∂M, ∃! k : K, k • z ∈ W₂)
    {f : Z → ℝ≥0∞} (hf : Measurable f) (hfi : ∀ k : K, ∀ᵐ z ∂M, f (k • z) = f z) :
    ∫⁻ z in W₁, f z ∂M = ∫⁻ z in W₂, (∑' k : K, W₁.indicator 1 (k • z)) * f z ∂M := by
  haveI : MeasurableConstSMul K Z := ⟨fun k => (hK k).measurable⟩
  haveI : SMulInvariantMeasure K Z M :=
    ⟨fun k s hs => (hK k).measure_preimage hs.nullMeasurableSet⟩
  have key : ∀ k : K, Measurable fun z => W₁.indicator f (k • z) := fun k =>
    (hf.indicator h₁).comp (hK k).measurable
  rw [← lintegral_indicator h₁, (isFundamentalDomain_of_ae h₂ hW₂).lintegral_eq_tsum'',
    ← lintegral_tsum fun k => (key k).aemeasurable]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_all_iff.2 hfi] with z hz
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun k => ?_
  by_cases h : k • z ∈ W₁
  · rw [indicator_of_mem h, indicator_of_mem h, hz k, Pi.one_apply, one_mul]
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]

/-- An invariant function has the same integral over any two fundamental domains. -/
theorem lintegral_domain_eq (hK : ∀ k : K, MeasurePreserving (fun z : Z => k • z) M M)
    (h₁ : MeasurableSet W₁) (h₂ : MeasurableSet W₂) (hW₁ : ∀ᵐ z ∂M, ∃! k : K, k • z ∈ W₁)
    (hW₂ : ∀ᵐ z ∂M, ∃! k : K, k • z ∈ W₂) {f : Z → ℝ≥0∞} (hf : Measurable f)
    (hfi : ∀ k : K, ∀ᵐ z ∂M, f (k • z) = f z) :
    ∫⁻ z in W₁, f z ∂M = ∫⁻ z in W₂, f z ∂M := by
  rw [lintegral_count hK h₁ h₂ hW₂ hf hfi]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hW₁] with z hz
  rw [tsum_indicator_eq_one hz, one_mul]

/-- An invariant set meets any two fundamental domains in sets of the same measure. -/
theorem measure_inter_domain_eq (hK : ∀ k : K, MeasurePreserving (fun z : Z => k • z) M M)
    (h₁ : MeasurableSet W₁) (h₂ : MeasurableSet W₂) (hW₁ : ∀ᵐ z ∂M, ∃! k : K, k • z ∈ W₁)
    (hW₂ : ∀ᵐ z ∂M, ∃! k : K, k • z ∈ W₂) {S : Set Z} (hS : MeasurableSet S)
    (hSi : ∀ k : K, ∀ᵐ z ∂M, k • z ∈ S ↔ z ∈ S) : M (S ∩ W₁) = M (S ∩ W₂) := by
  have h := lintegral_domain_eq hK h₁ h₂ hW₁ hW₂ (f := S.indicator 1) (measurable_one.indicator hS)
    fun k => (hSi k).mono fun z hz => by
      by_cases h : z ∈ S
      · rw [indicator_of_mem h, indicator_of_mem (hz.2 h), Pi.one_apply, Pi.one_apply]
      · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (hz.1 h')]
  rwa [lintegral_indicator_one hS, lintegral_indicator_one hS, Measure.restrict_apply hS,
    Measure.restrict_apply hS] at h

/-- If almost every orbit meets `W₁` at most `n` times, then `W₁` is at most `n` times as large as a
fundamental domain. -/
theorem measure_le_of_count (hK : ∀ k : K, MeasurePreserving (fun z : Z => k • z) M M)
    (h₁ : MeasurableSet W₁) (h₂ : MeasurableSet W₂) (hW₂ : ∀ᵐ z ∂M, ∃! k : K, k • z ∈ W₂) (n : ℕ)
    (hc : ∀ᵐ z ∂M, ∃ s : Finset K, s.card ≤ n ∧ ∀ k : K, k • z ∈ W₁ → k ∈ s) :
    M W₁ ≤ n * M W₂ := by
  calc M W₁ = ∫⁻ _ in W₁, 1 ∂M := (setLIntegral_one W₁).symm
    _ = ∫⁻ z in W₂, (∑' k : K, W₁.indicator 1 (k • z)) * 1 ∂M :=
        lintegral_count hK h₁ h₂ hW₂ (f := fun _ => 1) measurable_const
          fun k => Filter.Eventually.of_forall fun z => rfl
    _ ≤ ∫⁻ _ in W₂, (n : ℝ≥0∞) ∂M := by
        refine lintegral_mono_ae (ae_restrict_of_ae (hc.mono ?_))
        rintro z ⟨s, hs, hsub⟩
        rw [mul_one, tsum_eq_sum (s := s) fun k hk =>
          indicator_of_notMem (fun h => hk (hsub k h)) _]
        calc ∑ k ∈ s, W₁.indicator (1 : Z → ℝ≥0∞) (k • z) ≤ ∑ _k ∈ s, (1 : ℝ≥0∞) :=
              Finset.sum_le_sum fun k _ => by
                by_cases h : k • z ∈ W₁
                · rw [indicator_of_mem h, Pi.one_apply]
                · rw [indicator_of_notMem h]
                  exact zero_le
          _ = (s.card : ℝ≥0∞) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (n : ℝ≥0∞) := by exact_mod_cast hs
    _ = n * M W₂ := setLIntegral_const W₂ _

/-- The measure of a set is the sum of the measures of its pieces, moved into a fundamental
domain. -/
theorem measure_eq_tsum_domain (hK : ∀ k : K, MeasurePreserving (fun z : Z => k • z) M M)
    (h₁ : MeasurableSet W₁) (h₂ : MeasurableSet W₂) (hW₂ : ∀ᵐ z ∂M, ∃! k : K, k • z ∈ W₂) :
    M W₁ = ∑' k : K, M ((fun z => k • z) ⁻¹' W₁ ∩ W₂) := by
  haveI : MeasurableConstSMul K Z := ⟨fun k => (hK k).measurable⟩
  haveI : SMulInvariantMeasure K Z M :=
    ⟨fun k s hs => (hK k).measure_preimage hs.nullMeasurableSet⟩
  rw [← lintegral_indicator_one h₁, (isFundamentalDomain_of_ae h₂ hW₂).lintegral_eq_tsum'']
  refine tsum_congr fun k => ?_
  have hk : MeasurableSet ((fun z : Z => k • z) ⁻¹' W₁) := (hK k).measurable h₁
  rw [← Measure.restrict_apply hk, ← lintegral_indicator_one hk]
  exact lintegral_congr fun z => rfl

end QuaternionicCayleyMERigidity.Lib.Taut.Couplings
