/-
Source: OpenAI, https://github.com/openai/math, commit d8a83e95f2784780115951f4e26343f0de305676,
the lemmas initial_correlation_zero and compact_zero_entropy_no_witness of
lean/OAI/Dynamics/MultipleMixing/WeakLimits.lean, written for Lean and Mathlib 4.34.1.
Apache License 2.0, see the file LICENSE.
Changed here: time is a group that needn't be commutative; entropy is replaced by continuity.
-/
module

public import MixingOfAllOrders.LimitLaws
public import MixingOfAllOrders.Blocks
public import MixingOfAllOrders.MultipleMixing.Saturation

/-! # Piece 8. Pieces 3 and 5 together: no witness against mixing of higher order -/

@[expose] public section

namespace OAI.Rokhlin.ArrayObjects

open MeasureTheory Filter TopologicalSpace MixingOfAllOrders
open scoped Topology
universe u v

/-- Limit laws over a mixing system have no correlation, if one of the functions has mean zero. The
laws are an object over themselves; it has a saturated extension, and there piece 5 applies. -/
theorem initial_correlation_zero {I : Type u} [Fintype I] [DecidableEq I]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Countable Γ]
    {X : StandardSpace.{u}} {T : Γ → X ≃ᵐ X} (base : InitialLaws I X T)
    (hk : 3 ≤ Fintype.card I) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : (base.law 0).map (zeroEquiv I X) = μ) (hT : ∀ g, MeasurePreserving (T g) μ μ)
    {F : Filter Γ} (hmix : MixingAlong (fun g => ⇑(T g)) μ F) (hreach : OpenSubgroupsReach F)
    (i : I) (f : I → X → ℂ) (hf : ∀ j, Measurable (f j)) (hb : ∀ j x, ‖f j x‖ ≤ 1)
    (hcenter : ∫ x, f i x ∂μ = 0) :
    (∫ y, ∏ j, f j (zeroEquiv I X (plane 0 0 j y)) ∂base.law 1) = 0 := by
  obtain ⟨M, -, hM⟩ := Object.Saturating.exists_saturated_extension (initialObject base)
  have hμM : M.localLaw.map M.x = μ := by
    have he : M.x ∘ zeroEquiv I M.Y = zeroEquiv I X ∘ amap M.x 0 := rfl
    rw [Object.localLaw, Measure.map_map M.measurable_x (zeroEquiv I M.Y).measurable, he,
      ← Measure.map_map (zeroEquiv I X).measurable (measurable_amap M.measurable_x 0),
      M.over_base, hμ]
  have h := Object.Rolled.saturated_correlation_zero M hM hk hμM hT hmix hreach (f i) (hf i)
    (hb i) hcenter i (fun j => f j ∘ M.x ∘ zeroEquiv I M.Y)
    (fun j => (hf j).comp (M.measurable_x.comp (zeroEquiv I M.Y).measurable))
    (fun j _ => hb j _) (fun _ => rfl)
  have hF : Measurable fun y : Arr I X 1 => ∏ j, f j (zeroEquiv I X (plane 0 0 j y)) :=
    Finset.measurable_prod _ fun j _ =>
      (hf j).comp ((zeroEquiv I X).measurable.comp (measurable_plane _ _ _))
  rw [← M.over_base 1, integral_map (measurable_amap M.measurable_x 1).aemeasurable
    hF.aestronglyMeasurable]
  exact h

variable {I : Type u} [Fintype I] [DecidableEq I]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Countable Γ]
  {X : StandardSpace.{u}} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MetrizableSpace X] [BorelSpace X]

/-- **No witness.** If all lower orders hold along the tuples `d b`, a correlation of `card I`
functions, one of them with mean zero, can't stay above a `δ > 0`. -/
theorem no_witness (hk : 3 ≤ Fintype.card I)
    (T : Γ → X ≃ₜ X) (hmul : ∀ g h, ⇑(T (g * h)) = T g ∘ T h)
    (μ : ProbabilityMeasure X)
    (hμ : ∀ g, MeasurePreserving (T g) (μ : Measure X) (μ : Measure X))
    (hcont : ContinuousTime (fun g => ⇑(T g)) (μ : Measure X))
    {F : Filter Γ} (hmix : MixingAlong (fun g => ⇑(T g)) (μ : Measure X) F)
    (hreach : OpenSubgroupsReach F)
    (d : ℕ → I → Γ) (hcentral : ∀ i, AsymptoticallyCentral fun b => d b i)
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set X,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun b => (μ : Measure X) (⋂ j : J, T (d b j) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, (μ : Measure X) (s j))))
    (i : I) (f : I → C(X, ℝ)) (hb : ∀ j x, |f j x| ≤ 1)
    (hcenter : ∫ x, f i x ∂(μ : Measure X) = 0) (δ : ℝ) (hδ : 0 < δ)
    (hc : ∀ b, δ ≤ ∫ x, ∏ j, f j (T (d b j) x) ∂(μ : Measure X)) : False := by
  obtain ⟨base, h0, hcorr⟩ := exists_limitLaws T hmul μ hμ hcont d hcentral hrect
  have hz := initial_correlation_zero base hk h0 (fun g => hμ g) hmix hreach i
    (fun j x => (f j x : ℂ))
    (fun j => Complex.continuous_ofReal.measurable.comp (f j).continuous.measurable)
    (fun j x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb j x)
    (by rw [integral_complex_ofReal, hcenter, Complex.ofReal_zero])
  have hre : (∫ y, ∏ j, f j (zeroEquiv I X (plane 0 0 j y)) ∂base.law 1) = 0 := by
    have hh := congrArg Complex.re hz
    simpa only [← Complex.ofReal_prod, integral_complex_ofReal, Complex.ofReal_re,
      Complex.zero_re] using hh
  exact absurd (hcorr f δ hc) (by rw [hre]; exact not_le_of_gt hδ)

end OAI.Rokhlin.ArrayObjects
