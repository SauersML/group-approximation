/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Taut.Deform.Theorem

/-!
# Isometries from nonzero degrees

`Deform.exists_equivariant_isometries` gets the non-vanishing of the degrees of the natural maps
from maps with integrable minors. Here the non-vanishing is a hypothesis, and nothing is assumed
about integrability. The code is that of `Taut/Deform/Theorem.lean` otherwise.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace RankOneMERigidity.Lib.Taut.Deform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {B : Type*} [MeasurableSpace B] {𝓗 : Space E B}

/-- The end of the proof of Theorem 1, with the non-vanishing of the two degrees as the
hypothesis `hne`. No map with integrable minors is used. -/
theorem exists_isometries_of_degree_ne_zero [MeasurableSingletonClass B] (𝓑 : Barycentre 𝓗)
    (hN : 4 ≤ Module.finrank ℝ E) {Γ : Type*} [Group Γ] [Countable Γ] [MulAction Γ E]
    [MulAction Γ B] (hΓ : IsometricAction 𝓗 𝓑 Γ) {Ω : Type*} [MeasurableSpace Ω]
    [MulAction (Γ × Γ) Ω] {m : Measure Ω} [SFinite m] (hm : m ≠ 0)
    (hinv : ∀ γ : Γ × Γ, MeasurePreserving (fun ω : Ω => γ • ω) m m)
    -- the fundamental domains
    {X : Bool → Set Ω} (hXm : ∀ i, MeasurableSet (X i)) (hXf : ∀ i, m (X i) ≠ ∞)
    (hX : ∀ i, ∀ᵐ ω ∂m, ∃ γ : Γ × Γ, side i γ = 1 ∧ γ • ω ∈ X i)
    {D : Set E} (hDm : MeasurableSet D) (hDf : 𝓗.vol D ≠ ∞)
    (hD : ∀ᵐ y ∂𝓗.vol, ∃ g : Γ, g • y ∈ D)
    -- Lemma 1: the boundary maps
    {Φ : Bool → Ω × B → B} (hΦm : ∀ i, Measurable (Φ i))
    (hΦ : ∀ i, ∀ γ : Γ × Γ, ∀ᵐ ω ∂m, ∀ᵐ b ∂𝓗.ν 0,
      Φ i (γ • ω, side i γ • b) = side (!i) γ • Φ i (ω, b))
    (hΦa : ∀ i, ∀ᵐ ω ∂m, ∀ c, 𝓗.ν 0 {b | Φ i (ω, b) = c} = 0)
    -- Lemma 4: the maps have a degree
    (lemma4 : ∀ (i j : Bool) (Q : Ω → E → E), (Measurable fun p : Ω × E => Q p.1 p.2) →
      (∀ ω, ContDiff ℝ 1 (Q ω)) → Equivariant (Γ := Γ) m i j Q →
      (∀ k, k = Module.finrank ℝ E - 1 ∨ k = Module.finrank ℝ E →
        Integrable (fun p : Ω × E => minorNorm k (frameDeriv 𝓗.L (Q p.1) p.2))
          ((m.prod 𝓗.vol).restrict (X i ×ˢ D))) →
      ∃ d : ℤ, HasDegree ((m.prod 𝓗.vol).restrict (X i ×ˢ D))
        ((m.prod 𝓗.vol).restrict (X j ×ˢ D)) (Invariant (Γ := Γ) m j)
        (fun p => (frameDeriv 𝓗.L (Q p.1) p.2).det) Q d)
    -- the degrees of the natural maps are not zero
    (hne : ∀ Ψ : Bool → Ω × B → B, (∀ i, Measurable (Ψ i)) →
      (∀ i ω, Admissible 𝓗 fun b => Ψ i (ω, b)) →
      (∀ i, ∀ γ : Γ × Γ, ∀ᵐ ω ∂m, ∀ᵐ b ∂𝓗.ν 0,
        Ψ i (γ • ω, side i γ • b) = side (!i) γ • Ψ i (ω, b)) →
      ∀ (i : Bool) (d : ℤ), HasDegree ((m.prod 𝓗.vol).restrict (X i ×ˢ D))
        ((m.prod 𝓗.vol).restrict (X (!i) ×ˢ D)) (Invariant (Γ := Γ) m (!i))
        (fun p => (frameDeriv 𝓗.L (natural 𝓑 fun b => Ψ i (p.1, b)) p.2).det)
        (fun ω => natural 𝓑 fun b => Ψ i (ω, b)) d → d ≠ 0) :
    ∃ Θ : Ω → E → E, (∀ y, Measurable fun ω => Θ ω y) ∧
      (∀ ω, Function.Bijective (Θ ω) ∧ ∀ y z, 𝓗.dist (Θ ω y) (Θ ω z) = 𝓗.dist y z) ∧
      Equivariant (Γ := Γ) m true false Θ := by
  classical
  -- the boundary maps, changed on a null set
  choose Φ' hΦ'm ha hΦ' using fun i => exists_admissible (hΦm i) (hΦa i)
  have hΦe : ∀ i, ∀ γ : Γ × Γ, ∀ᵐ ω ∂m, ∀ᵐ b ∂𝓗.ν 0,
      Φ' i (γ • ω, side i γ • b) = side (!i) γ • Φ' i (ω, b) := by
    intro i γ
    filter_upwards [hΦ i γ, hΦ' i, (hinv γ).quasiMeasurePreserving.ae (hΦ' i)] with ω h1 h2 h3
    filter_upwards [h1] with b hb
    rw [h2 b, h3 (side i γ • b), hb]
  -- the natural maps
  have hFm : ∀ i, Measurable fun p : Ω × E => natural 𝓑 (fun b => Φ' i (p.1, b)) p.2 := fun i =>
    measurable_natural 𝓑 (hΦ'm i) (ha i)
  have hFc : ∀ i ω, ContDiff ℝ 1 (natural 𝓑 fun b => Φ' i (ω, b)) := fun i ω =>
    contDiff_natural 𝓑 (ha i ω)
  have hFe : ∀ i, Equivariant (Γ := Γ) m i (!i) fun ω => natural 𝓑 fun b => Φ' i (ω, b) := fun i =>
    equivariant_natural hΓ (ha i) (hΦe i)
  have hJm : ∀ i, Measurable fun p : Ω × E =>
      (frameDeriv 𝓗.L (natural 𝓑 fun b => Φ' i (p.1, b)) p.2).det := fun i =>
    ContinuousLinearMap.continuous_det.measurable.comp (measurable_frameDeriv
      (Q := fun ω => natural 𝓑 fun b => Φ' i (ω, b)) 𝓗.L_cont (hFm i) fun ω =>
        (hFc i ω).differentiable one_ne_zero)
  -- the measures on the quotients
  have hfin : ∀ i, IsFiniteMeasure ((m.prod 𝓗.vol).restrict (X i ×ˢ D)) := fun i => ⟨by
    rw [Measure.restrict_apply_univ, Measure.prod_prod]
    exact ENNReal.mul_lt_top (hXf i).lt_top hDf.lt_top⟩
  have hne0 : ∀ i, (m.prod 𝓗.vol).restrict (X i ×ˢ D) ≠ 0 := by
    intro i h
    have h1 := ae_ae_of_ae_restrict hinv hΓ.measurePreserving i (hXm i) (hX i) hDm hD
      (P := fun _ => False) (fun _ => ae_of_all _ fun _ _ h => h) (by rw [h]; simp)
    refine hm (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 (h1.mono fun ω hω => ?_)))
    exact vol_ne_zero (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 hω))
  -- the natural maps have degrees, and these are not zero
  have hdeg : ∀ i, ∃ d : ℤ, HasDegree ((m.prod 𝓗.vol).restrict (X i ×ˢ D))
      ((m.prod 𝓗.vol).restrict (X (!i) ×ˢ D)) (Invariant (Γ := Γ) m (!i))
      (fun p => (frameDeriv 𝓗.L (natural 𝓑 fun b => Φ' i (p.1, b)) p.2).det)
      (fun ω => natural 𝓑 fun b => Φ' i (ω, b)) d := by
    intro i
    haveI := hfin i
    refine lemma4 i (!i) (fun ω => natural 𝓑 fun b => Φ' i (ω, b)) (hFm i) (hFc i) (hFe i) fun k hk => ?_
    exact integrable_minorNorm (Q := fun ω => natural 𝓑 fun b => Φ' i (ω, b)) (hFm i) (hFc i)
      (integrable_const _)
      fun p => minorNorm_natural_le 𝓑 (ha i p.1) (by omega) p.2
  obtain ⟨d, hd⟩ : ∃ d : ℤ, HasDegree ((m.prod 𝓗.vol).restrict (X true ×ˢ D))
      ((m.prod 𝓗.vol).restrict (X false ×ˢ D)) (Invariant (Γ := Γ) m false)
      (fun p => (frameDeriv 𝓗.L (natural 𝓑 fun b => Φ' true (p.1, b)) p.2).det)
      (fun ω => natural 𝓑 fun b => Φ' true (ω, b)) d := hdeg true
  obtain ⟨d', hd'⟩ : ∃ d : ℤ, HasDegree ((m.prod 𝓗.vol).restrict (X false ×ˢ D))
      ((m.prod 𝓗.vol).restrict (X true ×ˢ D)) (Invariant (Γ := Γ) m true)
      (fun p => (frameDeriv 𝓗.L (natural 𝓑 fun b => Φ' false (p.1, b)) p.2).det)
      (fun ω => natural 𝓑 fun b => Φ' false (ω, b)) d := hdeg false
  have hd0 : d ≠ 0 := hne Φ' hΦ'm ha hΦe true d hd
  have hd'0 : d' ≠ 0 := hne Φ' hΦ'm ha hΦe false d' hd'
  -- so the volumes are equal and the Jacobians are `±1`
  have hjac : ∀ᵐ ω ∂m, ∀ y,
      |(frameDeriv 𝓗.L (natural 𝓑 fun b => Φ' true (ω, b)) y).det| = 1 := by
    haveI := hfin true
    haveI := hfin false
    have h1 := (abs_jac_eq_one (Inv₁ := Invariant (Γ := Γ) m true)
      (Inv₂ := Invariant (Γ := Γ) m false) (fun _ => ae_of_all _ fun _ _ => rfl)
      (fun _ => ae_of_all _ fun _ _ => rfl) hd hd' hd0 hd'0 (hJm true).aestronglyMeasurable
      (ae_of_all _ fun p => (𝓑.jac _ (ha true p.1).measurable (ha true p.1).noAtoms p.2).1)
      (ae_of_all _ fun p => (𝓑.jac _ (ha false p.1).measurable (ha false p.1).noAtoms p.2).1)).2
    have h2 := ae_ae_of_ae_restrict hinv hΓ.measurePreserving true (hXm true) (hX true) hDm hD
      (P := fun p : Ω × E =>
        |(frameDeriv 𝓗.L (natural 𝓑 fun b => Φ' true (p.1, b)) p.2).det| = 1) (fun γ => by
        filter_upwards [invariant_det (F := fun ω => natural 𝓑 fun b => Φ' true (ω, b)) hΓ (hFc true)
          (hFe true) γ] with ω hω y h
        have h3 : (frameDeriv 𝓗.L (natural 𝓑 fun b => Φ' true (γ • ω, b)) (side true γ • y)).det =
            (frameDeriv 𝓗.L (natural 𝓑 fun b => Φ' true (ω, b)) y).det := hω y
        change |(frameDeriv 𝓗.L (natural 𝓑 fun b => Φ' true (ω, b)) y).det| = 1
        rw [← h3]
        exact h) h1
    filter_upwards [h2] with ω hω
    have h3 : Continuous fun y => (frameDeriv 𝓗.L (natural 𝓑 fun b => Φ' true (ω, b)) y).det :=
      ContinuousLinearMap.continuous_det.comp
        (((𝓗.L_cont.comp (hFc true ω).continuous).clm_comp
          ((hFc true ω).continuous_fderiv one_ne_zero)).clm_comp (continuous_symm 𝓗.L_cont))
    have h4 := (Continuous.ae_eq_iff_eq (volume : Measure E) h3.abs continuous_const).1
      (volume_absolutelyContinuous.ae_le hω)
    exact fun y => congrFun h4 y
  -- the isometries, changed on a null set
  obtain ⟨T, hTs, hT, hT0⟩ : ∃ T : Set Ω, {ω | ¬∀ y,
      |(frameDeriv 𝓗.L (natural 𝓑 fun b => Φ' true (ω, b)) y).det| = 1} ⊆ T ∧
      MeasurableSet T ∧ m T = 0 :=
    ⟨toMeasurable m _, subset_toMeasurable m _, measurableSet_toMeasurable m _,
      (measure_toMeasurable _).trans (ae_iff.1 hjac)⟩
  refine ⟨fun ω => if ω ∈ T then id else natural 𝓑 fun b => Φ' true (ω, b), fun y => ?_,
    fun ω => ?_, fun γ => ?_⟩
  · change Measurable fun ω => (if ω ∈ T then id else natural 𝓑 fun b => Φ' true (ω, b)) y
    have h1 : (fun ω => (if ω ∈ T then id else natural 𝓑 fun b => Φ' true (ω, b)) y) =
        fun ω => if ω ∈ T then y else natural 𝓑 (fun b => Φ' true (ω, b)) y := by
      funext ω
      split_ifs <;> rfl
    rw [h1]
    exact Measurable.ite hT measurable_const ((hFm true).comp measurable_prodMk_right)
  · by_cases hω : ω ∈ T
    · simp only [if_pos hω]
      exact ⟨Function.bijective_id, fun _ _ => rfl⟩
    · simp only [if_neg hω]
      refine natural_isometry 𝓑 (ha true ω) ?_
      by_contra h
      exact hω (hTs h)
  · have h1 := measure_eq_zero_iff_ae_notMem.1 hT0
    filter_upwards [h1, (hinv γ).quasiMeasurePreserving.ae h1, hFe true γ] with ω h2 h3 h4 y
    simp only [if_neg h2, if_neg h3]
    exact h4 y

end RankOneMERigidity.Lib.Taut.Deform
