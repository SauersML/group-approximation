/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Area.Null
public import QuaternionicCayleyMERigidity.Taut.Area.Pieces
public import QuaternionicCayleyMERigidity.Taut.Area.Transfer
public import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false

/-!
# The area formula for a family of maps

Here the maps `Q ω` are continuous on `U` for every `ω`. For a measurable set of points with
invertible derivative the area formula follows from the formula for injective maps, on each of
countably many pieces. The points with derivative that is not invertible do not contribute to the
integral over `U`. If the maps are locally Lipschitz, they do not contribute to the number of
solutions either, for almost every value.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut.Area

section OneMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The area formula on a union of countably many injective pieces. -/
theorem lintegral_pieces {Q : E → E} {C : ℕ → Set E} (hC : ∀ n, MeasurableSet (C n))
    (hd : Pairwise (Disjoint on C)) (hinj : ∀ n, InjOn Q (C n))
    (hdiff : ∀ n, ∀ y ∈ C n, DifferentiableAt ℝ Q y) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in ⋃ n, C n, ENNReal.ofReal |(fderiv ℝ Q y).det| * f (Q y) ∂μ =
      ∫⁻ z, count Q (⋃ n, C n) z * f z ∂μ := by
  have hder : ∀ n, ∀ y ∈ C n, HasFDerivWithinAt Q (fderiv ℝ Q y) (C n) y := fun n y hy =>
    (hdiff n y hy).hasFDerivAt.hasFDerivWithinAt
  have himg : ∀ n, MeasurableSet (Q '' C n) := fun n =>
    measurable_image_of_fderivWithin (hC n) (hder n) (hinj n)
  have hpiece : ∀ n, ∫⁻ y in C n, ENNReal.ofReal |(fderiv ℝ Q y).det| * f (Q y) ∂μ =
      ∫⁻ z, (Q '' C n).indicator 1 z * f z ∂μ := by
    intro n
    rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul μ (hC n) (hder n) (hinj n) f,
      ← lintegral_indicator (himg n)]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ Q '' C n
    · rw [indicator_of_mem hz, indicator_of_mem hz, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
  have hsum : ∑' n, ∫⁻ z, (Q '' C n).indicator 1 z * f z ∂μ =
      ∫⁻ z, ∑' n, (Q '' C n).indicator 1 z * f z ∂μ :=
    (lintegral_tsum fun n => ((measurable_one.indicator (himg n)).mul hf).aemeasurable).symm
  rw [lintegral_iUnion hC hd, tsum_congr hpiece, hsum]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.tsum_mul_right, ← encard_eq_tsum hd hinj z, count]

end OneMap

variable {Ω E : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : Set E} {Q : Ω → E → E}

section Sets

/-- The points of `Ω × U` with invertible derivative. -/
def regular (Q : Ω → E → E) (U : Set E) : Set (Ω × E) :=
  {p | p.2 ∈ U ∧ (fderiv ℝ (Q p.1) p.2).det ≠ 0}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem measurable_det : Measurable fun L : E →L[ℝ] E => L.det :=
  ContinuousLinearMap.continuous_det.measurable

/-- A measurable condition on the Jacobian defines a measurable subset of `Ω × U`. -/
theorem measurableSet_det (hU : IsOpen U) (hm : Measurable fun p : Ω × E => Q p.1 p.2)
    (hc : ∀ ω, ContinuousOn (Q ω) U) {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet {p : Ω × E | p.2 ∈ U ∧ (fderiv ℝ (Q p.1) p.2).det ∈ S} := by
  obtain ⟨D, hD, hDQ⟩ := exists_measurable_fderiv hU hm hc
  have h : {p : Ω × E | p.2 ∈ U ∧ (fderiv ℝ (Q p.1) p.2).det ∈ S} =
      Prod.snd ⁻¹' U ∩ (fun p => (D p).det) ⁻¹' S := by
    ext p
    refine and_congr_right fun hp => ?_
    rw [mem_preimage, hDQ p hp]
  rw [h]
  exact (measurable_snd hU.measurableSet).inter (measurable_det.comp hD hS)

theorem measurableSet_regular (hU : IsOpen U) (hm : Measurable fun p : Ω × E => Q p.1 p.2)
    (hc : ∀ ω, ContinuousOn (Q ω) U) : MeasurableSet (regular Q U) :=
  measurableSet_det hU hm hc (measurableSet_singleton 0).compl

theorem measurableSet_positivePart (hU : IsOpen U) (hm : Measurable fun p : Ω × E => Q p.1 p.2)
    (hc : ∀ ω, ContinuousOn (Q ω) U) :
    MeasurableSet {p : Ω × E | p.2 ∈ positivePart (Q p.1) U} :=
  measurableSet_det hU hm hc measurableSet_Ioi

theorem measurableSet_negativePart (hU : IsOpen U) (hm : Measurable fun p : Ω × E => Q p.1 p.2)
    (hc : ∀ ω, ContinuousOn (Q ω) U) :
    MeasurableSet {p : Ω × E | p.2 ∈ negativePart (Q p.1) U} :=
  measurableSet_det hU hm hc measurableSet_Iio

end Sets

theorem signedCountMeasurable (Ω E : Type*) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : SignedCountMeasurable Ω E := by
  intro U Q hU hm hc
  have hp := measurable_count_regular hU hm hc (measurableSet_positivePart hU hm hc)
    (fun p hp => hp.1) fun p hp => hp.2.ne'
  have hn := measurable_count_regular hU hm hc (measurableSet_negativePart hU hm hc)
    (fun p hp => hp.1) fun p hp => hp.2.ne
  let Φ : ℕ∞ × ℕ∞ → ℤ := fun q => if q.1 < ⊤ ∧ q.2 < ⊤ then (q.1.toNat : ℤ) - q.2.toNat else 0
  have hΦ : Measurable Φ := .of_discrete
  have h : (fun p : Ω × E => signedCount (Q p.1) U p.2) = fun p => Φ
      (count (Q p.1) {y | (p.1, y) ∈ {p : Ω × E | p.2 ∈ positivePart (Q p.1) U}} p.2,
        count (Q p.1) {y | (p.1, y) ∈ {p : Ω × E | p.2 ∈ negativePart (Q p.1) U}} p.2) :=
    funext fun p => signedCount_eq (Q p.1) U p.2
  rw [h]
  exact hΦ.comp (hp.prodMk hn)

variable (P : Measure Ω) (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The area formula on a measurable set of points with invertible derivative. -/
theorem lintegral_regular (hU : IsOpen U) (hm : Measurable fun p : Ω × E => Q p.1 p.2)
    (hc : ∀ ω, ContinuousOn (Q ω) U) {A : Set (Ω × E)} (hA : MeasurableSet A)
    (hAr : A ⊆ regular Q U) {f : Ω × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p in A, ENNReal.ofReal |(fderiv ℝ (Q p.1) p.2).det| * f (p.1, Q p.1 p.2) ∂P.prod μ =
      ∫⁻ p, count (Q p.1) {y | (p.1, y) ∈ A} p.2 * f p ∂P.prod μ := by
  obtain ⟨C, hC, hd, hCA, hinj⟩ :=
    exists_partition hU hm hc hA (fun p hp => (hAr hp).1) fun p hp => (hAr hp).2
  obtain ⟨D, hD, hDQ⟩ := exists_measurable_fderiv hU hm hc
  have hT : Measurable fun p : Ω × E => (p.1, Q p.1 p.2) := measurable_fst.prodMk hm
  have hF : Measurable fun p : Ω × E => ENNReal.ofReal |(D p).det| * f (p.1, Q p.1 p.2) :=
    ((measurable_det.comp hD).norm.ennreal_ofReal).mul (hf.comp hT)
  have hN : Measurable fun p : Ω × E => (count (Q p.1) {y | (p.1, y) ∈ A} p.2 : ℝ≥0∞) :=
    (Measurable.of_discrete (f := fun n : ℕ∞ => (n : ℝ≥0∞))).comp
      (measurable_count_regular hU hm hc hA (fun p hp => (hAr hp).1) fun p hp => (hAr hp).2)
  have hsection : ∀ ω, ∫⁻ y, A.indicator
      (fun p : Ω × E => ENNReal.ofReal |(D p).det| * f (p.1, Q p.1 p.2)) (ω, y) ∂μ =
        ∫⁻ z, count (Q ω) {y | (ω, y) ∈ A} z * f (ω, z) ∂μ := by
    intro ω
    have hAω : MeasurableSet {y | (ω, y) ∈ A} := measurable_prodMk_left hA
    have hset : {y | (ω, y) ∈ A} = ⋃ n, {y | (ω, y) ∈ C n} := by
      ext y
      rw [← hCA]
      simp only [mem_setOf_eq, mem_iUnion]
    have hCA' : ∀ n, C n ⊆ A := fun n => hCA ▸ subset_iUnion C n
    have hpieces := lintegral_pieces μ (Q := Q ω) (C := fun n => {y | (ω, y) ∈ C n})
      (fun n => measurable_prodMk_left (hC n)) (fun n m hnm => (hd hnm).preimage (Prod.mk ω))
      (fun n y hy x hx hyx => (Prod.mk.inj (hinj n hy hx (Prod.ext rfl hyx))).2)
      (fun n y hy => differentiableAt_of_det_ne_zero (hAr (hCA' n hy)).2)
      (f := fun z => f (ω, z)) (hf.comp measurable_prodMk_left)
    rw [← hset] at hpieces
    rw [← hpieces, ← lintegral_indicator hAω]
    refine lintegral_congr fun y => ?_
    by_cases hy : (ω, y) ∈ A
    · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ {y | (ω, y) ∈ A} from hy),
        hDQ (ω, y) (hAr hy).1]
    · rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ {y | (ω, y) ∈ A} from hy)]
  calc ∫⁻ p in A, ENNReal.ofReal |(fderiv ℝ (Q p.1) p.2).det| * f (p.1, Q p.1 p.2) ∂P.prod μ
      = ∫⁻ p in A, ENNReal.ofReal |(D p).det| * f (p.1, Q p.1 p.2) ∂P.prod μ :=
        setLIntegral_congr_fun hA fun p hp => by simp only [hDQ p (hAr hp).1]
    _ = ∫⁻ p, A.indicator
          (fun p : Ω × E => ENNReal.ofReal |(D p).det| * f (p.1, Q p.1 p.2)) p ∂P.prod μ :=
        (lintegral_indicator hA _).symm
    _ = ∫⁻ ω, ∫⁻ y, A.indicator (fun p : Ω × E =>
          ENNReal.ofReal |(D p).det| * f (p.1, Q p.1 p.2)) (ω, y) ∂μ ∂P :=
        lintegral_prod _ (hF.indicator hA).aemeasurable
    _ = ∫⁻ ω, ∫⁻ z, count (Q ω) {y | (ω, y) ∈ A} z * f (ω, z) ∂μ ∂P := lintegral_congr hsection
    _ = ∫⁻ p, count (Q p.1) {y | (p.1, y) ∈ A} p.2 * f p ∂P.prod μ :=
        (lintegral_prod _ (hN.mul hf).aemeasurable).symm

omit [μ.IsAddHaarMeasure] in
/-- On a measurable subset of `Ω × U` the Jacobian is measurable. -/
theorem aemeasurable_abs_det (hU : IsOpen U) (hm : Measurable fun p : Ω × E => Q p.1 p.2)
    (hc : ∀ ω, ContinuousOn (Q ω) U) {A : Set (Ω × E)} (hA : MeasurableSet A)
    (hAU : ∀ p ∈ A, p.2 ∈ U) :
    AEMeasurable (fun p : Ω × E => ENNReal.ofReal |(fderiv ℝ (Q p.1) p.2).det|)
      ((P.prod μ).restrict A) := by
  obtain ⟨D, hD, hDQ⟩ := exists_measurable_fderiv hU hm hc
  refine ⟨fun p => ENNReal.ofReal |(D p).det|, (measurable_det.comp hD).norm.ennreal_ofReal,
    ae_restrict_of_forall_mem hA fun p hp => ?_⟩
  simp only [hDQ p (hAU p hp)]

theorem integral_regular {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hU : IsOpen U)
    (hm : Measurable fun p : Ω × E => Q p.1 p.2) (hc : ∀ ω, ContinuousOn (Q ω) U)
    {A : Set (Ω × E)} (hA : MeasurableSet A) (hAr : A ⊆ regular Q U) {f : Ω × E → F}
    (hf : AEStronglyMeasurable f (P.prod μ))
    (hint : IntegrableOn (fun p : Ω × E => (fderiv ℝ (Q p.1) p.2).det • f (p.1, Q p.1 p.2)) A
      (P.prod μ)) :
    (∀ᵐ p ∂P.prod μ, f p ≠ 0 → count (Q p.1) {y | (p.1, y) ∈ A} p.2 < ⊤) ∧
      Integrable (fun p : Ω × E =>
        ((count (Q p.1) {y | (p.1, y) ∈ A} p.2).toNat : ℝ) • f p) (P.prod μ) ∧
      ∫ p in A, |(fderiv ℝ (Q p.1) p.2).det| • f (p.1, Q p.1 p.2) ∂P.prod μ =
        ∫ p, ((count (Q p.1) {y | (p.1, y) ∈ A} p.2).toNat : ℝ) • f p ∂P.prod μ := by
  have hreal : ∀ n : ℕ∞, (n : ℝ≥0∞).toReal = n.toNat := fun n => by cases n <;> simp
  have hN : Measurable fun p : Ω × E => (count (Q p.1) {y | (p.1, y) ∈ A} p.2 : ℝ≥0∞) :=
    (Measurable.of_discrete (f := fun n : ℕ∞ => (n : ℝ≥0∞))).comp
      (measurable_count_regular hU hm hc hA (fun p hp => (hAr hp).1) fun p hp => (hAr hp).2)
  have hfin : ∫⁻ p in A, ENNReal.ofReal |(fderiv ℝ (Q p.1) p.2).det| *
      ‖f (p.1, Q p.1 p.2)‖ₑ ∂P.prod μ ≠ ∞ := by
    have h := (hasFiniteIntegral_iff_enorm.1 hint.2).ne
    simpa only [enorm_smul, Real.enorm_eq_ofReal_abs] using h
  have h := integral_transfer (T := fun p : Ω × E => (p.1, Q p.1 p.2))
    (measurable_fst.prodMk hm).aemeasurable
    (aemeasurable_abs_det P μ hU hm hc hA fun p hp => (hAr hp).1)
    (ae_of_all _ fun p => ENNReal.ofReal_lt_top) hN
    (fun g hg => lintegral_regular P μ hU hm hc hA hAr hg) hf hfin
  simpa only [hreal, ENat.toENNReal_lt_top, ENNReal.toReal_ofReal (abs_nonneg _)] using h

variable [SFinite P]

/-- The area formula with signs, for a family of continuous maps. -/
theorem signedArea_of_continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hU : IsOpen U) (hm : Measurable fun p : Ω × E => Q p.1 p.2) (hc : ∀ ω, ContinuousOn (Q ω) U)
    {f : Ω × E → F} (hf : AEStronglyMeasurable f (P.prod μ))
    (hint : Integrable (fun p : Ω × E => (fderiv ℝ (Q p.1) p.2).det • f (p.1, Q p.1 p.2))
      (P.prod (μ.restrict U))) :
    Integrable (fun p : Ω × E => (signedCount (Q p.1) U p.2 : ℝ) • f p) (P.prod μ) ∧
      ∫ p, (fderiv ℝ (Q p.1) p.2).det • f (p.1, Q p.1 p.2) ∂P.prod (μ.restrict U) =
        ∫ p, (signedCount (Q p.1) U p.2 : ℝ) • f p ∂P.prod μ := by
  have hprod : P.prod (μ.restrict U) = (P.prod μ).restrict (univ ×ˢ U) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod] at hint ⊢
  set A := {p : Ω × E | p.2 ∈ positivePart (Q p.1) U}
  set B := {p : Ω × E | p.2 ∈ negativePart (Q p.1) U}
  have hA : MeasurableSet A := measurableSet_positivePart hU hm hc
  have hB : MeasurableSet B := measurableSet_negativePart hU hm hc
  have hAU : A ⊆ univ ×ˢ U := fun p hp => ⟨mem_univ _, hp.1⟩
  have hBU : B ⊆ univ ×ˢ U := fun p hp => ⟨mem_univ _, hp.1⟩
  obtain ⟨tA, iA, eA⟩ := integral_regular P μ hU hm hc hA (fun p hp => ⟨hp.1, hp.2.ne'⟩) hf
    (IntegrableOn.mono_set hint hAU)
  obtain ⟨tB, iB, eB⟩ := integral_regular P μ hU hm hc hB (fun p hp => ⟨hp.1, hp.2.ne⟩) hf
    (IntegrableOn.mono_set hint hBU)
  have hcount : (fun p : Ω × E => ((count (Q p.1) {y | (p.1, y) ∈ A} p.2).toNat : ℝ) • f p -
      ((count (Q p.1) {y | (p.1, y) ∈ B} p.2).toNat : ℝ) • f p) =ᵐ[P.prod μ]
        fun p => (signedCount (Q p.1) U p.2 : ℝ) • f p := by
    filter_upwards [tA, tB] with p hpA hpB
    by_cases h0 : f p = 0
    · simp only [h0, smul_zero, sub_zero]
    · have hA' : count (Q p.1) (positivePart (Q p.1) U) p.2 < ⊤ := hpA h0
      have hB' : count (Q p.1) (negativePart (Q p.1) U) p.2 < ⊤ := hpB h0
      rw [signedCount_eq, if_pos ⟨hA', hB'⟩, ← sub_smul, Int.cast_sub, Int.cast_natCast,
        Int.cast_natCast]
      rfl
  refine ⟨(iA.sub iB).congr hcount, ?_⟩
  have hdisj : Disjoint A B := Set.disjoint_left.2 fun p hp hp' => lt_asymm hp.2 hp'.2
  have hunion : ∫ p in univ ×ˢ U, (fderiv ℝ (Q p.1) p.2).det • f (p.1, Q p.1 p.2) ∂P.prod μ =
      ∫ p in A ∪ B, (fderiv ℝ (Q p.1) p.2).det • f (p.1, Q p.1 p.2) ∂P.prod μ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (MeasurableSet.univ.prod
      hU.measurableSet) (union_subset hAU hBU) fun p hp => ?_
    have h0 : (fderiv ℝ (Q p.1) p.2).det = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hp.2 (Or.inr ⟨hp.1.2, h⟩)
      · exact hp.2 (Or.inl ⟨hp.1.2, h⟩)
    rw [h0, zero_smul]
  have hintA : ∫ p in A, (fderiv ℝ (Q p.1) p.2).det • f (p.1, Q p.1 p.2) ∂P.prod μ =
      ∫ p in A, |(fderiv ℝ (Q p.1) p.2).det| • f (p.1, Q p.1 p.2) ∂P.prod μ :=
    setIntegral_congr_fun hA fun p hp => by
      have hpos : 0 < (fderiv ℝ (Q p.1) p.2).det := hp.2
      simp only [abs_of_pos hpos]
  have hintB : ∫ p in B, (fderiv ℝ (Q p.1) p.2).det • f (p.1, Q p.1 p.2) ∂P.prod μ =
      -∫ p in B, |(fderiv ℝ (Q p.1) p.2).det| • f (p.1, Q p.1 p.2) ∂P.prod μ := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hB fun p hp => ?_
    have hneg : (fderiv ℝ (Q p.1) p.2).det < 0 := hp.2
    simp only [abs_of_neg hneg, neg_smul, neg_neg]
  rw [hunion, setIntegral_union hdisj hB (IntegrableOn.mono_set hint hAU)
    (IntegrableOn.mono_set hint hBU), hintA, hintB, eA, eB, ← sub_eq_add_neg,
    ← integral_sub iA iB]
  exact integral_congr_ae hcount

/-- The area formula for a family of maps that are all locally Lipschitz. -/
theorem area_of_locallyLipschitzOn (hU : IsOpen U) (hm : Measurable fun p : Ω × E => Q p.1 p.2)
    (hL : ∀ ω, LocallyLipschitzOn U (Q ω)) {f : Ω × E → ℝ≥0∞} (hf : AEMeasurable f (P.prod μ)) :
    ∫⁻ p, ENNReal.ofReal |(fderiv ℝ (Q p.1) p.2).det| * f (p.1, Q p.1 p.2)
        ∂P.prod (μ.restrict U) =
      ∫⁻ p, count (Q p.1) U p.2 * f p ∂P.prod μ := by
  have hc : ∀ ω, ContinuousOn (Q ω) U := fun ω => (hL ω).continuousOn
  have hprod : P.prod (μ.restrict U) = (P.prod μ).restrict (univ ×ˢ U) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hR : MeasurableSet (regular Q U) := measurableSet_regular hU hm hc
  have hN : Measurable fun p : Ω × E => count (Q p.1) {y | (p.1, y) ∈ regular Q U} p.2 :=
    measurable_count_regular hU hm hc hR (fun p hp => hp.1) fun p hp => hp.2
  have hUR : ∫⁻ p in univ ×ˢ U, ENNReal.ofReal |(fderiv ℝ (Q p.1) p.2).det| *
        f (p.1, Q p.1 p.2) ∂P.prod μ =
      ∫⁻ p in regular Q U, ENNReal.ofReal |(fderiv ℝ (Q p.1) p.2).det| *
        f (p.1, Q p.1 p.2) ∂P.prod μ := by
    rw [← lintegral_indicator hR, ← lintegral_indicator (MeasurableSet.univ.prod hU.measurableSet)]
    refine lintegral_congr fun p => ?_
    by_cases hpU : p.2 ∈ U
    · rw [indicator_of_mem (show p ∈ (univ : Set Ω) ×ˢ U from ⟨mem_univ _, hpU⟩)]
      by_cases hdet : (fderiv ℝ (Q p.1) p.2).det = 0
      · rw [indicator_of_notMem fun h : p ∈ regular Q U => h.2 hdet, hdet, abs_zero,
          ENNReal.ofReal_zero, zero_mul]
      · rw [indicator_of_mem (show p ∈ regular Q U from ⟨hpU, hdet⟩)]
    · rw [indicator_of_notMem fun h : p ∈ (univ : Set Ω) ×ˢ U => hpU h.2,
        indicator_of_notMem fun h : p ∈ regular Q U => hpU h.1]
  have hae : ∀ᵐ p ∂P.prod μ,
      count (Q p.1) {y | (p.1, y) ∈ regular Q U} p.2 = count (Q p.1) U p.2 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hN
      (countMeasurable Ω E hU (fun y _ => hm.comp (measurable_id.prodMk measurable_const)) hc))).2
        (ae_of_all _ fun ω => ?_)
    filter_upwards [criticalValuesNull μ hU (hL ω)] with z hz
    have hset : {y | (ω, y) ∈ regular Q U} ∩ Q ω ⁻¹' {z} = U ∩ Q ω ⁻¹' {z} := by
      ext y
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hz y h.1 h.2).2⟩, h.2⟩⟩
    exact congrArg encard hset
  rw [hprod, hUR, lintegral_transfer (T := fun p : Ω × E => (p.1, Q p.1 p.2))
    (N := fun p => (count (Q p.1) {y | (p.1, y) ∈ regular Q U} p.2 : ℝ≥0∞))
    (measurable_fst.prodMk hm).aemeasurable
    (aemeasurable_abs_det P μ hU hm hc hR fun p hp => hp.1)
    ((Measurable.of_discrete (f := fun n : ℕ∞ => (n : ℝ≥0∞))).comp hN).aemeasurable
    (fun g hg => lintegral_regular P μ hU hm hc hR Subset.rfl hg) hf]
  exact lintegral_congr_ae (hae.mono fun p hp => by simp only [hp])

end QuaternionicCayleyMERigidity.Lib.Taut.Area
