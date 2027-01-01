/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Integrable.Change
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Sections that cannot be improved much

`exists_minimal_section`: if some section has a displacement with a finite moment of order `q ≤ 1`,
then there is a section `z` with a finite moment such that every other section `w` satisfies

  `∫ (disp z) ^ q ≤ ∫ (disp w) ^ q + δ * ∫ d(z, w) ^ q`.

This is Ekeland's principle for the space of sections.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open QuaternionicCayleyMERigidity.Lib.WordMetric
open scoped ENNReal Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

variable {G X H : Type*} [Group G] [MulAction G X] [Group H] [MeasurableSpace X]
  [MeasurableConstSMul G X] {S : Finset G} {T : Set H} {c : G → X → H}

/-- The moment of the displacement, with values in `[0, ∞]`. -/
noncomputable def cost (μ : Measure X) (S : Finset G) (T : Set H) (c : G → X → H) (q : ℝ)
    (z : X → H) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((disp S T c z x : ℝ) ^ q) ∂μ

/-- The distance between two sections, with values in `[0, ∞]`. -/
noncomputable def gapDist (μ : Measure X) (T : Set H) (q δ : ℝ) (z w : X → H) : ℝ≥0∞ :=
  ENNReal.ofReal δ * ∫⁻ x, ENNReal.ofReal ((wordDist T (z x) (w x) : ℝ) ^ q) ∂μ

section

variable [Countable H] {μ : Measure X} {q δ : ℝ}

theorem measurable_disp_rpow (hsys : IsSystem S T c) (q : ℝ) {z : X → H} (hz : HasLevels z) :
    Measurable fun x => (disp S T c z x : ℝ) ^ q :=
  (measurable_disp_real S T hsys.levels hz).pow_const q

omit [Group G] [MulAction G X] [MeasurableConstSMul G X] in
theorem measurable_wordDist_rpow (T : Set H) (q : ℝ) {z w : X → H} (hz : HasLevels z)
    (hw : HasLevels w) : Measurable fun x => (wordDist T (z x) (w x) : ℝ) ^ q :=
  hz.measurable₂ hw fun a b => (wordDist T a b : ℝ) ^ q

omit [Group G] [MulAction G X] [MeasurableConstSMul G X] [Countable H] in
theorem gapDist_self (hq : 0 < q) (z : X → H) : gapDist μ T q δ z z = 0 := by
  simp only [gapDist, wordDist_self, Nat.cast_zero, Real.zero_rpow hq.ne', ENNReal.ofReal_zero,
    lintegral_zero, mul_zero]

omit [Group G] [MulAction G X] [MeasurableConstSMul G X] in
theorem gapDist_triangle (hT : IsSymmetricGeneratingSet T) (hq0 : 0 < q) (hq1 : q ≤ 1)
    {z w v : X → H} (hz : HasLevels z) (hw : HasLevels w) :
    gapDist μ T q δ z v ≤ gapDist μ T q δ z w + gapDist μ T q δ w v := by
  rw [gapDist, gapDist, gapDist, ← mul_add,
    ← lintegral_add_left (measurable_wordDist_rpow T q hz hw).ennreal_ofReal]
  refine mul_le_mul' le_rfl (lintegral_mono fun x => ?_)
  have h0 : ∀ a b : H, 0 ≤ (wordDist T a b : ℝ) := fun a b => Nat.cast_nonneg _
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg (h0 _ _) q) (Real.rpow_nonneg (h0 _ _) q)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (wordDist T (z x) (v x) : ℝ) ≤ wordDist T (z x) (w x) + wordDist T (w x) (v x) := by
    exact_mod_cast wordDist_triangle hT (z x) (w x) (v x)
  exact (Real.rpow_le_rpow (h0 _ _) h1 hq0.le).trans
    (Real.rpow_add_le_add_rpow (h0 _ _) (h0 _ _) hq0.le hq1)

omit [Group G] [MulAction G X] [MeasurableConstSMul G X] in
/-- The set where two sections differ is controlled by their distance. -/
theorem measure_ne_le_gapDist (hT : IsSymmetricGeneratingSet T) (hq : 0 < q) {z w : X → H}
    (hz : HasLevels z) (hw : HasLevels w) :
    ENNReal.ofReal δ * μ {x | z x ≠ w x} ≤ gapDist μ T q δ z w := by
  refine mul_le_mul' le_rfl ?_
  rw [← lintegral_indicator_one (hz.ne hw)]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ {x | z x ≠ w x}
  · rw [Set.indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_rpow ?_ hq.le)
    have h1 : wordDist T (z x) (w x) ≠ 0 := fun h =>
      hx ((wordDist_eq_zero_iff hT _ _).1 h)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 h1
  · rw [Set.indicator_of_notMem hx]
    exact zero_le

end

variable [Countable H] {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
  {q δ : ℝ}

omit [IsProbabilityMeasure μ] in
/-- Along a sequence of sections that improve by at least the distance travelled there is a limit
with the same property. -/
theorem exists_limit_section (hsys : IsSystem S T c) (hq0 : 0 < q) (hq1 : q ≤ 1) (hδ : 0 < δ)
    {z : ℕ → X → H} (hz : ∀ n, HasLevels (z n)) (hfin : cost μ S T c q (z 0) ≠ ∞)
    (hstep : ∀ n, cost μ S T c q (z (n + 1)) + gapDist μ T q δ (z n) (z (n + 1)) ≤
      cost μ S T c q (z n)) :
    ∃ y : X → H, HasLevels y ∧
      ∀ n, cost μ S T c q y + gapDist μ T q δ (z n) y ≤ cost μ S T c q (z n) := by
  have hT := hsys.gen'
  -- the total distance
  have hsum : ∀ N, ∑ n ∈ Finset.range N, gapDist μ T q δ (z n) (z (n + 1)) +
      cost μ S T c q (z N) ≤ cost μ S T c q (z 0) := by
    intro N
    induction N with
    | zero => rw [Finset.sum_range_zero, zero_add]
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc, add_comm (gapDist μ T q δ (z N) (z (N + 1)))]
      exact (add_le_add le_rfl (hstep N)).trans ih
  have htsum : ∑' n, gapDist μ T q δ (z n) (z (n + 1)) ≤ cost μ S T c q (z 0) :=
    ENNReal.tsum_le_of_sum_range_le fun N => le_self_add.trans (hsum N)
  have hne : ∑' n, μ {x | z n x ≠ z (n + 1) x} ≠ ∞ := by
    intro h
    have h1 : ENNReal.ofReal δ * ∑' n, μ {x | z n x ≠ z (n + 1) x} ≤ cost μ S T c q (z 0) := by
      rw [← ENNReal.tsum_mul_left]
      exact (ENNReal.tsum_le_tsum fun n =>
        measure_ne_le_gapDist hT hq0 (hz n) (hz (n + 1))).trans htsum
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hδ).ne'] at h1
    exact hfin (top_le_iff.1 h1)
  obtain ⟨y, hy, hlim⟩ := exists_ae_eventually_eq (μ := μ) z hz hne 1
  refine ⟨y, hy, fun n => ?_⟩
  -- the distance from the `n`-th section
  have hchain : ∀ m, cost μ S T c q (z (n + m)) + gapDist μ T q δ (z n) (z (n + m)) ≤
      cost μ S T c q (z n) := by
    intro m
    induction m with
    | zero => rw [add_zero, gapDist_self hq0, add_zero]
    | succ m ih =>
      calc cost μ S T c q (z (n + (m + 1))) + gapDist μ T q δ (z n) (z (n + (m + 1)))
          ≤ cost μ S T c q (z (n + m + 1)) + (gapDist μ T q δ (z n) (z (n + m)) +
              gapDist μ T q δ (z (n + m)) (z (n + m + 1))) :=
            add_le_add le_rfl (gapDist_triangle hT hq0 hq1 (hz n) (hz (n + m)))
        _ = (cost μ S T c q (z (n + m + 1)) + gapDist μ T q δ (z (n + m)) (z (n + m + 1))) +
              gapDist μ T q δ (z n) (z (n + m)) := by
            rw [add_comm (gapDist μ T q δ (z n) (z (n + m))), ← add_assoc]
        _ ≤ cost μ S T c q (z (n + m)) + gapDist μ T q δ (z n) (z (n + m)) :=
            add_le_add (hstep (n + m)) le_rfl
        _ ≤ _ := ih
  let F : (X → H) → X → ℝ≥0∞ := fun w x => ENNReal.ofReal ((disp S T c w x : ℝ) ^ q) +
    ENNReal.ofReal δ * ENNReal.ofReal ((wordDist T (z n x) (w x) : ℝ) ^ q)
  have hFm : ∀ {w}, HasLevels w → Measurable (F w) := fun hw =>
    (measurable_disp_rpow hsys q hw).ennreal_ofReal.add
      ((measurable_wordDist_rpow T q (hz n) hw).ennreal_ofReal.const_mul _)
  have hFint : ∀ {w}, HasLevels w →
      ∫⁻ x, F w x ∂μ = cost μ S T c q w + gapDist μ T q δ (z n) w := fun hw => by
    simp only [F]
    rw [lintegral_add_left (measurable_disp_rpow hsys q hw).ennreal_ofReal,
      lintegral_const_mul _ (measurable_wordDist_rpow T q (hz n) hw).ennreal_ofReal]
    rfl
  have hlim' : ∀ᵐ x ∂μ, ∀ s ∈ S, ∀ᶠ m in atTop, z m (s • x) = y (s • x) := by
    refine (ae_ball_iff S.countable_toSet).2 fun s _ => ?_
    exact (measurePreserving_smul s μ).quasiMeasurePreserving.ae hlim
  have hFlim : ∀ᵐ x ∂μ, F y x = liminf (fun m => F (z (n + m)) x) atTop := by
    filter_upwards [hlim, hlim'] with x h1 h2
    have h3 : ∀ᶠ m in atTop, F (z m) x = F y x := by
      filter_upwards [h1, (eventually_all_finset S).2 h2] with m h4 h5
      have h6 : disp S T c (z m) x = disp S T c y x := disp_congr h4 h5
      simp only [F, h4, h6]
    have h4 : ∀ᶠ m in atTop, F (z (n + m)) x = F y x := by
      obtain ⟨N, hN⟩ := eventually_atTop.1 h3
      exact eventually_atTop.2 ⟨N, fun m hm => hN (n + m) (hm.trans (Nat.le_add_left m n))⟩
    have h5 : Tendsto (fun m => F (z (n + m)) x) atTop (𝓝 (F y x)) :=
      tendsto_const_nhds.congr' (h4.mono fun m hm => hm.symm)
    exact h5.liminf_eq.symm
  calc cost μ S T c q y + gapDist μ T q δ (z n) y = ∫⁻ x, F y x ∂μ := (hFint hy).symm
    _ = ∫⁻ x, liminf (fun m => F (z (n + m)) x) atTop ∂μ := lintegral_congr_ae hFlim
    _ ≤ liminf (fun m => ∫⁻ x, F (z (n + m)) x ∂μ) atTop :=
        lintegral_liminf_le fun m => hFm (hz (n + m))
    _ ≤ liminf (fun _ : ℕ => cost μ S T c q (z n)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun m => ?_)
        rw [hFint (hz (n + m))]
        exact hchain m
    _ = cost μ S T c q (z n) := liminf_const _

omit [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ] in
theorem cost_ne_top_iff (hsys : IsSystem S T c) {z : X → H} (hz : HasLevels z) :
    cost μ S T c q z ≠ ∞ ↔ Integrable (fun x => (disp S T c z x : ℝ) ^ q) μ := by
  have h0 : 0 ≤ᵐ[μ] fun x => (disp S T c z x : ℝ) ^ q :=
    ae_of_all μ fun x => Real.rpow_nonneg (Nat.cast_nonneg _) q
  rw [cost, ← lt_top_iff_ne_top, ← hasFiniteIntegral_iff_ofReal h0]
  exact ⟨fun h => ⟨(measurable_disp_rpow hsys q hz).aestronglyMeasurable, h⟩, fun h => h.2⟩

omit [IsProbabilityMeasure μ] in
/-- **A section that cannot be improved much.** -/
theorem exists_minimal_section (hsys : IsSystem S T c) (hq0 : 0 < q) (hq1 : q ≤ 1) (hδ : 0 < δ)
    {z₀ : X → H} (hz₀ : HasLevels z₀) (hint : Integrable (fun x => (disp S T c z₀ x : ℝ) ^ q) μ) :
    ∃ z : X → H, HasLevels z ∧ Integrable (fun x => (disp S T c z x : ℝ) ^ q) μ ∧
      ∀ w : X → H, HasLevels w → Integrable (fun x => (disp S T c w x : ℝ) ^ q) μ →
        Integrable (fun x => (wordDist T (z x) (w x) : ℝ) ^ q) μ →
        ∫ x, (disp S T c z x : ℝ) ^ q ∂μ ≤ ∫ x, (disp S T c w x : ℝ) ^ q ∂μ +
          δ * ∫ x, (wordDist T (z x) (w x) : ℝ) ^ q ∂μ := by
  have hfin₀ := (cost_ne_top_iff hsys hz₀).2 hint
  obtain ⟨⟨z, hz⟩, h1, h2⟩ := exists_no_better
    (α := {z : X → H // HasLevels z}) (fun z => cost μ S T c q z.1)
    (fun z w => gapDist μ T q δ z.1 w.1) ⟨z₀, hz₀⟩ (fun z => gapDist_self hq0 z.1)
    (fun x y w => gapDist_triangle hsys.gen' hq0 hq1 x.2 y.2)
    (fun z hz0 hstep => by
      have h3 : cost μ S T c q (z 0).1 ≠ ∞ := by rw [hz0]; exact hfin₀
      obtain ⟨y, hy, hy2⟩ := exists_limit_section hsys hq0 hq1 hδ (z := fun n => (z n).1)
        (fun n => (z n).2) h3 hstep
      exact ⟨⟨y, hy⟩, hy2⟩)
  have hfin : cost μ S T c q z ≠ ∞ := ne_top_of_le_ne_top hfin₀ (le_self_add.trans h1)
  have hzi := (cost_ne_top_iff hsys hz).1 hfin
  refine ⟨z, hz, hzi, fun w hw hwi hdi => ?_⟩
  have h3 : cost μ S T c q z ≤ cost μ S T c q w + gapDist μ T q δ z w := h2 ⟨w, hw⟩
  have hn1 : ∀ w : X → H, 0 ≤ᵐ[μ] fun x => (disp S T c w x : ℝ) ^ q := fun w =>
    ae_of_all μ fun x => Real.rpow_nonneg (Nat.cast_nonneg _) q
  have hn2 : 0 ≤ᵐ[μ] fun x => (wordDist T (z x) (w x) : ℝ) ^ q :=
    ae_of_all μ fun x => Real.rpow_nonneg (Nat.cast_nonneg _) q
  rw [cost, cost, gapDist, ← ofReal_integral_eq_lintegral_ofReal hzi (hn1 z),
    ← ofReal_integral_eq_lintegral_ofReal hwi (hn1 w),
    ← ofReal_integral_eq_lintegral_ofReal hdi hn2, ← ENNReal.ofReal_mul hδ.le,
    ← ENNReal.ofReal_add (integral_nonneg_of_ae (hn1 w))
      (mul_nonneg hδ.le (integral_nonneg_of_ae hn2))] at h3
  refine (ENNReal.ofReal_le_ofReal_iff ?_).1 h3
  exact add_nonneg (integral_nonneg_of_ae (hn1 w)) (mul_nonneg hδ.le (integral_nonneg_of_ae hn2))

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable
