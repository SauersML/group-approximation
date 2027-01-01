/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence in law by approximation, and the extended continuous mapping theorem

`ConvLaw l Z P Z₀ P'` says that `Z i` converges in law to `Z₀`, tested on bounded continuous
functions. The space need not be separable: the maps are a.e. strongly measurable.

* `convLaw_of_approx`: Billingsley, Theorem 3.2.
* `tendsto_integral_of_continuous_convergence`: Billingsley, Theorem 5.5, for bounded functions
  that converge continuously along maps into the space. No Skorokhod representation is needed.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction NNReal ENNReal

namespace FiniteRangeExclusion.Donsker

variable {ι Ω Ω' E : Type*} {l : Filter ι} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [PseudoMetricSpace E] {P : Measure Ω} {P' : Measure Ω'}

/-- Convergence in law, tested on bounded continuous functions. -/
def ConvLaw (l : Filter ι) (Z : ι → Ω → E) (P : Measure Ω) (Z₀ : Ω' → E) (P' : Measure Ω') :
    Prop :=
  ∀ F : E →ᵇ ℝ, Tendsto (fun i => ∫ ω, F (Z i ω) ∂P) l (𝓝 (∫ ω, F (Z₀ ω) ∂P'))

/-- It is enough to test on bounded Lipschitz functions. -/
theorem convLaw_of_lipschitz [l.IsCountablyGenerated] [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {Z : ι → Ω → E} {Z₀ : Ω' → E}
    (hZ : ∀ i, AEStronglyMeasurable (Z i) P) (hZ₀ : AEStronglyMeasurable Z₀ P')
    (H : ∀ F : E → ℝ, (∃ C : ℝ, ∀ x y, dist (F x) (F y) ≤ C) → (∃ L, LipschitzWith L F) →
      Tendsto (fun i => ∫ ω, F (Z i ω) ∂P) l (𝓝 (∫ ω, F (Z₀ ω) ∂P'))) :
    ConvLaw l Z P Z₀ P' := by
  borelize E
  have mZ : ∀ i, AEMeasurable (Z i) P := fun i => (hZ i).aemeasurable
  have mZ₀ : AEMeasurable Z₀ P' := hZ₀.aemeasurable
  let μs : ι → ProbabilityMeasure E := fun i =>
    ⟨P.map (Z i), (Measure.isProbabilityMeasure_map_iff (mZ i)).2 inferInstance⟩
  let μ : ProbabilityMeasure E :=
    ⟨P'.map Z₀, (Measure.isProbabilityMeasure_map_iff mZ₀).2 inferInstance⟩
  have key : ∀ F : E → ℝ, Continuous F → ∀ i, ∫ x, F x ∂(μs i : Measure E) = ∫ ω, F (Z i ω) ∂P :=
    fun F hF i => integral_map (mZ i) hF.measurable.aestronglyMeasurable
  have key₀ : ∀ F : E → ℝ, Continuous F → ∫ x, F x ∂(μ : Measure E) = ∫ ω, F (Z₀ ω) ∂P' :=
    fun F hF => integral_map mZ₀ hF.measurable.aestronglyMeasurable
  have hμ : Tendsto μs l (𝓝 μ) := by
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    intro f hb hl
    have hf : Continuous f := hl.choose_spec.continuous
    simp only [key f hf, key₀ f hf]
    exact H f hb hl
  intro F
  have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ) F
  simpa only [key F F.continuous, key₀ F F.continuous] using this

/-- The integrals of a bounded Lipschitz function of two random elements that are close with high
probability are close. -/
theorem abs_integral_sub_le_of_close [IsProbabilityMeasure P] {X Y : Ω → E}
    (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P) {F : E → ℝ} {C ε : ℝ}
    {L : ℝ≥0} (hC : ∀ x y, dist (F x) (F y) ≤ C) (hL : LipschitzWith L F) (hε : 0 ≤ ε)
    (hb : P.real {ω | ε < dist (X ω) (Y ω)} ≤ ε) :
    |(∫ ω, F (X ω) ∂P) - ∫ ω, F (Y ω) ∂P| ≤ (L + C) * ε := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hC0 : 0 ≤ C := le_trans dist_nonneg (hC (X ω₀) (X ω₀))
  have int : ∀ Z : Ω → E, AEStronglyMeasurable Z P → Integrable (fun ω => F (Z ω)) P := by
    intro Z hZ
    refine Integrable.of_bound (hL.continuous.comp_aestronglyMeasurable hZ)
      (|F (X ω₀)| + C) (ae_of_all _ fun ω => ?_)
    have h := hC (Z ω) (X ω₀)
    rw [Real.dist_eq] at h
    rw [Real.norm_eq_abs]
    have := abs_sub_abs_le_abs_sub (F (Z ω)) (F (X ω₀))
    linarith
  set s : Set Ω := {ω | ε < dist (X ω) (Y ω)} with hs
  have sm : NullMeasurableSet s P :=
    nullMeasurableSet_lt aemeasurable_const (hX.dist hY).aemeasurable
  have hle : ∀ ω, |F (X ω) - F (Y ω)| ≤ L * ε + s.indicator (fun _ => C) ω := by
    intro ω
    by_cases h : ω ∈ s
    · rw [Set.indicator_of_mem h, ← Real.dist_eq]
      have := hC (X ω) (Y ω)
      have : (0 : ℝ) ≤ L * ε := mul_nonneg L.2 hε
      linarith
    · rw [Set.indicator_of_notMem h, add_zero, ← Real.dist_eq]
      refine (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.2)
      exact not_lt.1 h
  have ii : Integrable (s.indicator fun _ => C) P := (integrable_const C).indicator₀ sm
  rw [← integral_sub (int X hX) (int Y hY)]
  refine (abs_integral_le_integral_abs).trans ?_
  have h2 : ∫ ω, |F (X ω) - F (Y ω)| ∂P ≤ ∫ ω, (L * ε + s.indicator (fun _ => C) ω) ∂P :=
    integral_mono ((int X hX).sub (int Y hY)).abs ((integrable_const _).add ii) hle
  have h3 : ∫ ω, (L * ε + s.indicator (fun _ => C) ω) ∂P = L * ε + P.real s * C := by
    rw [integral_add (integrable_const _) ii, integral_indicator₀ sm, setIntegral_const,
      integral_const]
    simp
  have h4 : P.real s * C ≤ ε * C := mul_le_mul_of_nonneg_right hb hC0
  calc ∫ ω, |F (X ω) - F (Y ω)| ∂P ≤ L * ε + P.real s * C := h2.trans_eq h3
    _ ≤ (L + C) * ε := by rw [add_mul, mul_comm C]; linarith

/-- Billingsley, Theorem 3.2: convergence in law from approximations that converge in law. -/
theorem convLaw_of_approx [l.IsCountablyGenerated] [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {Z : ι → Ω → E} {Z₀ : Ω' → E}
    (hZ : ∀ i, AEStronglyMeasurable (Z i) P) (hZ₀ : AEStronglyMeasurable Z₀ P')
    (H : ∀ ε : ℝ, 0 < ε → ∃ (Y : ι → Ω → E) (Y₀ : Ω' → E),
      (∀ i, AEStronglyMeasurable (Y i) P) ∧ AEStronglyMeasurable Y₀ P' ∧ ConvLaw l Y P Y₀ P' ∧
      (∀ᶠ i in l, P.real {ω | ε < dist (Z i ω) (Y i ω)} ≤ ε) ∧
      P'.real {ω | ε < dist (Z₀ ω) (Y₀ ω)} ≤ ε) :
    ConvLaw l Z P Z₀ P' := by
  refine convLaw_of_lipschitz hZ hZ₀ fun F ⟨C, hC⟩ ⟨L, hL⟩ => ?_
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hC0 : ∀ x : E, 0 ≤ C := fun x => le_trans dist_nonneg (hC x x)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  rcases l.eq_or_neBot with rfl | hl
  · simp
  obtain ⟨i₀⟩ : Nonempty ι := l.nonempty_of_neBot
  have hK : 0 ≤ (L : ℝ) + C := add_nonneg L.2 (hC0 (Z i₀ ω₀))
  set ε := δ / (3 * ((L : ℝ) + C + 1)) with hε_def
  have hε : 0 < ε := div_pos hδ (by linarith)
  have hKε : ((L : ℝ) + C) * ε < δ / 3 := by
    have : ((L : ℝ) + C + 1) * ε = δ / 3 := by
      rw [hε_def]
      field_simp
    nlinarith
  obtain ⟨Y, Y₀, hY, hY₀, hconv, hclose, hclose₀⟩ := H ε hε
  let G : E →ᵇ ℝ := ⟨⟨F, hL.continuous⟩, ⟨C, hC⟩⟩
  have h3 := Metric.tendsto_nhds.1 (hconv G) (δ / 3) (by linarith)
  filter_upwards [h3, hclose] with i hi hci
  have a := abs_integral_sub_le_of_close (P := P) (hZ i) (hY i) hC hL hε.le hci
  have b := abs_integral_sub_le_of_close (P := P') hZ₀ hY₀ hC hL hε.le hclose₀
  change dist (∫ ω, F (Y i ω) ∂P) (∫ ω, F (Y₀ ω) ∂P') < δ / 3 at hi
  rw [Real.dist_eq] at hi ⊢
  rw [abs_sub_comm] at b
  have t1 := abs_sub_le (∫ ω, F (Z i ω) ∂P) (∫ ω, F (Y i ω) ∂P) (∫ ω, F (Z₀ ω) ∂P')
  have t2 := abs_sub_le (∫ ω, F (Y i ω) ∂P) (∫ ω, F (Y₀ ω) ∂P') (∫ ω, F (Z₀ ω) ∂P')
  linarith

section Mapping

variable {U : ι → Type*} [∀ i, MeasurableSpace (U i)] {μ : ∀ i, Measure (U i)}
  {φ : ∀ i, U i → E} {Z₀ : Ω' → E} {g : ∀ i, U i → ℝ} {g₀ : E → ℝ} {M : ℝ}

theorem lintegral_ofReal_add {A : Type*} [MeasurableSpace A] (Q : Measure A)
    [IsProbabilityMeasure Q] (f : A → ℝ) (mf : AEStronglyMeasurable f Q) {M : ℝ}
    (bf : ∀ x, |f x| ≤ M) :
    ∫⁻ x, ENNReal.ofReal (f x + M) ∂Q = ENNReal.ofReal ((∫ x, f x ∂Q) + M) := by
  have i : Integrable f Q := Integrable.of_bound mf M (ae_of_all _ bf)
  have i' : Integrable (fun x => f x + M) Q := i.add (integrable_const M)
  rw [← ofReal_integral_eq_lintegral_ofReal i'
    (ae_of_all _ fun x => show (0 : ℝ) ≤ f x + M by linarith [(abs_le.1 (bf x)).1]),
    integral_add i (integrable_const M), integral_const]
  simp

/-- The upper bound in the extended continuous mapping theorem. -/
theorem eventually_integral_le_of_continuous_convergence [l.IsCountablyGenerated] [l.NeBot]
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure P']
    (hg : ∀ i u, |g i u| ≤ M) (hgm : ∀ i, AEStronglyMeasurable (g i) (μ i))
    (hlaw : ∀ F : E →ᵇ ℝ≥0, Tendsto (fun i => ∫⁻ u, (F (φ i u) : ℝ≥0∞) ∂(μ i)) l
      (𝓝 (∫⁻ ω, (F (Z₀ ω) : ℝ≥0∞) ∂P')))
    (hcc : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ i in l, ∀ u, dist (φ i u) x < δ → |g i u - g₀ x| ≤ ε)
    (hZ₀ : AEStronglyMeasurable Z₀ P') (hg₀ : AEStronglyMeasurable (fun ω => g₀ (Z₀ ω)) P')
    (hg₀b : ∀ x, |g₀ x| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∫ u, g i u ∂(μ i) ≤ (∫ ω, g₀ (Z₀ ω) ∂P') + ε := by
  obtain ⟨s, hs⟩ := l.exists_antitone_basis
  have hne : ∀ i, Nonempty (U i) := fun i => nonempty_of_isProbabilityMeasure (μ i)
  have hM : 0 ≤ M := by
    obtain ⟨i⟩ : Nonempty ι := l.nonempty_of_neBot
    obtain ⟨u⟩ := hne i
    exact le_trans (abs_nonneg _) (hg i u)
  let T : ℕ → Type _ := fun k => {p : Σ i, U i // p.1 ∈ s k}
  have hT : ∀ k, Nonempty (T k) := by
    intro k
    obtain ⟨i, hi⟩ := l.nonempty_of_mem (hs.mem k)
    obtain ⟨u⟩ := hne i
    exact ⟨⟨⟨i, u⟩, hi⟩⟩
  let f : ∀ k, T k → E → ℝ := fun k p x => g p.1.1 p.1.2 - k * dist x (φ p.1.1 p.1.2)
  have hfM : ∀ k p x, f k p x ≤ M := by
    intro k p x
    have h1 := (le_abs_self _).trans (hg p.1.1 p.1.2)
    have h2 : (0 : ℝ) ≤ k * dist x (φ p.1.1 p.1.2) := mul_nonneg k.cast_nonneg dist_nonneg
    simp only [f]
    linarith
  have hbdd : ∀ k x, BddAbove (Set.range fun p => f k p x) := fun k x =>
    ⟨M, by rintro _ ⟨p, rfl⟩; exact hfM k p x⟩
  let h : ℕ → E → ℝ := fun k x => max (-M) (⨆ p, f k p x)
  have hle : ∀ k x, h k x ≤ M := by
    intro k x
    have := hT k
    exact max_le (by linarith) (ciSup_le fun p => hfM k p x)
  have hge : ∀ k x, -M ≤ h k x := fun k x => le_max_left _ _
  have hlip : ∀ k : ℕ, LipschitzWith (k : ℝ≥0) (h k) := by
    intro k
    have := hT k
    have : LipschitzWith (k : ℝ≥0) (fun x => ⨆ p, f k p x) := by
      refine LipschitzWith.of_le_add_mul _ fun x y => ciSup_le fun p => ?_
      have h1 := le_ciSup (hbdd k y) p
      have h2 := dist_triangle y x (φ p.1.1 p.1.2)
      rw [dist_comm y x] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (k.cast_nonneg : (0 : ℝ) ≤ k)
      rw [mul_add] at h3
      simp only [f, NNReal.coe_natCast] at h1 ⊢
      linarith
    exact this.const_max (-M)
  let H : ℕ → E →ᵇ ℝ := fun k => BoundedContinuousFunction.mkOfBound
    ⟨h k, (hlip k).continuous⟩ (2 * M) fun x y => by
      change dist (h k x) (h k y) ≤ 2 * M
      rw [Real.dist_eq, abs_sub_le_iff]
      constructor <;> linarith [hle k x, hle k y, hge k x, hge k y]
  have hdom : ∀ k, ∀ i ∈ s k, ∀ u, g i u ≤ h k (φ i u) := by
    intro k i hi u
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_ciSup (hbdd k _) ⟨⟨i, u⟩, hi⟩)
    simp [f]
  -- the envelopes decrease to at most `g₀`
  have hlim : ∀ x, ∀ η > (0 : ℝ), ∀ᶠ k : ℕ in atTop, h k x ≤ g₀ x + η := by
    intro x η hη
    have hMx : -M ≤ g₀ x + η := by linarith [(abs_le.1 (hg₀b x)).1]
    obtain ⟨δ, hδ, hev⟩ := hcc x η hη
    obtain ⟨k₀, -, hk₀⟩ := hs.toHasBasis.mem_iff.1 hev
    have h2 : ∀ᶠ k : ℕ in atTop, 2 * M ≤ k * δ := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * M / δ)] with k hk
      exact (div_le_iff₀ hδ).1 hk
    filter_upwards [h2, eventually_ge_atTop k₀] with k hk hk'
    have := hT k
    refine max_le hMx (ciSup_le fun p => ?_)
    have hp : p.1.1 ∈ s k₀ := hs.antitone hk' p.2
    by_cases hd : dist (φ p.1.1 p.1.2) x < δ
    · have h3 := (abs_sub_le_iff.1 (hk₀ hp p.1.2 hd)).1
      have h4 : (0 : ℝ) ≤ k * dist x (φ p.1.1 p.1.2) := mul_nonneg k.cast_nonneg dist_nonneg
      simp only [f]
      linarith
    · have h3 : δ ≤ dist x (φ p.1.1 p.1.2) := by
        rw [dist_comm]
        exact not_lt.1 hd
      have h4 := mul_le_mul_of_nonneg_left h3 (k.cast_nonneg : (0 : ℝ) ≤ k)
      have h5 := (le_abs_self _).trans (hg p.1.1 p.1.2)
      have h6 := (abs_le.1 (hg₀b x)).1
      simp only [f]
      linarith
  have intH : ∀ k, Integrable (fun ω => h k (Z₀ ω)) P' := fun k =>
    Integrable.of_bound ((hlip k).continuous.comp_aestronglyMeasurable hZ₀) M
      (ae_of_all _ fun ω => abs_le.2 ⟨hge _ _, hle _ _⟩)
  have intg : Integrable (fun ω => g₀ (Z₀ ω)) P' :=
    Integrable.of_bound hg₀ M (ae_of_all _ fun ω => hg₀b _)
  have hdct : Tendsto (fun k => ∫ ω, max (h k (Z₀ ω)) (g₀ (Z₀ ω)) ∂P') atTop
      (𝓝 (∫ ω, g₀ (Z₀ ω) ∂P')) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun k => ((intH k).sup intg).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨(hge _ _).trans (le_max_left _ _),
        max_le (hle _ _) (abs_le.1 (hg₀b _)).2⟩
    · rw [Metric.tendsto_nhds]
      intro η hη
      filter_upwards [hlim (Z₀ ω) (η / 2) (half_pos hη)] with k hk
      rw [Real.dist_eq, abs_lt]
      have h1 := le_max_right (h k (Z₀ ω)) (g₀ (Z₀ ω))
      have h2 : max (h k (Z₀ ω)) (g₀ (Z₀ ω)) ≤ g₀ (Z₀ ω) + η / 2 :=
        max_le hk (by linarith)
      constructor <;> linarith
  obtain ⟨k, hk⟩ := (hdct.eventually_lt_const
    (u := (∫ ω, g₀ (Z₀ ω) ∂P') + ε / 2) (by linarith)).exists
  have hk2 : ∫ ω, h k (Z₀ ω) ∂P' ≤ (∫ ω, g₀ (Z₀ ω) ∂P') + ε / 2 :=
    le_trans (integral_mono (intH k) ((intH k).sup intg) fun ω => le_max_left _ _) hk.le
  -- the shifted envelope is a nonnegative test function
  let G : E →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfBound
    ⟨fun x => (h k x + M).toNNReal,
      continuous_real_toNNReal.comp ((hlip k).continuous.add continuous_const)⟩ (2 * M)
    fun x y => by
      change dist (h k x + M).toNNReal (h k y + M).toNNReal ≤ 2 * M
      rw [NNReal.dist_eq, Real.coe_toNNReal _ (by linarith [hge k x]),
        Real.coe_toNNReal _ (by linarith [hge k y]), abs_sub_le_iff]
      constructor <;> linarith [hle k x, hle k y, hge k x, hge k y]
  have hG : ∀ x, ((G x : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (h k x + M) := fun _ => rfl
  have lim : ∫⁻ ω, (G (Z₀ ω) : ℝ≥0∞) ∂P' = ENNReal.ofReal ((∫ ω, h k (Z₀ ω) ∂P') + M) := by
    simp only [hG]
    exact lintegral_ofReal_add P' _ (intH k).aestronglyMeasurable fun ω => abs_le.2 ⟨hge _ _, hle _ _⟩
  have pos : 0 < (∫ ω, g₀ (Z₀ ω) ∂P') + ε + M := by
    have : -M ≤ ∫ ω, g₀ (Z₀ ω) ∂P' := by
      have := integral_mono (integrable_const (-M)) intg fun ω => (abs_le.1 (hg₀b (Z₀ ω))).1
      simpa using this
    linarith
  have h5 := (hlaw G).eventually_lt_const
    (u := ENNReal.ofReal ((∫ ω, g₀ (Z₀ ω) ∂P') + ε + M))
    (by
      rw [lim, ENNReal.ofReal_lt_ofReal_iff pos]
      linarith)
  filter_upwards [h5, hs.mem k] with i hi hik
  have h6 : ENNReal.ofReal ((∫ u, g i u ∂(μ i)) + M) ≤
      ENNReal.ofReal ((∫ ω, g₀ (Z₀ ω) ∂P') + ε + M) := by
    rw [← lintegral_ofReal_add (μ i) (g i) (hgm i) (hg i)]
    refine le_trans (lintegral_mono fun u => ?_) hi.le
    rw [hG]
    exact ENNReal.ofReal_le_ofReal (by linarith [hdom k i hik u])
  rw [ENNReal.ofReal_le_ofReal_iff pos.le] at h6
  linarith

/-- **Extended continuous mapping theorem.** If `φ i` (which need not be measurable; the laws are
tested with lower integrals) converges in law to `Z₀` and the bounded
functions `g i` converge continuously to `g₀` along `φ i`, then their integrals converge. -/
theorem tendsto_integral_of_continuous_convergence [l.IsCountablyGenerated]
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure P']
    (hg : ∀ i u, |g i u| ≤ M) (hgm : ∀ i, AEStronglyMeasurable (g i) (μ i))
    (hlaw : ∀ F : E →ᵇ ℝ≥0, Tendsto (fun i => ∫⁻ u, (F (φ i u) : ℝ≥0∞) ∂(μ i)) l
      (𝓝 (∫⁻ ω, (F (Z₀ ω) : ℝ≥0∞) ∂P')))
    (hcc : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ i in l, ∀ u, dist (φ i u) x < δ → |g i u - g₀ x| ≤ ε)
    (hZ₀ : AEStronglyMeasurable Z₀ P') (hg₀ : AEStronglyMeasurable (fun ω => g₀ (Z₀ ω)) P')
    (hg₀b : ∀ x, |g₀ x| ≤ M) :
    Tendsto (fun i => ∫ u, g i u ∂(μ i)) l (𝓝 (∫ ω, g₀ (Z₀ ω) ∂P')) := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := eventually_integral_le_of_continuous_convergence (M := M) hg hgm hlaw hcc hZ₀
    hg₀ hg₀b (half_pos hε)
  have h2 := eventually_integral_le_of_continuous_convergence (g := fun i u => -g i u)
    (g₀ := fun x => -g₀ x) (M := M) (fun i u => by simpa using hg i u) (fun i => (hgm i).neg)
    hlaw (fun x η hη => by
      obtain ⟨δ, hδ, hev⟩ := hcc x η hη
      refine ⟨δ, hδ, hev.mono fun i hi u hu => ?_⟩
      rw [neg_sub_neg, abs_sub_comm]
      exact hi u hu) hZ₀ hg₀.neg (fun x => by simpa using hg₀b x) (half_pos hε)
  filter_upwards [h1, h2] with i hi1 hi2
  rw [integral_neg, integral_neg] at hi2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Mapping

end FiniteRangeExclusion.Donsker
