/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Donsker.Approx

/-!
# Extended continuous mapping with convergence at almost every limit point

The proof is that of `Donsker.tendsto_integral_of_continuous_convergence`, with continuous
convergence required only at almost every value of the limit.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction NNReal ENNReal

namespace FiniteRangeExclusion.Tasep

open Donsker

variable {ι Ω' E : Type*} {l : Filter ι} [MeasurableSpace Ω'] [PseudoMetricSpace E]
  {P' : Measure Ω'} {U : ι → Type*} [∀ i, MeasurableSpace (U i)] {μ : ∀ i, Measure (U i)}
  {φ : ∀ i, U i → E} {Z₀ : Ω' → E} {g : ∀ i, U i → ℝ} {g₀ : E → ℝ} {M : ℝ}

section Mapping

set_option maxHeartbeats 1600000 in
/-- The upper bound in the extended continuous mapping theorem. -/
theorem eventually_integral_le_of_ae_convergence [l.IsCountablyGenerated] [l.NeBot]
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure P']
    (hg : ∀ i u, |g i u| ≤ M) (hgm : ∀ i, AEStronglyMeasurable (g i) (μ i))
    (hlaw : ∀ F : E →ᵇ ℝ≥0, Tendsto (fun i => ∫⁻ u, (F (φ i u) : ℝ≥0∞) ∂(μ i)) l
      (𝓝 (∫⁻ ω, (F (Z₀ ω) : ℝ≥0∞) ∂P')))
    (hcc : ∀ᵐ ω ∂P', ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ i in l, ∀ u, dist (φ i u) (Z₀ ω) < δ → |g i u - g₀ (Z₀ ω)| ≤ ε)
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
  have hlim : ∀ᵐ ω ∂P', ∀ η > (0 : ℝ), ∀ᶠ k : ℕ in atTop, h k (Z₀ ω) ≤ g₀ (Z₀ ω) + η := by
    filter_upwards [hcc] with ω hω η hη
    set x := Z₀ ω
    have hMx : -M ≤ g₀ x + η := by linarith [(abs_le.1 (hg₀b x)).1]
    obtain ⟨δ, hδ, hev⟩ := hω η hη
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
      (fun k => ae_of_all _ fun ω => ?_) (hlim.mono fun ω hω => ?_)
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨(hge _ _).trans (le_max_left _ _),
        max_le (hle _ _) (abs_le.1 (hg₀b _)).2⟩
    · rw [Metric.tendsto_nhds]
      intro η hη
      filter_upwards [hω (η / 2) (half_pos hη)] with k hk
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
theorem tendsto_integral_of_ae_convergence [l.IsCountablyGenerated]
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure P']
    (hg : ∀ i u, |g i u| ≤ M) (hgm : ∀ i, AEStronglyMeasurable (g i) (μ i))
    (hlaw : ∀ F : E →ᵇ ℝ≥0, Tendsto (fun i => ∫⁻ u, (F (φ i u) : ℝ≥0∞) ∂(μ i)) l
      (𝓝 (∫⁻ ω, (F (Z₀ ω) : ℝ≥0∞) ∂P')))
    (hcc : ∀ᵐ ω ∂P', ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ i in l, ∀ u, dist (φ i u) (Z₀ ω) < δ → |g i u - g₀ (Z₀ ω)| ≤ ε)
    (hZ₀ : AEStronglyMeasurable Z₀ P') (hg₀ : AEStronglyMeasurable (fun ω => g₀ (Z₀ ω)) P')
    (hg₀b : ∀ x, |g₀ x| ≤ M) :
    Tendsto (fun i => ∫ u, g i u ∂(μ i)) l (𝓝 (∫ ω, g₀ (Z₀ ω) ∂P')) := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := eventually_integral_le_of_ae_convergence (M := M) hg hgm hlaw hcc hZ₀
    hg₀ hg₀b (half_pos hε)
  have h2 := eventually_integral_le_of_ae_convergence (g := fun i u => -g i u)
    (g₀ := fun x => -g₀ x) (M := M) (fun i u => by simpa using hg i u) (fun i => (hgm i).neg)
    hlaw (hcc.mono fun ω hω η hη => by
      obtain ⟨δ, hδ, hev⟩ := hω η hη
      refine ⟨δ, hδ, hev.mono fun i hi u hu => ?_⟩
      rw [neg_sub_neg, abs_sub_comm]
      exact hi u hu) hZ₀ hg₀.neg (fun x => by simpa using hg₀b x) (half_pos hε)
  filter_upwards [h1, h2] with i hi1 hi2
  rw [integral_neg, integral_neg] at hi2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Mapping

end FiniteRangeExclusion.Tasep
