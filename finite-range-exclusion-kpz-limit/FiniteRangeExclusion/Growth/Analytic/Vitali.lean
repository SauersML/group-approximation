/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Vitali's theorem for uniformly bounded analytic functions

Let `U` be a connected open set in the complex plane and let `F i` be analytic functions on `U` that
are all bounded by the same number.  If `F i z` converges along a filter for points `z ≠ z₀` as
close to `z₀ ∈ U` as one likes, then `F i` converges locally uniformly on `U` to an analytic
function (`exists_limit`).  This is due to G. Vitali and to M. B. Porter.

The proof does not choose subsequences.  Along each ultrafilter the bounded numbers `F i z` converge
for every `z`.  By the Schwarz lemma the family is equicontinuous, so the convergence is locally
uniform and the limit is analytic.  The limits along two ultrafilters agree near `z₀` on a set with
the limit point `z₀`, hence on `U`.  So there is only one limit, and the filter itself converges.

`tendsto_of_small` applies this twice, to a double limit: first in one index for each value of the
other, then in the other.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set Topology

namespace FiniteRangeExclusion.Growth.Analytic

section Limits

variable {ι : Type*} {l : Filter ι} {U : Set ℂ} {F : ι → ℂ → ℂ} {C : ℝ}

/-- Analytic functions with a common bound are equicontinuous. -/
theorem equicontinuousAt_of_bounded (hU : IsOpen U) (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    (hC : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ C) {c : ℂ} (hc : c ∈ U) : EquicontinuousAt F c := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU c hc
  refine Metric.equicontinuousAt_of_continuity_modulus (fun z ↦ 2 * C / r * dist z c) ?_ F ?_
  · have h : Continuous fun z : ℂ ↦ 2 * C / r * dist z c :=
      continuous_const.mul (continuous_id.dist continuous_const)
    exact h.tendsto' c 0 (by simp)
  · filter_upwards [Metric.ball_mem_nhds c hr] with z hz i
    rw [dist_comm (F i c) (F i z)]
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hF i).mono hrU) (fun w hw ↦ ?_) hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 := norm_sub_le (F i w) (F i c)
    have h2 := hC i w (hrU hw)
    have h3 := hC i c hc
    linarith

/-- For analytic functions with a common bound, convergence at each point is locally uniform. -/
theorem tendstoLocallyUniformlyOn_of_bounded [l.NeBot] (hU : IsOpen U)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U) (hC : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ C) {f : ℂ → ℂ}
    (h : ∀ z ∈ U, Tendsto (fun i ↦ F i z) l (𝓝 (f z))) : TendstoLocallyUniformlyOn F f l U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε c hc
  have h4 : 0 < ε / 4 := by positivity
  have hE := Metric.equicontinuousAt_iff_right.1 (equicontinuousAt_of_bounded hU hF hC hc) _ h4
  refine ⟨U ∩ {y | ∀ i, dist (F i c) (F i y) < ε / 4}, inter_mem_nhdsWithin U hE, ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 (h c hc) _ h4] with n hn y hy
  have hfy : dist (f c) (f y) ≤ ε / 4 :=
    le_of_tendsto ((h c hc).dist (h y hy.1)) (Eventually.of_forall fun i ↦ (hy.2 i).le)
  have h5 := dist_triangle4 (f y) (f c) (F n c) (F n y)
  rw [dist_comm (f y) (f c), dist_comm (f c) (F n c)] at h5
  have h6 := hy.2 n
  linarith

/-- Along an ultrafilter, bounded functions converge at each point. -/
theorem exists_limit_of_ultrafilter (hC : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ C) (u : Ultrafilter ι) :
    ∃ f : ℂ → ℂ, ∀ z ∈ U, Tendsto (fun i ↦ F i z) u (𝓝 (f z)) := by
  have key : ∀ z, ∃ a, z ∈ U → Tendsto (fun i ↦ F i z) u (𝓝 a) := by
    intro z
    by_cases hz : z ∈ U
    · have hle : ((u.map fun i ↦ F i z : Ultrafilter ℂ) : Filter ℂ) ≤
          𝓟 (Metric.closedBall (0 : ℂ) C) := by
        rw [Ultrafilter.coe_map, le_principal_iff]
        refine Filter.mem_map.2 (univ_mem' fun i ↦ ?_)
        exact mem_closedBall_zero_iff.2 (hC i z hz)
      obtain ⟨a, -, ha⟩ :=
        isCompact_iff_ultrafilter_le_nhds.1 (isCompact_closedBall (0 : ℂ) C) _ hle
      rw [Ultrafilter.coe_map] at ha
      exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨0, fun h ↦ absurd h hz⟩
  choose f hf using key
  exact ⟨f, hf⟩

/-- Vitali's theorem, with the bound for all indices. -/
theorem exists_limit_of_forall [l.NeBot] (hU : IsOpen U) (hc : IsPreconnected U)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U) (hC : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ C) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (h : ∃ᶠ z in 𝓝[≠] z₀, ∃ a, Tendsto (fun i ↦ F i z) l (𝓝 a)) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ (∀ z ∈ U, ‖f z‖ ≤ C) ∧
      TendstoLocallyUniformlyOn F f l U := by
  choose f hf using exists_limit_of_ultrafilter (F := F) hC
  have hd : ∀ u : Ultrafilter ι, DifferentiableOn ℂ (f u) U := fun u ↦
    (tendstoLocallyUniformlyOn_of_bounded hU hF hC (hf u)).differentiableOn
      (Eventually.of_forall hF) hU
  have huniq : ∀ u v : Ultrafilter ι, (u : Filter ι) ≤ l → (v : Filter ι) ≤ l →
      EqOn (f u) (f v) U := by
    intro u v hu hv
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq ((hd u).analyticOnNhd hU)
      ((hd v).analyticOnNhd hU) hc hz₀ ?_
    have hnear : ∀ᶠ z in 𝓝[≠] z₀, z ∈ U := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz₀)
    refine (h.and_eventually hnear).mono ?_
    rintro z ⟨⟨a, ha⟩, hz⟩
    exact (tendsto_nhds_unique (hf u z hz) (ha.mono_left hu)).trans
      (tendsto_nhds_unique (hf v z hz) (ha.mono_left hv)).symm
  obtain ⟨u₀, hu₀⟩ : ∃ u : Ultrafilter ι, (u : Filter ι) ≤ l :=
    ⟨Ultrafilter.of l, Ultrafilter.of_le l⟩
  have hlim : ∀ z ∈ U, Tendsto (fun i ↦ F i z) l (𝓝 (f u₀ z)) := by
    intro z hz
    refine (tendsto_iff_ultrafilter _ _ _).2 fun u hu ↦ ?_
    have h1 : f u₀ z = f u z := huniq u₀ u hu₀ hu hz
    rw [h1]
    exact hf u z hz
  exact ⟨f u₀, hd u₀,
    fun z hz ↦ le_of_tendsto (hlim z hz).norm (Eventually.of_forall fun i ↦ hC i z hz),
    tendstoLocallyUniformlyOn_of_bounded hU hF hC hlim⟩

/-- **Vitali's theorem** for uniformly bounded functions, along any filter. -/
theorem exists_limit [l.NeBot] (hU : IsOpen U) (hc : IsPreconnected U)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U ∧ ∀ z ∈ U, ‖F i z‖ ≤ C) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (h : ∃ᶠ z in 𝓝[≠] z₀, ∃ a, Tendsto (fun i ↦ F i z) l (𝓝 a)) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ (∀ z ∈ U, ‖f z‖ ≤ C) ∧
      TendstoLocallyUniformlyOn F f l U := by
  classical
  obtain ⟨F', hF', hev⟩ : ∃ F' : ι → ℂ → ℂ,
      (∀ i, DifferentiableOn ℂ (F' i) U ∧ ∀ z ∈ U, ‖F' i z‖ ≤ C) ∧ ∀ᶠ i in l, F' i = F i := by
    obtain ⟨i₀, hi₀⟩ := hF.exists
    have hC : 0 ≤ C := (norm_nonneg _).trans (hi₀.2 z₀ hz₀)
    refine ⟨fun i ↦ if DifferentiableOn ℂ (F i) U ∧ ∀ z ∈ U, ‖F i z‖ ≤ C then F i else fun _ ↦ 0,
      fun i ↦ ?_, hF.mono fun i hi ↦ if_pos hi⟩
    dsimp only
    split_ifs with hi
    · exact hi
    · exact ⟨differentiableOn_const 0, fun z _ ↦ by simpa using hC⟩
  have h' : ∃ᶠ z in 𝓝[≠] z₀, ∃ a, Tendsto (fun i ↦ F' i z) l (𝓝 a) := by
    refine h.mono ?_
    rintro z ⟨a, ha⟩
    exact ⟨a, ha.congr' (hev.mono fun i hi ↦ (congrFun hi z).symm)⟩
  obtain ⟨f, hf, hfC, hlim⟩ :=
    exists_limit_of_forall hU hc (fun i ↦ (hF' i).1) (fun i ↦ (hF' i).2) hz₀ h'
  refine ⟨f, hf, hfC, fun v hv x hx ↦ ?_⟩
  obtain ⟨t, ht, H⟩ := hlim v hv x hx
  refine ⟨t, ht, (H.and hev).mono fun n hn y hy ↦ ?_⟩
  have h1 := hn.1 y hy
  rwa [hn.2] at h1

end Limits

/-- What holds on a real interval `[0, k₂]` holds at complex points `z ≠ 0` as close to `0` as one
likes. -/
theorem frequently_ofReal {k₂ : ℝ} (hk : 0 < k₂) {p : ℂ → Prop}
    (hp : ∀ k ∈ Icc (0 : ℝ) k₂, p (k : ℂ)) : ∃ᶠ z in 𝓝[≠] (0 : ℂ), p z := by
  have ht : Tendsto (fun k : ℝ ↦ (k : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
        nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with k hk'
    exact mem_compl_singleton_iff.2 (Complex.ofReal_ne_zero.2 (mem_Ioi.1 hk').ne')
  refine ht.frequently (Eventually.frequently ?_)
  have hmem : Ioc 0 k₂ ∈ 𝓝[>] (0 : ℝ) := mem_nhdsGT_iff_exists_Ioc_subset.2 ⟨k₂, hk, Subset.rfl⟩
  filter_upwards [hmem] with k hk'
  exact hp k ⟨hk'.1.le, hk'.2⟩

/-- **A double limit that is known for small real arguments.**  The functions `F T N` are analytic
and bounded by `C` on a connected open set `U` that contains the interval `[0, 1]`.  For each `T`
and each `k` in `[0, 1]`, `F T N k` tends to `φ T k` in `N`.  If `φ T k` tends to `a` in `T` for all
`k` in some interval `[0, k₁]`, then it does so for all `k` in `[0, 1]`. -/
theorem tendsto_of_small {τ ν : Type*} {lT : Filter τ} {lN : Filter ν} [lT.NeBot] [lN.NeBot]
    {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) (h01 : ∀ k ∈ Icc (0 : ℝ) 1, (k : ℂ) ∈ U)
    {F : τ → ν → ℂ → ℂ} {C : ℝ}
    (hF : ∀ᶠ T in lT, ∀ᶠ N in lN, DifferentiableOn ℂ (F T N) U ∧ ∀ z ∈ U, ‖F T N z‖ ≤ C)
    {φ : τ → ℝ → ℂ}
    (hφ : ∀ᶠ T in lT, ∀ k ∈ Icc (0 : ℝ) 1, Tendsto (fun N ↦ F T N k) lN (𝓝 (φ T k)))
    {a : ℂ} {k₁ : ℝ} (hk₁ : 0 < k₁)
    (ha : ∀ k ∈ Icc (0 : ℝ) k₁, Tendsto (fun T ↦ φ T k) lT (𝓝 a)) :
    ∀ k ∈ Icc (0 : ℝ) 1, Tendsto (fun T ↦ φ T k) lT (𝓝 a) := by
  have h0 : (0 : ℂ) ∈ U := by simpa using h01 0 ⟨le_rfl, zero_le_one⟩
  have h1 : ∀ᶠ T in lT, ∃ f : ℂ → ℂ, (DifferentiableOn ℂ f U ∧ ∀ z ∈ U, ‖f z‖ ≤ C) ∧
      ∀ k ∈ Icc (0 : ℝ) 1, f k = φ T k := by
    filter_upwards [hF, hφ] with T hT hT'
    obtain ⟨f, hf, hfC, hlim⟩ := exists_limit hU hc hT h0
      (frequently_ofReal zero_lt_one fun k hk ↦ ⟨φ T k, hT' k hk⟩)
    exact ⟨f, ⟨hf, hfC⟩, fun k hk ↦
      tendsto_nhds_unique (hlim.tendsto_at (h01 k hk)) (hT' k hk)⟩
  obtain ⟨Φ, hΦ⟩ := h1.choice
  have hk₂ : 0 < min k₁ 1 := lt_min hk₁ zero_lt_one
  have hsmall : ∀ k ∈ Icc (0 : ℝ) (min k₁ 1), Tendsto (fun T ↦ Φ T k) lT (𝓝 a) := by
    intro k hk
    refine (ha k ⟨hk.1, hk.2.trans (min_le_left _ _)⟩).congr' (hΦ.mono fun T hT ↦ ?_)
    exact (hT.2 k ⟨hk.1, hk.2.trans (min_le_right _ _)⟩).symm
  obtain ⟨f, hf, -, hlim⟩ := exists_limit hU hc (hΦ.mono fun T hT ↦ hT.1) h0
    (frequently_ofReal hk₂ fun k hk ↦ ⟨a, hsmall k hk⟩)
  have hfa : EqOn f (fun _ ↦ a) U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hf.analyticOnNhd hU)
      analyticOnNhd_const hc h0 (frequently_ofReal hk₂ fun k hk ↦ ?_)
    exact tendsto_nhds_unique
      (hlim.tendsto_at (h01 k ⟨hk.1, hk.2.trans (min_le_right _ _)⟩)) (hsmall k hk)
  intro k hk
  have h2 : f k = a := hfa (h01 k hk)
  have h3 := hlim.tendsto_at (h01 k hk)
  rw [h2] at h3
  exact h3.congr' (hΦ.mono fun T hT ↦ hT.2 k hk)

end FiniteRangeExclusion.Growth.Analytic
