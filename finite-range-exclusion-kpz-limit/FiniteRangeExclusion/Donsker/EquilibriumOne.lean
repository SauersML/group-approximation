/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Donsker.SeveralTimes
public import FiniteRangeExclusion.Donsker.ExclusionEquilibrium
public import FiniteRangeExclusion.Bridge.Limit

/-!
# The equilibrium limit from one time

`equilibriumLimit_of_oneTime`: convergence of finitely many heights at one time from fixed starts
(`EveryStartN p 1`) already gives the equilibrium limit at finitely many times. From the fair
start the configuration is fair at every time, so the rescaled profiles are tight with no further
input. The state at the first time is a random start for the later times, and the values observed
before are carried along as a memory.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace FiniteRangeExclusion.Donsker

open FiniteRangeExclusion FiniteRangeExclusion.Bridge

variable {p : ℤ →₀ ℝ≥0}

/-- A continuous cutoff: `0` up to `N`, `1` from `N + 1` on. -/
noncomputable def cut (N u : ℝ) : ℝ := max 0 (min 1 (u - N))

theorem cut_nonneg (N u : ℝ) : 0 ≤ cut N u := le_max_left _ _

theorem cut_le_one (N u : ℝ) : cut N u ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cut_eq_one {N u : ℝ} (h : N + 1 ≤ u) : cut N u = 1 := by
  unfold cut
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem cut_eq_zero {N u : ℝ} (h : u ≤ N) : cut N u = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem continuous_cut (N : ℝ) : Continuous (cut N) :=
  continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))

theorem exists_cut_small {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → ℝ) (mg : AEStronglyMeasurable g P) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∫ ω, cut n (g ω) ∂P < ε := by
  have h : Tendsto (fun n : ℕ => ∫ ω, cut n (g ω) ∂P) atTop (𝓝 (∫ _ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (continuous_cut n).comp_aestronglyMeasurable mg) (integrable_const _)
      (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (cut_nonneg _ _)]
      exact cut_le_one _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (g ω)] with n hn
      exact (cut_eq_zero hn).symm
  rw [integral_zero] at h
  exact (h.eventually_lt_const hε).exists

/-- Convergence in law of finitely many reals together with a random continuous function, from
finitely many values and a modulus. -/
theorem tendsto_pair {ι Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {l : Filter ι}
    [l.IsCountablyGenerated] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {d : ℕ} {Y : ι → Ω → Fin d → ℝ} {X : ι → Ω → C(ℝ, ℝ)}
    {Y₀ : Ω' → Fin d → ℝ} {X₀ : Ω' → C(ℝ, ℝ)} (mY : ∀ i, Measurable (Y i))
    (mX : ∀ i, Measurable (X i)) (mY₀ : Measurable Y₀) (mX₀ : Measurable X₀)
    (fdd : ∀ s : Finset ℝ, ∀ G : (Fin d → ℝ) × (s → ℝ) →ᵇ ℝ,
      Tendsto (fun i => ∫ ω, G (Y i ω, fun x => X i ω x) ∂P) l
        (𝓝 (∫ ω, G (Y₀ ω, fun x => X₀ ω x) ∂P')))
    (modulus : ∀ K η ε : ℝ, 0 < η → 0 < ε →
      ∃ δ > 0, ∀ᶠ i in l, P.real {ω | Rough (fun _ : Unit => X i ω) K δ η} ≤ ε)
    (F : (Fin d → ℝ) × C(ℝ, ℝ) →ᵇ ℝ) :
    Tendsto (fun i => ∫ ω, F (Y i ω, X i ω) ∂P) l (𝓝 (∫ ω, F (Y₀ ω, X₀ ω) ∂P')) := by
  set Z : ι → Ω → Option (Fin d) → C(ℝ, ℝ) := fun i ω k =>
    k.elim (X i ω) (fun j => ContinuousMap.const ℝ (Y i ω j)) with hZ
  set Z₀ : Ω' → Option (Fin d) → C(ℝ, ℝ) := fun ω k =>
    k.elim (X₀ ω) (fun j => ContinuousMap.const ℝ (Y₀ ω j)) with hZ₀
  have cF : Continuous fun g : Option (Fin d) → C(ℝ, ℝ) =>
      ((fun j => g (some j) 0), g none) :=
    (continuous_pi fun j =>
      (continuous_eval_const (F := C(ℝ, ℝ)) (0 : ℝ)).comp (continuous_apply (some j))).prodMk
      (continuous_apply none)
  have mZ : ∀ i (k : Option (Fin d)) (x : ℝ), Measurable fun ω => Z i ω k x := by
    intro i k x
    cases k with
    | none => exact (continuous_eval_const (F := C(ℝ, ℝ)) x).measurable.comp (mX i)
    | some j => exact (measurable_pi_apply j).comp (mY i)
  have mZ₀ : ∀ (k : Option (Fin d)) (x : ℝ), Measurable fun ω => Z₀ ω k x := by
    intro k x
    cases k with
    | none => exact (continuous_eval_const (F := C(ℝ, ℝ)) x).measurable.comp mX₀
    | some j => exact (measurable_pi_apply j).comp mY₀
  have conv := convLaw_of_fdd_of_modulus (κ := Option (Fin d)) (l := l) (P := P) (P' := P')
    (Z := Z) (Z₀ := Z₀) mZ mZ₀ (fun s G => by
      have cm : Continuous fun a : (Fin d → ℝ) × (s → ℝ) => fun q : Option (Fin d) × s =>
          q.1.elim (a.2 q.2) (fun j => a.1 j) := by
        refine continuous_pi fun q => ?_
        obtain ⟨k, x⟩ := q
        cases k with
        | none => exact (continuous_apply x).comp continuous_snd
        | some j => exact (continuous_apply j).comp continuous_fst
      have e : ∀ (y : Fin d → ℝ) (f : C(ℝ, ℝ)),
          (fun q : Option (Fin d) × s => q.1.elim (f q.2) (fun j => y j)) =
            fun q => (q.1.elim f (fun j => ContinuousMap.const ℝ (y j)) : C(ℝ, ℝ)) q.2 := by
        intro y f
        funext q
        obtain ⟨k, x⟩ := q
        cases k <;> rfl
      have h := fdd s (G.compContinuous ⟨_, cm⟩)
      have r : ∀ (y : Fin d → ℝ) (f : C(ℝ, ℝ)),
          (G.compContinuous ⟨_, cm⟩) (y, fun x : s => f x) =
            G (fun q => (q.1.elim f (fun j => ContinuousMap.const ℝ (y j)) : C(ℝ, ℝ)) q.2) :=
        fun y f => congrArg G (e y f)
      simp only [r] at h
      exact h)
    (fun K η ε hη hε => by
      obtain ⟨δ, δ0, h⟩ := modulus K η ε hη hε
      refine ⟨δ, δ0, h.mono fun i hi => le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hi⟩
      rintro ω ⟨k, x, hx, y, hy, hxy, hb⟩
      cases k with
      | none => exact ⟨(), x, hx, y, hy, hxy, hb⟩
      | some j =>
        change η < |Y i ω j - Y i ω j| at hb
        rw [sub_self, abs_zero] at hb
        exact absurd hb (not_lt.2 hη.le))
    (BoundedContinuousFunction.compContinuous F ⟨_, cF⟩)
  exact conv

/-- The rescaled fair start has a linear bound, uniformly in `T`. -/
theorem tail_fair {ε : ℝ} (hε : 0 < ε) : ∃ N : ℝ, 0 ≤ N ∧ ∀ᶠ T in atTop,
    fairLaw.real {η | ∃ q : ℚ, N * (1 + |(q : ℝ)|) < |rescale T 0 (heightOf η 0) q|} ≤ ε := by
  have := isProbabilityMeasure_fairLaw
  obtain ⟨Ω, _, P, B, _, hB⟩ := exists_standardBM
  set W : Ω × Ω → (ℝ →ᵇ ℝ) := fun ω => wdiv (twoSided (√2) B ω) with hW
  have path := isRandomPath_twoSided hB (√2)
  have fl := fluct_twoSided hB (√2)
  have hC : (0 : ℝ) ≤ 272 * (√2) ^ 4 * (gaussFour + 3) := by
    have : 0 ≤ gaussFour := integral_nonneg fun x => by positivity
    positivity
  have mW : AEStronglyMeasurable W (P.prod P) := aestronglyMeasurable_wdiv path hC fl
  obtain ⟨n, hn⟩ := exists_cut_small (P.prod P) (fun ω => ‖W ω‖) mW.norm hε
  have cc : Continuous fun f : ℝ →ᵇ ℝ => (cut n ‖f‖).toNNReal :=
    continuous_real_toNNReal.comp ((continuous_cut n).comp continuous_norm)
  set Φ : (ℝ →ᵇ ℝ) →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfBound ⟨_, cc⟩ 1 (fun f g => by
    change dist (cut n ‖f‖).toNNReal (cut n ‖g‖).toNNReal ≤ 1
    rw [NNReal.dist_eq, Real.coe_toNNReal _ (cut_nonneg _ _),
      Real.coe_toNNReal _ (cut_nonneg _ _)]
    have a1 := cut_nonneg n ‖f‖
    have a2 := cut_nonneg n ‖g‖
    have b1 := cut_le_one n ‖f‖
    have b2 := cut_le_one n ‖g‖
    exact abs_le.2 ⟨by linarith, by linarith⟩) with hΦ
  have law := tendsto_startW_fair hB Φ
  have lim : ∫⁻ ω, (Φ (W ω) : ℝ≥0∞) ∂(P.prod P) < ENNReal.ofReal ε := by
    have i : Integrable (fun ω => cut n ‖W ω‖) (P.prod P) :=
      Integrable.of_bound ((continuous_cut n).comp_aestronglyMeasurable mW.norm) 1
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (cut_nonneg _ _)]
          exact cut_le_one _ _)
    have e : ∫⁻ ω, (Φ (W ω) : ℝ≥0∞) ∂(P.prod P) =
        ENNReal.ofReal (∫ ω, cut n ‖W ω‖ ∂(P.prod P)) :=
      (ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun ω => cut_nonneg _ _)).symm
    rw [e]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hn
  refine ⟨n + 1, by positivity, (law.eventually_lt_const lim).mono fun T hT => ?_⟩
  set bad : Set Config :=
    {η | ∃ q : ℚ, (n + 1) * (1 + |(q : ℝ)|) < |rescale T 0 (heightOf η 0) q|} with hbad
  have mbad : MeasurableSet bad := by
    have e : bad = ⋃ q : ℚ,
        {η | (n + 1) * (1 + |(q : ℝ)|) < |rescale T 0 (heightOf η 0) q|} := by
      ext η
      simp [hbad]
    rw [e]
    refine MeasurableSet.iUnion fun q => measurableSet_lt measurable_const ?_
    exact (continuous_abs.measurable.comp ((continuous_eval_const (F := C(ℝ, ℝ))
      (q : ℝ)).measurable.comp ((measurable_prof T).comp
        (measurable_id.prodMk measurable_const : Measurable fun η : Config => (η, (0 : ℤ))))))
  have me : MeasurableEmbedding fun η : Config => (η, (0 : ℤ)) :=
    measurableEmbedding_prod_mk_right 0
  rw [me.lintegral_map] at hT
  have le : fairLaw bad ≤ ∫⁻ η, (Φ (startW T (η, 0)) : ℝ≥0∞) ∂fairLaw := by
    rw [← lintegral_indicator_one mbad]
    refine lintegral_mono fun η => ?_
    by_cases h : η ∈ bad
    swap
    · rw [indicator_of_notMem h]
      exact zero_le
    rw [indicator_of_mem h]
    obtain ⟨q, hq⟩ := h
    have w : (0 : ℝ) < 1 + |(q : ℝ)| := by positivity
    have big : (n : ℝ) + 1 ≤ ‖startW T (η, 0)‖ := by
      refine le_trans (le_of_lt ?_) ((startW T (η, 0)).norm_coe_le_norm q)
      rw [startW_apply, Real.norm_eq_abs, abs_div, abs_of_pos w, lt_div_iff₀ w]
      exact hq
    have e : Φ (startW T (η, 0)) = 1 := by
      change (cut n ‖startW T (η, 0)‖).toNNReal = 1
      rw [cut_eq_one big, Real.toNNReal_one]
    rw [e]
    simp
  exact ENNReal.toReal_le_of_le_ofReal hε.le (le.trans hT.le)

/-- From a start with fair configuration and tight height at `0`, the rescaled height has a tight
linear bound. -/
theorem linear_bound_of_fair {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] (S : ℝ → A → Config × ℤ) (mS : ∀ T, Measurable (S T))
    (hev : ∀ T α, Even (S T α).2)
    (law : ∀ᶠ T in atTop, μ.map (fun α => (S T α).1) = fairLaw)
    (origin : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ T in atTop,
      μ.real {α | R < |prof T (S T α) 0|} ≤ ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ᶠ T in atTop, μ.real {α | prof T (S T α) ∉ bounded M} ≤ ε := by
  obtain ⟨N, N0, hN⟩ := tail_fair (half_pos hε)
  obtain ⟨R, hR⟩ := origin _ (half_pos hε)
  set R' := max R 0 with hR'
  refine ⟨R' + 2 * N, ?_⟩
  filter_upwards [hN, hR, law] with T h1 h2 h3
  set bad : Set Config :=
    {η | ∃ q : ℚ, N * (1 + |(q : ℝ)|) < |rescale T 0 (heightOf η 0) q|} with hbad
  have sub : {α | prof T (S T α) ∉ bounded (R' + 2 * N)} ⊆
      ((fun α => (S T α).1) ⁻¹' bad) ∪ {α | R < |prof T (S T α) 0|} := by
    intro α hα
    by_contra hc
    rw [mem_union, not_or] at hc
    obtain ⟨c1, c2⟩ := hc
    apply hα
    set η := (S T α).1 with hη
    have base : ∀ X : ℝ, |rescale T 0 (heightOf η 0) X| ≤ N * (1 + |X|) := by
      have cl : IsClosed {X : ℝ | |rescale T 0 (heightOf η 0) X| ≤ N * (1 + |X|)} :=
        isClosed_le (continuous_abs.comp (continuous_rescale _ _ _))
          (continuous_const.mul (continuous_const.add continuous_abs))
      have rat : range ((↑) : ℚ → ℝ) ⊆
          {X : ℝ | |rescale T 0 (heightOf η 0) X| ≤ N * (1 + |X|)} := by
        rintro _ ⟨q, rfl⟩
        exact not_lt.1 fun h => c1 ⟨q, h⟩
      intro X
      exact closure_minimal rat cl (Rat.denseRange_cast (𝕜 := ℝ) X)
    have o : |prof T (S T α) 0| ≤ R' := (not_lt.1 c2).trans (le_max_left _ _)
    obtain ⟨k, hk⟩ := hev T α
    have shift : ∀ X : ℝ, prof T (S T α) X =
        rescale T 0 (heightOf η 0) X + (T / 2) ^ (-(1 / 3 : ℝ)) * (2 * k) := by
      intro X
      have h := rescale_shift T 0 0 η (S T α).2 k X
      have z : (S T α).2 - 2 * k = 0 := by omega
      rw [z] at h
      change rescale T 0 (heightOf η (S T α).2) X = _
      rw [h]
      ring
    intro X
    have e : prof T (S T α) X =
        prof T (S T α) 0 + (rescale T 0 (heightOf η 0) X - rescale T 0 (heightOf η 0) 0) := by
      rw [shift X, shift 0]
      ring
    have b1 := base X
    have b0 := base 0
    rw [abs_zero, add_zero, mul_one] at b0
    have R0 : 0 ≤ R' := le_max_right _ _
    have t1 := abs_add_le (prof T (S T α) 0)
      (rescale T 0 (heightOf η 0) X - rescale T 0 (heightOf η 0) 0)
    have t2 := abs_sub (rescale T 0 (heightOf η 0) X) (rescale T 0 (heightOf η 0) 0)
    rw [e]
    have X0 := abs_nonneg X
    have a1 : 0 ≤ R' * |X| := mul_nonneg R0 X0
    have a2 : 0 ≤ N * |X| := mul_nonneg N0 X0
    nlinarith
  have m1 : Measurable fun α => (S T α).1 := (mS T).fst
  have mbad : MeasurableSet bad := by
    have e : bad = ⋃ q : ℚ,
        {η | N * (1 + |(q : ℝ)|) < |rescale T 0 (heightOf η 0) q|} := by
      ext η
      simp [hbad]
    rw [e]
    refine MeasurableSet.iUnion fun q => measurableSet_lt measurable_const ?_
    exact (continuous_abs.measurable.comp ((continuous_eval_const (F := C(ℝ, ℝ))
      (q : ℝ)).measurable.comp ((measurable_prof T).comp
        (measurable_id.prodMk measurable_const : Measurable fun η : Config => (η, (0 : ℤ))))))
  have p1 : μ.real ((fun α => (S T α).1) ⁻¹' bad) ≤ ε / 2 := by
    rw [← map_measureReal_apply m1 mbad, h3]
    exact h1
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  linarith

/-- The height at `0` of a converging family of profiles is tight. -/
theorem origin_tight {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (S : ℝ → A → Config × ℤ) (mS : ∀ T, Measurable (S T)) {d : ℕ} (V : ℝ → A → (Fin d → ℝ))
    (mV : ∀ T, Measurable (V T)) (ν : Measure ((Fin d → ℝ) × C(ℝ, ℝ))) [IsProbabilityMeasure ν]
    (hlaw : ∀ F : (Fin d → ℝ) × C(ℝ, ℝ) →ᵇ ℝ,
      Tendsto (fun T => ∫ α, F (V T α, -prof T (S T α)) ∂μ) atTop (𝓝 (∫ z, F z ∂ν)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ T in atTop, μ.real {α | R < |prof T (S T α) 0|} ≤ ε := by
  have ev : Continuous fun z : (Fin d → ℝ) × C(ℝ, ℝ) => |z.2 0| :=
    continuous_abs.comp ((continuous_eval_const (F := C(ℝ, ℝ)) (0 : ℝ)).comp continuous_snd)
  obtain ⟨n, hn⟩ := exists_cut_small ν (fun z => |z.2 0|) ev.aestronglyMeasurable hε
  set G : (Fin d → ℝ) × C(ℝ, ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => cut n |z.2 0|) ((continuous_cut n).comp ev) 1 (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cut_nonneg _ _)]
      exact cut_le_one _ _) with hG
  refine ⟨n + 1, ((hlaw G).eventually_lt_const hn).mono fun T hT => ?_⟩
  have mY : Measurable fun α => (V T α, -prof T (S T α)) :=
    (mV T).prodMk ((continuous_neg.measurable).comp ((measurable_prof T).comp (mS T)))
  have i : Integrable (fun α => G (V T α, -prof T (S T α))) μ :=
    Integrable.of_bound (G.continuous.measurable.comp mY).aestronglyMeasurable ‖G‖
      (ae_of_all _ fun α => G.norm_coe_le_norm _)
  have mset : MeasurableSet {α | (n : ℝ) + 1 < |prof T (S T α) 0|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((continuous_eval_const (F := C(ℝ, ℝ)) (0 : ℝ)).measurable.comp
        ((measurable_prof T).comp (mS T))))
  refine le_trans ?_ hT.le
  rw [← integral_indicator_one mset]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator mset) i fun α => ?_
  by_cases h : α ∈ {α | (n : ℝ) + 1 < |prof T (S T α) 0|}
  swap
  · rw [indicator_of_notMem h]
    exact cut_nonneg _ _
  rw [indicator_of_mem h]
  change 1 ≤ cut n |(-prof T (S T α)) 0|
  rw [ContinuousMap.neg_apply, abs_neg]
  exact (cut_eq_one (le_of_lt h)).ge

theorem tail_increments {m : ℕ} (u : Fin (m + 1) → ℝ) :
    Fin.tail (increments u) = increments (fun i : Fin m => u i.succ - u 0) := by
  funext i
  unfold Fin.tail increments
  rcases i with ⟨i, hi⟩
  rcases i with _ | i
  · change u (Fin.succ ⟨0, hi⟩) - u 0 = u (Fin.succ ⟨0, hi⟩) - u 0 - 0
    ring
  · change u (Fin.succ ⟨i + 1, hi⟩) - u (Fin.succ ⟨i, Nat.lt_of_succ_lt hi⟩) =
      u (Fin.succ ⟨i + 1, hi⟩) - u 0 - (u (Fin.succ ⟨i, Nat.lt_of_succ_lt hi⟩) - u 0)
    ring

/-- Errors that vanish do not change the limit of a bounded Lipschitz function. -/
theorem tendsto_of_close {K : ℝ≥0} {E : Type*} [PseudoMetricSpace E] {Fl : E → ℝ}
    (hK : LipschitzWith K Fl) {a b : ℝ → ℝ} {err : ℝ → ℝ} {l : ℝ} (err0 : Tendsto err atTop (𝓝 0))
    (close : ∀ᶠ T in atTop, |a T - b T| ≤ (K : ℝ) * |err T|) (hb : Tendsto b atTop (𝓝 l)) :
    Tendsto a atTop (𝓝 l) := by
  have e0 : Tendsto (fun T => (K : ℝ) * |err T|) atTop (𝓝 ((K : ℝ) * |0|)) :=
    err0.abs.const_mul _
  rw [abs_zero, mul_zero] at e0
  have diff : Tendsto (fun T => a T - b T) atTop (𝓝 0) :=
    squeeze_zero_norm' (close.mono fun T h => by rwa [Real.norm_eq_abs]) e0
  have := diff.add hb
  rw [zero_add] at this
  exact this.congr fun T => sub_add_cancel _ _

set_option maxHeartbeats 3200000 in
/-- **Heights at several times from one time**, from random starts with fair configuration. The
start carries a memory of finitely many reals. -/
theorem tendsto_heights_of_oneTime (hd : 0 < drift p) (H : EveryStartN p 1)
    (κ : ℝ → Kernel C(ℝ, ℝ) C(ℝ, ℝ)) (hκ : ∀ t > 0, IsKPZKernel t (κ t)) (n : ℕ) :
    ∀ (u : Fin n → ℝ), (∀ i, 0 < u i) → StrictMono u →
    ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
      (S : ℝ → A → Config × ℤ), (∀ T, Measurable (S T)) → (∀ T α, Even (S T α).2) →
    (∀ T, 0 ≤ T → μ.map (fun α => (S T α).1) = fairLaw) →
    ∀ (d : ℕ) (V : ℝ → A → (Fin d → ℝ)), (∀ T, Measurable (V T)) →
    ∀ (ν : Measure ((Fin d → ℝ) × C(ℝ, ℝ))) [IsProbabilityMeasure ν],
    (∀ F : (Fin d → ℝ) × C(ℝ, ℝ) →ᵇ ℝ,
      Tendsto (fun T => ∫ α, F (V T α, -prof T (S T α)) ∂μ) atTop (𝓝 (∫ z, F z ∂ν))) →
    ∀ (s : Finset ℝ) (F : (Fin d → ℝ) × (Fin (n + 1) × s → ℝ) →ᵇ ℝ),
    Tendsto (fun T => ∫ w, F (V T w.1, fun q => Fin.cases (motive := fun _ => ℝ)
        (-prof T (S T w.1) q.2)
        (fun i => -scaledHeight (exclusion p) (drift p) T w.2 (S T w.1).1 (S T w.1).2 (u i) q.2)
        q.1) ∂(μ.prod (clockLaw ℤ))) atTop
      (𝓝 (∫ z, chainMean κ n (increments u) z.2
        (fun r => F (z.1, fun q => (Fin.cons z.2 r : Fin (n + 1) → C(ℝ, ℝ)) q.1 q.2)) ∂ν)) := by
  induction n with
  | zero =>
    intro u _ _ A _ μ _ S _ _ _ d V _ ν _ hlaw s F
    have := isProbabilityMeasure_clockLaw ℤ
    have cm : Continuous fun z : (Fin d → ℝ) × C(ℝ, ℝ) =>
        (z.1, fun q : Fin 1 × s => z.2 q.2) :=
      continuous_fst.prodMk (continuous_pi fun q =>
        (continuous_eval_const (F := C(ℝ, ℝ)) (q.2 : ℝ)).comp continuous_snd)
    have h := hlaw (F.compContinuous ⟨_, cm⟩)
    have e1 : ∀ T, ∫ w, F (V T w.1, fun q => Fin.cases (motive := fun _ => ℝ)
          (-prof T (S T w.1) q.2)
          (fun i => -scaledHeight (exclusion p) (drift p) T w.2 (S T w.1).1 (S T w.1).2 (u i) q.2)
          q.1) ∂(μ.prod (clockLaw ℤ)) =
        ∫ α, (F.compContinuous ⟨_, cm⟩) (V T α, -prof T (S T α)) ∂μ := by
      intro T
      have e : (fun w : A × Marks ℤ => F (V T w.1, fun q => Fin.cases (motive := fun _ => ℝ)
            (-prof T (S T w.1) q.2)
            (fun i => -scaledHeight (exclusion p) (drift p) T w.2 (S T w.1).1 (S T w.1).2
              (u i) q.2) q.1)) =
          fun w => (F.compContinuous ⟨_, cm⟩) (V T w.1, -prof T (S T w.1)) := by
        funext w
        change _ = F (V T w.1, fun q => (-prof T (S T w.1)) q.2)
        congr 2
        funext q
        obtain ⟨j, x⟩ := q
        obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
      rw [e, integral_fun_fst (fun α => (F.compContinuous ⟨_, cm⟩) (V T α, -prof T (S T α)))]
      simp
    have e2 : ∀ z : (Fin d → ℝ) × C(ℝ, ℝ), chainMean κ 0 (increments u) z.2
          (fun r => F (z.1, fun q => (Fin.cons z.2 r : Fin 1 → C(ℝ, ℝ)) q.1 q.2)) =
        (F.compContinuous ⟨_, cm⟩) z := by
      intro z
      change F (z.1, fun q => (Fin.cons z.2 Fin.elim0 : Fin 1 → C(ℝ, ℝ)) q.1 q.2) =
        F (z.1, fun q => z.2 q.2)
      congr 2
      funext q
      obtain ⟨j, x⟩ := q
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    simp only [e1, e2]
    exact h
  | succ n IH =>
    intro u u0 um A _ μ _ S mS hev hfair d V mV ν _ hlaw s F
    have := isProbabilityMeasure_clockLaw ℤ
    have := isProbabilityMeasure_fairLaw
    have supp : p.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [drift, h, Finset.sum_empty] at hd
      exact lt_irrefl _ hd
    -- the later times
    set u' : Fin n → ℝ := fun i => u i.succ - u 0 with hu'
    have u0' : ∀ i, 0 < u' i := fun i => sub_pos.2 (um (Fin.succ_pos i))
    have um' : StrictMono u' := fun i j h =>
      sub_lt_sub_right (um (Fin.succ_lt_succ_iff.2 h)) _
    have mk := fun i => isMarkovKernel_increments hκ u0 um i
    have mk' := fun i => isMarkovKernel_increments hκ u0' um' i
    have := (hκ (u 0) (u0 0)).markov
    have := isMarkovKernel_chainKernel κ (n + 1) (increments u) mk
    -- the start at the first time
    set S' : ℝ → A × Marks ℤ → Config × ℤ := fun T w =>
      restart p T (u 0) w.2 (S T w.1).1 (S T w.1).2 with hS'
    have mfull : ∀ (T v : ℝ),
        Measurable fun w : A × Marks ℤ => full p v w.2 (S T w.1).1 := fun T v =>
      measurable_state_comp (exclusion p) (measurable_rate_exclusion p) v
        (f := fun w : A × Marks ℤ => (S T w.1).1) (g := fun w => w.2)
        ((mS T).comp measurable_fst).fst measurable_snd
    have mS' : ∀ T, Measurable (S' T) := by
      intro T
      refine (mfull T _).fst.prodMk ?_
      exact (measurable_of_countable fun a : ℤ × ℤ => a.1 + 2 * a.2 - 2 * ⌊u 0 * T / 4⌋).comp
        (((mS T).comp measurable_fst).snd.prodMk (mfull T _).snd)
    have hev' : ∀ T w, Even (S' T w).2 := fun T w =>
      ((hev T w.1).add (even_two_mul _)).sub (even_two_mul _)
    have hfair' : ∀ T, 0 ≤ T →
        (μ.prod (clockLaw ℤ)).map (fun w => (S' T w).1) = fairLaw := by
      intro T hT
      have s0 : 0 ≤ u 0 * T / drift p := div_nonneg (mul_nonneg (u0 0).le hT) hd.le
      have m1 : Measurable fun α => (S T α).1 := (mS T).fst
      have mst : Measurable fun x : Config × Marks ℤ =>
          (state (exclusion p) x.2 (u 0 * T / drift p) x.1).1 :=
        measurable_fst.comp (measurable_state _ (measurable_rate_exclusion p) _)
      have e : (fun w : A × Marks ℤ => (S' T w).1) =
          (fun x : Config × Marks ℤ => (state (exclusion p) x.2 (u 0 * T / drift p) x.1).1) ∘
            Prod.map (fun α => (S T α).1) id := rfl
      rw [e, ← Measure.map_map mst (m1.prodMap measurable_id),
        ← Measure.map_prod_map _ _ m1 measurable_id, Measure.map_id, hfair T hT]
      exact Bridge.map_state_fairLaw supp s0
    -- the memory
    set e : Fin d ⊕ s ≃ Fin (Fintype.card (Fin d ⊕ s)) := Fintype.equivFin _ with he
    set d' := Fintype.card (Fin d ⊕ s) with hd'
    set comb : (Fin d → ℝ) → (s → ℝ) → (Fin d' → ℝ) := fun v y k =>
      Sum.elim v y (e.symm k) with hcomb
    have ccomb : Continuous fun a : (Fin d → ℝ) × (s → ℝ) => comb a.1 a.2 := by
      refine continuous_pi fun k => ?_
      simp only [hcomb]
      rcases e.symm k with i | x
      · exact (continuous_apply i).comp continuous_fst
      · exact (continuous_apply x).comp continuous_snd
    have comb_l : ∀ v y i, comb v y (e (Sum.inl i)) = v i := by
      intro v y i
      simp only [hcomb, Equiv.symm_apply_apply, Sum.elim_inl]
    have comb_r : ∀ v y x, comb v y (e (Sum.inr x)) = y x := by
      intro v y x
      simp only [hcomb, Equiv.symm_apply_apply, Sum.elim_inr]
    set V' : ℝ → A × Marks ℤ → (Fin d' → ℝ) := fun T w =>
      comb (V T w.1) (fun x => -prof T (S T w.1) x) with hV'
    have mneg : Measurable fun f : C(ℝ, ℝ) => -f := continuous_neg.measurable
    have mV' : ∀ T, Measurable (V' T) := by
      intro T
      refine ccomb.measurable.comp (((mV T).comp measurable_fst).prodMk
        (measurable_pi_iff.2 fun x => ?_))
      exact (continuous_eval_const (F := C(ℝ, ℝ)) (x : ℝ)).measurable.comp
        (mneg.comp ((measurable_prof T).comp ((mS T).comp measurable_fst)))
    -- the limit of the memory and the start
    set Kk : Kernel ((Fin d → ℝ) × C(ℝ, ℝ)) C(ℝ, ℝ) :=
      (κ (u 0)).comap Prod.snd measurable_snd with hKk
    have : IsMarkovKernel Kk := by
      rw [hKk]
      infer_instance
    set Q : Measure (((Fin d → ℝ) × C(ℝ, ℝ)) × C(ℝ, ℝ)) := ν.compProd Kk with hQ
    set Φ : ((Fin d → ℝ) × C(ℝ, ℝ)) × C(ℝ, ℝ) → (Fin d' → ℝ) × C(ℝ, ℝ) := fun q =>
      (comb q.1.1 (fun x => q.1.2 x), q.2) with hΦ
    have mΦ1 : Measurable fun q : ((Fin d → ℝ) × C(ℝ, ℝ)) × C(ℝ, ℝ) =>
        comb q.1.1 (fun x => q.1.2 x) :=
      ccomb.measurable.comp (measurable_fst.fst.prodMk (measurable_pi_iff.2 fun x =>
        (continuous_eval_const (F := C(ℝ, ℝ)) (x : ℝ)).measurable.comp measurable_fst.snd))
    have mΦ : Measurable Φ := mΦ1.prodMk measurable_snd
    set ν' : Measure ((Fin d' → ℝ) × C(ℝ, ℝ)) := Q.map Φ with hν'
    have : IsProbabilityMeasure ν' :=
      (Measure.isProbabilityMeasure_map_iff mΦ.aemeasurable).2 inferInstance
    have lawev : ∀ᶠ T in atTop, μ.map (fun α => (S T α).1) = fairLaw :=
      (eventually_ge_atTop 0).mono hfair
    have hlin := linear_bound_of_fair μ S mS hev lawev (origin_tight μ S mS V mV ν hlaw)
    set err : ℝ → ℝ := fun T =>
      (T / 2) ^ (-(1 / 3 : ℝ)) * (u 0 * T / 2 - 2 * ⌊u 0 * T / 4⌋) with herr
    have err0 : Tendsto err atTop (𝓝 0) := tendsto_shift_error (u 0)
    have restart_eq : ∀ (T : ℝ) (w : A × Marks ℤ) (x : ℝ), -prof T (S' T w) x =
        -scaledHeight (exclusion p) (drift p) T w.2 (S T w.1).1 (S T w.1).2 (u 0) x -
          err T := by
      intro T w x
      change -(rescale T 0 (heightOf (S' T w).1 (S' T w).2) x) = _
      unfold scaledHeight
      simp only [hS', restart, herr, full]
      rw [rescale_shift T 0 (u 0 * T / 2)]
      ring
    have hlaw' : ∀ G : (Fin d' → ℝ) × C(ℝ, ℝ) →ᵇ ℝ,
        Tendsto (fun T => ∫ w, G (V' T w, -prof T (S' T w)) ∂(μ.prod (clockLaw ℤ))) atTop
          (𝓝 (∫ z, G z ∂ν')) := by
      intro G
      have lim : ∫ z, G z ∂ν' = ∫ q, G (comb q.1.1 (fun x => q.1.2 x), q.2) ∂Q := by
        rw [hν', integral_map mΦ.aemeasurable G.continuous.aestronglyMeasurable]
      rw [lim]
      have mX : ∀ T, Measurable fun w => -prof T (S' T w) := fun T =>
        mneg.comp ((measurable_prof T).comp (mS' T))
      refine tendsto_pair (P := μ.prod (clockLaw ℤ)) (P' := Q) (Y := V')
        (X := fun T w => -prof T (S' T w)) (Y₀ := fun q => comb q.1.1 (fun x => q.1.2 x))
        (X₀ := fun q => q.2) mV' mX mΦ1 measurable_snd ?_ ?_ G
      swap
      · intro K η ε hη hε
        have mY : ∀ T, Measurable fun w => (S' T w).1 := fun T => (mS' T).fst
        obtain ⟨δ, δ0, h⟩ := tight_of_fair (P := μ.prod (clockLaw ℤ)) (l := atTop)
          (Y := fun T w => (S' T w).1) mY ((eventually_ge_atTop 0).mono hfair')
          (T := fun T => T) tendsto_id (fun T w => (S' T w).2) (fun _ => 0) K hη hε
        refine ⟨δ, δ0, h.mono fun T hT => le_trans
          (measureReal_mono ?_ (measure_ne_top _ _)) hT⟩
        rintro w ⟨_, x, hx, y, hy, hxy, hb⟩
        refine ⟨x, hx, y, hy, hxy, ?_⟩
        change η < |-(prof T (S' T w) x) - -(prof T (S' T w) y)| at hb
        rw [neg_sub_neg, abs_sub_comm] at hb
        exact hb
      intro s' G'
      have mJ : ∀ T, Measurable fun w => (V' T w, fun x : s' => -prof T (S' T w) x) :=
        fun T => (mV' T).prodMk (measurable_pi_iff.2 fun x =>
          (continuous_eval_const (F := C(ℝ, ℝ)) (x : ℝ)).measurable.comp (mX T))
      have mJ₀ : Measurable fun q : ((Fin d → ℝ) × C(ℝ, ℝ)) × C(ℝ, ℝ) =>
          (comb q.1.1 (fun x => q.1.2 x), fun x : s' => q.2 x) :=
        mΦ1.prodMk (measurable_pi_iff.2 fun x =>
          (continuous_eval_const (F := C(ℝ, ℝ)) (x : ℝ)).measurable.comp measurable_snd)
      have conv : ConvLaw atTop
          (fun T w => (V' T w, fun x : s' => -prof T (S' T w) x)) (μ.prod (clockLaw ℤ))
          (fun q : ((Fin d → ℝ) × C(ℝ, ℝ)) × C(ℝ, ℝ) =>
            (comb q.1.1 (fun x => q.1.2 x), fun x : s' => q.2 x)) Q := by
        refine convLaw_of_lipschitz (fun T => (mJ T).aestronglyMeasurable)
          mJ₀.aestronglyMeasurable fun Fl ⟨C, hC⟩ ⟨K, hK⟩ => ?_
        have bFl : ∀ y, ‖Fl y‖ ≤ ‖Fl 0‖ + C := by
          intro y
          have h1 := hC y 0
          rw [dist_eq_norm] at h1
          have h2 := norm_le_norm_add_norm_sub' (Fl y) (Fl 0)
          linarith
        set es' := s'.equivFin with hes'
        set es := s.equivFin with hes
        set X : Fin s'.card → ℝ := fun i => (es'.symm i : ℝ) with hX
        set y : Fin s.card → ℝ := fun j => (es.symm j : ℝ) with hy
        set M : (Fin d → ℝ) × ((Fin s'.card → ℝ) × (Fin s.card → ℝ)) →
            (Fin d' → ℝ) × (s' → ℝ) := fun a =>
          (comb a.1 (fun x => a.2.2 (es x)), fun x => a.2.1 (es' x)) with hM
        have cM : Continuous M := by
          refine Continuous.prodMk ?_ (continuous_pi fun x =>
            (continuous_apply _).comp (continuous_fst.comp continuous_snd))
          exact ccomb.comp (continuous_fst.prodMk (continuous_pi fun x =>
            (continuous_apply _).comp (continuous_snd.comp continuous_snd)))
        set F1 : (Fin d → ℝ) × ((Fin s'.card → ℝ) × (Fin s.card → ℝ)) →ᵇ ℝ :=
          BoundedContinuousFunction.ofNormedAddCommGroup (fun a => Fl (M a))
            (hK.continuous.comp cM) _ (fun a => bFl _) with hF1
        have one := randomStart_compact H μ S mS hev V mV ν hlaw hlin κ hκ s'.card s.card
          (fun _ : Fin 1 => u 0) (fun _ => u0 0)
          (fun i j h => absurd h (by rw [Subsingleton.elim (α := Fin 1) i j]; exact lt_irrefl _))
          (fun _ => 0) X y F1
        have i0 : increments (fun _ : Fin 1 => u 0) 0 = u 0 := by simp [increments]
        have back : ∀ (x : C(ℝ, ℝ)), (fun z : s => x (y (es z))) = fun z : s => x z := by
          intro x
          funext z
          simp only [hy, Equiv.symm_apply_apply]
        have back' : ∀ (x : C(ℝ, ℝ)), (fun z : s' => x (X (es' z))) = fun z : s' => x z := by
          intro x
          funext z
          simp only [hX, Equiv.symm_apply_apply]
        have lim1 : ∫ z, chainMean κ 1 (increments (fun _ : Fin 1 => u 0)) z.2
              (fun r => F1 (z.1, (fun i => r 0 (X i), fun j => z.2 (y j)))) ∂ν =
            ∫ q, Fl (comb q.1.1 (fun x => q.1.2 x), fun x : s' => q.2 x) ∂Q := by
          have i : Integrable (fun q : ((Fin d → ℝ) × C(ℝ, ℝ)) × C(ℝ, ℝ) =>
              Fl (comb q.1.1 (fun x => q.1.2 x), fun x : s' => q.2 x)) Q :=
            Integrable.of_bound (hK.continuous.measurable.comp mJ₀).aestronglyMeasurable _
              (ae_of_all _ fun q => bFl _)
          rw [hQ, Measure.integral_compProd (hQ ▸ i)]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          change ∫ g, F1 (z.1, (fun i => g (X i), fun j => z.2 (y j)))
              ∂(κ (increments (fun _ : Fin 1 => u 0) 0) z.2) =
            ∫ g, Fl (comb z.1 (fun x => z.2 x), fun x : s' => g x) ∂(κ (u 0) z.2)
          rw [i0]
          refine integral_congr_ae (ae_of_all _ fun g => ?_)
          change Fl (comb z.1 (fun x => z.2 (y (es x))), fun x => g (X (es' x))) = _
          rw [back, back']
        rw [lim1] at one
        refine tendsto_of_close hK err0 (Eventually.of_forall fun T => ?_) one
        set obs : A × Marks ℤ → (Fin d → ℝ) × ((Fin s'.card → ℝ) × (Fin s.card → ℝ)) :=
          fun w => (V T w.1, (fun i => -scaledHeight (exclusion p) (drift p) T w.2 (S T w.1).1
            (S T w.1).2 (u 0) (X i), fun j => -prof T (S T w.1) (y j))) with hobs
        have mobs : Measurable obs := by
          refine ((mV T).comp measurable_fst).prodMk ((measurable_pi_iff.2 fun i => ?_).prodMk
            (measurable_pi_iff.2 fun j => ?_))
          · exact ((measurable_scaledHeight p _ _ _ _).comp
              (((mS T).comp measurable_fst).prodMk measurable_snd)).neg
          · exact (continuous_eval_const (F := C(ℝ, ℝ)) (y j)).measurable.comp
              (mneg.comp ((measurable_prof T).comp ((mS T).comp measurable_fst)))
        have i1 : Integrable (fun w => Fl (V' T w, fun x : s' => -prof T (S' T w) x))
            (μ.prod (clockLaw ℤ)) :=
          Integrable.of_bound (hK.continuous.measurable.comp (mJ T)).aestronglyMeasurable _
            (ae_of_all _ fun w => bFl _)
        have i2 : Integrable (fun w => F1 (obs w)) (μ.prod (clockLaw ℤ)) :=
          Integrable.of_bound (F1.continuous.measurable.comp mobs).aestronglyMeasurable ‖F1‖
            (ae_of_all _ fun w => F1.norm_coe_le_norm _)
        change |(∫ w, Fl (V' T w, fun x : s' => -prof T (S' T w) x) ∂(μ.prod (clockLaw ℤ))) -
            ∫ w, F1 (obs w) ∂(μ.prod (clockLaw ℤ))| ≤ (K : ℝ) * |err T|
        rw [← integral_sub i1 i2, ← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (C := (K : ℝ) * |err T|)
          (ae_of_all _ fun w => ?_)).trans (by simp)
        change ‖Fl (V' T w, fun x : s' => -prof T (S' T w) x) - Fl (M (obs w))‖ ≤ _
        rw [← dist_eq_norm]
        refine (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
        have m1 : (M (obs w)).1 = V' T w := by
          change comb (V T w.1) (fun x => (-prof T (S T w.1)) (y (es x))) =
            comb (V T w.1) (fun x => -prof T (S T w.1) x)
          rw [back]
          rfl
        rw [Prod.dist_eq, m1, dist_self]
        refine max_le (abs_nonneg _) ((dist_pi_le_iff (abs_nonneg _)).2 fun x => ?_)
        have m2 : (M (obs w)).2 x =
            -scaledHeight (exclusion p) (drift p) T w.2 (S T w.1).1 (S T w.1).2 (u 0) x := by
          change -scaledHeight (exclusion p) (drift p) T w.2 (S T w.1).1 (S T w.1).2 (u 0)
            (X (es' x)) = _
          simp only [hX, Equiv.symm_apply_apply]
        have m3 : (-prof T (S' T w)) (x : ℝ) =
            -scaledHeight (exclusion p) (drift p) T w.2 (S T w.1).1 (S T w.1).2 (u 0) x -
              err T := restart_eq T w x
        rw [Real.dist_eq]
        change |(-prof T (S' T w)) (x : ℝ) - (M (obs w)).2 x| ≤ |err T|
        rw [m2, m3, sub_sub_cancel_left, abs_neg]
      exact conv G'
    -- the induction
    have cG : Continuous fun a : (Fin d' → ℝ) × (Fin (n + 1) × s → ℝ) =>
        ((fun i => a.1 (e (Sum.inl i))), fun q : Fin (n + 1 + 1) × s =>
          Fin.cases (motive := fun _ => ℝ) (a.1 (e (Sum.inr q.2))) (fun i => a.2 (i, q.2)) q.1) := by
      refine (continuous_pi fun i => (continuous_apply _).comp continuous_fst).prodMk
        (continuous_pi fun q => ?_)
      obtain ⟨j, x⟩ := q
      induction j using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero]
        exact (continuous_apply _).comp continuous_fst
      | succ i =>
        simp only [Fin.cases_succ]
        exact (continuous_apply _).comp continuous_snd
    have next := IH u' u0' um' (A × Marks ℤ) (μ.prod (clockLaw ℤ)) S' mS' hev' hfair' d' V' mV'
      ν' hlaw' s (F.compContinuous ⟨_, cG⟩)
    -- the limit
    have : IsMarkovKernel ((chainKernel κ (n + 1) (increments u)).comap
        (Prod.snd : (Fin d → ℝ) × C(ℝ, ℝ) → C(ℝ, ℝ)) measurable_snd) := inferInstance
    set R : Measure (((Fin d → ℝ) × C(ℝ, ℝ)) × (Fin (n + 1) → C(ℝ, ℝ))) :=
      ν.compProd ((chainKernel κ (n + 1) (increments u)).comap Prod.snd measurable_snd) with hR
    set J₀ : ((Fin d → ℝ) × C(ℝ, ℝ)) × (Fin (n + 1) → C(ℝ, ℝ)) →
        (Fin d → ℝ) × (Fin (n + 1 + 1) × s → ℝ) := fun q =>
      (q.1.1, fun a => (Fin.cons q.1.2 q.2 : Fin (n + 1 + 1) → C(ℝ, ℝ)) a.1 a.2) with hJ₀
    have mJ₀ : Measurable J₀ :=
      measurable_fst.fst.prodMk (measurable_pi_iff.2 fun a =>
        (continuous_eval_const (F := C(ℝ, ℝ)) (a.2 : ℝ)).measurable.comp
          ((measurable_pi_apply a.1).comp (measurable_cons (n + 1))))
    set J : ℝ → A × Marks ℤ → (Fin d → ℝ) × (Fin (n + 1 + 1) × s → ℝ) := fun T w =>
      (V T w.1, fun q => Fin.cases (motive := fun _ => ℝ) (-prof T (S T w.1) q.2)
        (fun i => -scaledHeight (exclusion p) (drift p) T w.2 (S T w.1).1 (S T w.1).2 (u i) q.2)
        q.1) with hJ
    have mJ : ∀ T, Measurable (J T) := by
      intro T
      refine ((mV T).comp measurable_fst).prodMk (measurable_pi_iff.2 fun q => ?_)
      obtain ⟨j, x⟩ := q
      induction j using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero]
        exact (continuous_eval_const (F := C(ℝ, ℝ)) (x : ℝ)).measurable.comp
          (mneg.comp ((measurable_prof T).comp ((mS T).comp measurable_fst)))
      | succ i =>
        simp only [Fin.cases_succ]
        exact ((measurable_scaledHeight p _ _ _ _).comp
          (((mS T).comp measurable_fst).prodMk measurable_snd)).neg
    have law : ConvLaw atTop J (μ.prod (clockLaw ℤ)) J₀ R := by
      refine convLaw_of_lipschitz (fun T => (mJ T).aestronglyMeasurable)
        mJ₀.aestronglyMeasurable fun Fl ⟨C, hC⟩ ⟨K, hK⟩ => ?_
      have bFl : ∀ y, ‖Fl y‖ ≤ ‖Fl 0‖ + C := by
        intro y
        have h1 := hC y 0
        rw [dist_eq_norm] at h1
        have h2 := norm_le_norm_add_norm_sub' (Fl y) (Fl 0)
        linarith
      set Fb : (Fin d → ℝ) × (Fin (n + 1 + 1) × s → ℝ) →ᵇ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup Fl hK.continuous _ bFl with hFb
      have nx := IH u' u0' um' (A × Marks ℤ) (μ.prod (clockLaw ℤ)) S' mS' hev' hfair' d' V' mV'
        ν' hlaw' s (Fb.compContinuous ⟨_, cG⟩)
      have lim : ∫ z, chainMean κ n (increments u') z.2
            (fun r => (Fb.compContinuous ⟨_, cG⟩)
              (z.1, fun q => (Fin.cons z.2 r : Fin (n + 1) → C(ℝ, ℝ)) q.1 q.2)) ∂ν' =
          ∫ q, Fl (J₀ q) ∂R := by
        set Mf : (Fin d' → ℝ) × C(ℝ, ℝ) → ℝ := fun z => chainMean κ n (increments u') z.2
          (fun r => (Fb.compContinuous ⟨_, cG⟩)
            (z.1, fun q => (Fin.cons z.2 r : Fin (n + 1) → C(ℝ, ℝ)) q.1 q.2)) with hMf
        have mG : Measurable fun q : ((Fin d' → ℝ) × C(ℝ, ℝ)) × (Fin n → C(ℝ, ℝ)) =>
            (Fb.compContinuous ⟨_, cG⟩)
              (q.1.1, fun a => (Fin.cons q.1.2 q.2 : Fin (n + 1) → C(ℝ, ℝ)) a.1 a.2) :=
          (Fb.compContinuous ⟨_, cG⟩).continuous.measurable.comp
            (measurable_fst.fst.prodMk (measurable_pi_iff.2 fun a =>
              (continuous_eval_const (F := C(ℝ, ℝ)) (a.2 : ℝ)).measurable.comp
                ((measurable_pi_apply a.1).comp ((measurable_cons n).comp
                  (measurable_fst.snd.prodMk measurable_snd)))))
        have sm : StronglyMeasurable Mf :=
          stronglyMeasurable_chainMean κ n (increments u') mk'
            (A := (Fin d' → ℝ) × C(ℝ, ℝ)) Prod.snd measurable_snd _ mG
        have bM : ∀ z, ‖Mf z‖ ≤ ‖Fl 0‖ + C := by
          intro z
          rw [Real.norm_eq_abs]
          refine abs_chainMean_le κ n _ mk' _ _ fun r => ?_
          rw [← Real.norm_eq_abs]
          exact bFl _
        have iM : Integrable (fun q => Mf (Φ q)) Q :=
          Integrable.of_bound (sm.comp_measurable mΦ).aestronglyMeasurable _
            (ae_of_all _ fun q => bM _)
        have iR : Integrable (fun q => Fl (J₀ q)) R :=
          Integrable.of_bound (hK.continuous.measurable.comp mJ₀).aestronglyMeasurable _
            (ae_of_all _ fun q => bFl _)
        change ∫ z, Mf z ∂ν' = _
        rw [hν', integral_map mΦ.aemeasurable sm.aestronglyMeasurable, hQ,
          Measure.integral_compProd (hQ ▸ iM), hR, Measure.integral_compProd (hR ▸ iR)]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        have mF : Measurable fun r : Fin (n + 1) → C(ℝ, ℝ) => Fl (J₀ (z, r)) :=
          hK.continuous.measurable.comp (mJ₀.comp (measurable_const.prodMk measurable_id))
        change ∫ g, Mf (Φ (z, g)) ∂(κ (u 0) z.2) =
          ∫ r, Fl (J₀ (z, r)) ∂(chainKernel κ (n + 1) (increments u) z.2)
        rw [integral_chainKernel κ (n + 1) (increments u) mk z.2 _ mF
          (M := ‖Fl 0‖ + C) (fun r => by rw [← Real.norm_eq_abs]; exact bFl _)]
        have i0 : increments u 0 = u 0 := by simp [increments]
        change _ = ∫ g, chainMean κ n (Fin.tail (increments u)) g
          (fun r => Fl (J₀ (z, Fin.cons g r))) ∂(κ (increments u 0) z.2)
        rw [i0, tail_increments]
        refine integral_congr_ae (ae_of_all _ fun g => ?_)
        change chainMean κ n (increments u') g _ = chainMean κ n (increments u') g _
        congr 1
        funext r
        change Fl (_, _) = Fl (_, _)
        refine congrArg Fl (Prod.ext (funext fun i => ?_) (funext fun q => ?_))
        · exact comb_l _ _ i
        · obtain ⟨j, x⟩ := q
          induction j using Fin.cases with
          | zero =>
            simp only [Fin.cases_zero, Fin.cons_zero]
            exact comb_r _ _ x
          | succ i =>
            simp only [Fin.cases_succ, Fin.cons_succ]
            rfl
      rw [lim] at nx
      refine tendsto_of_close hK err0 ((eventually_ge_atTop 0).mono fun T hT => ?_) nx
      -- the Markov property
      set W : (A × Marks ℤ) × Marks ℤ → (Fin (n + 1) × s → ℝ) := fun w q =>
        Fin.cases (motive := fun _ => ℝ) (-prof T (S' T w.1) q.2)
          (fun i => -scaledHeight (exclusion p) (drift p) T w.2 (S' T w.1).1 (S' T w.1).2
            (u' i) q.2) q.1 with hW
      have mW : Measurable W := by
        refine measurable_pi_iff.2 fun q => ?_
        obtain ⟨j, x⟩ := q
        induction j using Fin.cases with
        | zero =>
          simp only [hW, Fin.cases_zero]
          exact (continuous_eval_const (F := C(ℝ, ℝ)) (x : ℝ)).measurable.comp
            (mneg.comp ((measurable_prof T).comp ((mS' T).comp measurable_fst)))
        | succ i =>
          simp only [hW, Fin.cases_succ]
          exact ((measurable_scaledHeight p _ _ _ _).comp
            (((mS' T).comp measurable_fst).prodMk measurable_snd)).neg
      set G2 : (A × Marks ℤ) × Marks ℤ → ℝ := fun w =>
        (Fb.compContinuous ⟨_, cG⟩) (V' T w.1, W w) with hG2
      have mG2 : Measurable G2 :=
        (Fb.compContinuous ⟨_, cG⟩).continuous.measurable.comp
          (((mV' T).comp measurable_fst).prodMk mW)
      -- the same with the error of the shift
      set shift : (Fin (n + 1) × s → ℝ) → (Fin (n + 1) × s → ℝ) := fun y q => y q + err T
        with hshift
      set G3 : (A × Marks ℤ) × Marks ℤ → ℝ := fun w =>
        (Fb.compContinuous ⟨_, cG⟩) (V' T w.1, shift (W w)) with hG3
      have mG3 : Measurable G3 :=
        (Fb.compContinuous ⟨_, cG⟩).continuous.measurable.comp
          (((mV' T).comp measurable_fst).prodMk
            (measurable_pi_iff.2 fun q => ((measurable_pi_apply q).comp mW).add_const _))
      have markov : ∫ w, Fl (J T w) ∂(μ.prod (clockLaw ℤ)) =
          ∫ w, G3 w ∂((μ.prod (clockLaw ℤ)).prod (clockLaw ℤ)) := by
        have iL : Integrable (fun w => Fl (J T w)) (μ.prod (clockLaw ℤ)) :=
          Integrable.of_bound (hK.continuous.measurable.comp (mJ T)).aestronglyMeasurable _
            (ae_of_all _ fun w => bFl _)
        have i3 : Integrable G3 ((μ.prod (clockLaw ℤ)).prod (clockLaw ℤ)) :=
          Integrable.of_bound mG3.aestronglyMeasurable _ (ae_of_all _ fun w => bFl _)
        rw [integral_prod _ iL, integral_prod _ i3, integral_prod _ i3.integral_prod_left]
        refine integral_congr_ae (ae_of_all _ fun α => ?_)
        set η := (S T α).1 with hη
        set a := (S T α).2 with ha
        set s0 : ℝ := u 0 * T / drift p with hs
        have s00 : 0 ≤ s0 := div_nonneg (mul_nonneg (u0 0).le hT) hd.le
        set v : Fin n → ℝ := fun j => u' j * T / drift p with hv
        have v0 : ∀ j, 0 ≤ v j := fun j => div_nonneg (mul_nonneg (u0' j).le hT) hd.le
        have sv : ∀ j, s0 + v j = u j.succ * T / drift p := by
          intro j
          simp only [hs, hv, hu']
          ring
        set o : Config × ℤ → (Fin n → Config × ℤ) → (Fin (n + 1) × s → ℝ) := fun S₀ Tt q =>
          Fin.cases (motive := fun _ => ℝ)
            (-rescale T (u 0 * T / 2) (heightOf S₀.1 (a + 2 * S₀.2)) q.2)
            (fun j => -rescale T (u j.succ * T / 2)
              (heightOf (Tt j).1 (a + 2 * (Tt j).2)) q.2) q.1 with ho
        have mo : Measurable fun q : (Config × ℤ) × (Fin n → Config × ℤ) => o q.1 q.2 := by
          refine measurable_pi_iff.2 fun q => ?_
          obtain ⟨j, x⟩ := q
          induction j using Fin.cases with
          | zero =>
            simp only [ho, Fin.cases_zero]
            exact ((measurable_rescale_state T _ _ (x : ℝ)).comp measurable_fst).neg
          | succ j =>
            simp only [ho, Fin.cases_succ]
            exact ((measurable_rescale_state T _ _ (x : ℝ)).comp
              ((measurable_pi_apply j).comp measurable_snd)).neg
        have cFo : Continuous fun y : Fin (n + 1) × s → ℝ =>
            (V T α, fun q : Fin (n + 1 + 1) × s => Fin.cases (motive := fun _ => ℝ)
              (-prof T (S T α) q.2) (fun i => y (i, q.2)) q.1) := by
          refine continuous_const.prodMk (continuous_pi fun q => ?_)
          obtain ⟨j, x⟩ := q
          induction j using Fin.cases with
          | zero =>
            simp only [Fin.cases_zero]
            exact continuous_const
          | succ i =>
            simp only [Fin.cases_succ]
            exact continuous_apply _
        set Fo : (Fin (n + 1) × s → ℝ) →ᵇ ℝ := Fb.compContinuous ⟨_, cFo⟩ with hFo
        set Cb : ℝ := ‖Fo‖ with hCb
        have bd : ∀ y, 0 ≤ Fo y + Cb ∧ Fo y + Cb ≤ 2 * Cb := by
          intro y
          have h := Fo.norm_coe_le_norm y
          rw [Real.norm_eq_abs] at h
          obtain ⟨h1, h2⟩ := abs_le.1 h
          exact ⟨by linarith, by linarith⟩
        set L : ℝ := (∑ x : s, |2 * (x : ℝ) * (T / 2) ^ (2 / 3 : ℝ)|) + 2 with hL
        have hL' : ∀ x : s, |2 * (x : ℝ) * (T / 2) ^ (2 / 3 : ℝ)| + 2 ≤ L := fun x =>
          add_le_add (Finset.single_le_sum (f := fun x : s => |2 * (x : ℝ) *
            (T / 2) ^ (2 / 3 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)) le_rfl
        have key := lintegral_state_add_local (ι := Fin n) supp s00 v0 η (L := L)
          (M := ENNReal.ofReal (2 * Cb)) ENNReal.ofReal_ne_top
          (fun S₀ Tt => ENNReal.ofReal (Fo (o S₀ Tt) + Cb))
          (ENNReal.measurable_ofReal.comp ((Fo.continuous.measurable.comp mo).add_const Cb))
          (fun S₀ Tt => ENNReal.ofReal_le_ofReal (bd _).2)
          (fun S₀ S₁ Tt Tt' h1 h2 => by
            have e : o S₀ Tt = o S₁ Tt' := by
              funext q
              obtain ⟨j, x⟩ := q
              induction j using Fin.cases with
              | zero =>
                simp only [ho, Fin.cases_zero]
                rw [h1.2, rescale_congr h1.1 _ (hL' x)]
              | succ j =>
                simp only [ho, Fin.cases_succ]
                rw [(h2 j).2, rescale_congr (h2 j).1 _ (hL' x)]
            rw [e])
        set obs : Marks ℤ → (Fin (n + 1) × s → ℝ) := fun ω q =>
          -scaledHeight (exclusion p) (drift p) T ω η a (u q.1) q.2 with hobs
        have mobs : Measurable obs := measurable_pi_iff.2 fun q =>
          ((measurable_scaledHeight p _ _ _ _).comp
            (measurable_const.prodMk measurable_id :
              Measurable fun ω : Marks ℤ => ((η, a), ω))).neg
        have left : ∀ ω : Marks ℤ,
            o (full p s0 ω η) (fun j => full p (s0 + v j) ω η) = obs ω := by
          intro ω
          funext q
          obtain ⟨j, x⟩ := q
          induction j using Fin.cases with
          | zero =>
            simp only [ho, Fin.cases_zero, hobs]
            rfl
          | succ j =>
            simp only [ho, Fin.cases_succ, hobs, sv]
            rfl
        have right : ∀ w : Marks ℤ × Marks ℤ,
            o (full p s0 w.1 η) (fun j => shiftFlux (full p s0 w.1 η).2
              (full p (v j) w.2 (full p s0 w.1 η).1)) = shift (W ((α, w.1), w.2)) := by
          intro w
          funext q
          obtain ⟨j, x⟩ := q
          induction j using Fin.cases with
          | zero =>
            simp only [ho, hshift, hW, Fin.cases_zero]
            have h := restart_eq T (α, w.1) x
            rw [h]
            unfold scaledHeight
            simp only [full, ← hs, ← hη, ← ha]
            ring
          | succ j =>
            simp only [ho, hshift, hW, Fin.cases_succ]
            unfold scaledHeight
            simp only [hS', restart, herr, ← hs, shiftFlux, ← hη, ← ha]
            have e1 : a + 2 * (full p s0 w.1 η).2 - 2 * ⌊u 0 * T / 4⌋ +
                  2 * (state (exclusion p) w.2 (u' j * T / drift p) (full p s0 w.1 η).1).2 =
                (a + 2 * ((full p s0 w.1 η).2 +
                  (full p (v j) w.2 (full p s0 w.1 η).1).2)) - 2 * ⌊u 0 * T / 4⌋ := by
              simp only [full, hv]
              ring
            rw [e1, rescale_shift T (u' j * T / 2) (u j.succ * T / 2)]
            have e2 : u j.succ * T / 2 - u' j * T / 2 = u 0 * T / 2 := by
              simp only [hu']
              ring
            rw [e2]
            simp only [full, hv]
            ring
        simp only [left] at key
        have mr : Measurable fun w : Marks ℤ × Marks ℤ => shift (W ((α, w.1), w.2)) :=
          measurable_pi_iff.2 fun q => ((measurable_pi_apply q).comp (mW.comp
            ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))).add_const _
        have mg : Measurable fun w : Marks ℤ × Marks ℤ =>
            ENNReal.ofReal (Fo (shift (W ((α, w.1), w.2))) + Cb) :=
          ENNReal.measurable_ofReal.comp ((Fo.continuous.measurable.comp mr).add_const Cb)
        have key' : ∫⁻ ω, ENNReal.ofReal (Fo (obs ω) + Cb) ∂(clockLaw ℤ) =
            ∫⁻ w, ENNReal.ofReal (Fo (shift (W ((α, w.1), w.2))) + Cb)
              ∂((clockLaw ℤ).prod (clockLaw ℤ)) := by
          rw [lintegral_prod _ mg.aemeasurable, key]
          refine lintegral_congr fun ω => lintegral_congr fun ω' => ?_
          rw [right (ω, ω')]
        have conv : ∀ {B : Type} [MeasurableSpace B] (ρ : Measure B) [IsProbabilityMeasure ρ]
            (Y : B → (Fin (n + 1) × s → ℝ)), Measurable Y →
            ∫⁻ b, ENNReal.ofReal (Fo (Y b) + Cb) ∂ρ =
                ENNReal.ofReal ((∫ b, Fo (Y b) ∂ρ) + Cb) ∧
              0 ≤ (∫ b, Fo (Y b) ∂ρ) + Cb := by
          intro B _ ρ _ Y mY
          have i : Integrable (fun b => Fo (Y b)) ρ :=
            Integrable.of_bound (Fo.continuous.comp_aestronglyMeasurable mY.aestronglyMeasurable)
              ‖Fo‖ (ae_of_all _ fun b => Fo.norm_coe_le_norm _)
          have e : ∫ b, (Fo (Y b) + Cb) ∂ρ = (∫ b, Fo (Y b) ∂ρ) + Cb := by
            rw [integral_add i (integrable_const Cb)]
            simp
          have i' : Integrable (fun b => Fo (Y b) + Cb) ρ := i.add (integrable_const Cb)
          refine ⟨?_, ?_⟩
          · rw [← e, ofReal_integral_eq_lintegral_ofReal i' (ae_of_all _ fun b => (bd _).1)]
          · rw [← e]
            exact integral_nonneg fun b => (bd _).1
        have c1 := conv (clockLaw ℤ) obs mobs
        have c2 := conv ((clockLaw ℤ).prod (clockLaw ℤ)) _ mr
        rw [c1.1, c2.1, ENNReal.ofReal_eq_ofReal_iff c1.2 c2.2] at key'
        have fin : ∫ ω, Fo (obs ω) ∂(clockLaw ℤ) =
            ∫ w, Fo (shift (W ((α, w.1), w.2))) ∂((clockLaw ℤ).prod (clockLaw ℤ)) :=
          add_right_cancel key'
        have iw : Integrable (fun w : Marks ℤ × Marks ℤ => Fo (shift (W ((α, w.1), w.2))))
            ((clockLaw ℤ).prod (clockLaw ℤ)) :=
          Integrable.of_bound (Fo.continuous.comp_aestronglyMeasurable mr.aestronglyMeasurable)
            ‖Fo‖ (ae_of_all _ fun w => Fo.norm_coe_le_norm _)
        rw [integral_prod _ iw] at fin
        have eL : ∀ ω : Marks ℤ, Fl (J T (α, ω)) = Fo (obs ω) := by
          intro ω
          rfl
        have eR : ∀ ω ω' : Marks ℤ, G3 ((α, ω), ω') = Fo (shift (W ((α, ω), ω'))) := by
          intro ω ω'
          change Fl (_, _) = Fl (_, _)
          refine congrArg Fl (Prod.ext (funext fun i => ?_) (funext fun q => ?_))
          · exact comb_l _ _ i
          · obtain ⟨j, x⟩ := q
            induction j using Fin.cases with
            | zero =>
              simp only [Fin.cases_zero]
              exact comb_r _ _ x
            | succ i =>
              simp only [Fin.cases_succ]
              rfl
        simp only [eL, eR]
        exact fin
      have i2 : Integrable G2 ((μ.prod (clockLaw ℤ)).prod (clockLaw ℤ)) :=
        Integrable.of_bound mG2.aestronglyMeasurable _ (ae_of_all _ fun w => bFl _)
      have i3 : Integrable G3 ((μ.prod (clockLaw ℤ)).prod (clockLaw ℤ)) :=
        Integrable.of_bound mG3.aestronglyMeasurable _ (ae_of_all _ fun w => bFl _)
      change |(∫ w, Fl (J T w) ∂(μ.prod (clockLaw ℤ))) -
        ∫ w, G2 w ∂((μ.prod (clockLaw ℤ)).prod (clockLaw ℤ))| ≤ (K : ℝ) * |err T|
      rw [markov, ← integral_sub i3 i2, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := (K : ℝ) * |err T|)
        (ae_of_all _ fun w => ?_)).trans (by simp)
      change ‖Fl (_, _) - Fl (_, _)‖ ≤ _
      rw [← dist_eq_norm]
      refine (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
      rw [Prod.dist_eq, dist_self]
      refine max_le (abs_nonneg _) ((dist_pi_le_iff (abs_nonneg _)).2 fun q => ?_)
      obtain ⟨j, x⟩ := q
      induction j using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero, dist_self]
        exact abs_nonneg _
      | succ i =>
        simp only [Fin.cases_succ, hshift, Real.dist_eq, add_sub_cancel_left]
        exact le_rfl
    have bFn : ∀ r, |F r| ≤ ‖F‖ := fun r => by
      rw [← Real.norm_eq_abs]
      exact F.norm_coe_le_norm _
    have e : ∫ z, chainMean κ (n + 1) (increments u) z.2
          (fun r => F (z.1, fun q => (Fin.cons z.2 r : Fin (n + 1 + 1) → C(ℝ, ℝ)) q.1 q.2)) ∂ν =
        ∫ q, F (J₀ q) ∂R := by
      have iR : Integrable (fun q => F (J₀ q)) R :=
        Integrable.of_bound (F.continuous.measurable.comp mJ₀).aestronglyMeasurable ‖F‖
          (ae_of_all _ fun q => F.norm_coe_le_norm _)
      rw [hR, Measure.integral_compProd (hR ▸ iR)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      exact (integral_chainKernel κ (n + 1) (increments u) mk z.2 (fun r => F (J₀ (z, r)))
        (F.continuous.measurable.comp (mJ₀.comp (measurable_const.prodMk measurable_id)))
        (M := ‖F‖) (fun r => bFn _)).symm
    rw [e]
    exact law F

/-- **The equilibrium limit from one time at fixed starts**, for positive drift. -/
theorem equilibriumLimit_of_oneTime (H : EveryStartN p 1) (hp : 0 < drift p) :
    EquilibriumLimit (exclusion p) (drift p) := by
  intro κ hκ β hβ n t ht0 htm
  have := isProbabilityMeasure_fairLaw
  have := isProbabilityMeasure_clockLaw ℤ
  have := hβ.1
  have supp : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [drift, h, Finset.sum_empty] at hp
    exact lt_irrefl 0 hp
  have hd : ∀ i : Fin n, IsMarkovKernel (κ (increments t i)) := by
    intro i
    refine (hκ _ ?_).markov
    unfold increments
    rcases i with ⟨i, hi⟩
    rcases i with _ | i
    · simpa using ht0 ⟨0, hi⟩
    · have e : (⟨i + 1, hi⟩ : Fin n).castSucc =
          (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n).succ := rfl
      rw [e, Fin.cons_succ]
      exact sub_pos.2 (htm (Fin.mk_lt_mk.2 (Nat.lt_succ_self i)))
  have := isMarkovKernel_chainKernel κ n (increments t) hd
  set Q : Measure (C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ))) :=
    β.compProd (chainKernel κ n (increments t)) with hQ
  set Z₀ : C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ)) → Fin (n + 1) → C(ℝ, ℝ) := fun q => Fin.cons q.1 q.2
    with hZ₀
  have mZ : Measurable Z₀ := measurable_cons n
  have limit : ∀ G : (Fin (n + 1) → C(ℝ, ℝ)) → ℝ, Measurable G → ∀ M : ℝ, (∀ r, |G r| ≤ M) →
      ∫ q, G (Z₀ q) ∂Q = ∫ h, pathMeanFrom κ t h G ∂β := by
    intro G mG M bG
    have i : Integrable (fun q => G (Z₀ q)) Q :=
      Integrable.of_bound (mG.comp mZ).aestronglyMeasurable M (ae_of_all _ fun q => bG _)
    rw [hQ, Measure.integral_compProd (hQ ▸ i)]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    exact integral_chainKernel κ n (increments t) hd h (fun r => G (Fin.cons h r))
      (mG.comp (mZ.comp (measurable_const.prodMk measurable_id))) (fun r => bG _)
  -- the fair start
  obtain ⟨Ω, _, P, B, _, hB⟩ := exists_standardBM
  have bβ : β = (P.prod P).map (brownPath hB) :=
    IsBrownianLaw.unique hβ (isBrownianLaw_brownPath hB)
  set S : ℝ → Config → Config × ℤ := fun _ η => (η, 0) with hS
  have mS : ∀ T, Measurable (S T) := fun _ => measurable_id.prodMk measurable_const
  have mneg : Measurable fun f : C(ℝ, ℝ) => -f := continuous_neg.measurable
  have mX : ∀ T, Measurable fun η => -prof T (S T η) := fun T =>
    mneg.comp ((measurable_prof T).comp (mS T))
  set V : ℝ → Config → (Fin 0 → ℝ) := fun _ _ => Fin.elim0 with hV
  set ν : Measure ((Fin 0 → ℝ) × C(ℝ, ℝ)) := β.map (fun g => (Fin.elim0, g)) with hν
  have me0 : Measurable fun g : C(ℝ, ℝ) => ((Fin.elim0 : Fin 0 → ℝ), g) :=
    measurable_const.prodMk measurable_id
  have : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff me0.aemeasurable).2 inferInstance
  have start : ∀ G : (Fin 0 → ℝ) × C(ℝ, ℝ) →ᵇ ℝ,
      Tendsto (fun T => ∫ η, G (V T η, -prof T (S T η)) ∂fairLaw) atTop
        (𝓝 (∫ z, G z ∂ν)) := by
    intro G
    have lim : ∫ z, G z ∂ν = ∫ ω, G (Fin.elim0, brownPath hB ω) ∂(P.prod P) := by
      rw [hν, integral_map me0.aemeasurable G.continuous.aestronglyMeasurable, bβ,
        integral_map (measurable_brownPath hB).aemeasurable]
      exact (G.continuous.measurable.comp me0).aestronglyMeasurable
    rw [lim]
    refine tendsto_pair (P := fairLaw) (P' := P.prod P) (Y := V)
      (X := fun T η => -prof T (S T η)) (Y₀ := fun _ => Fin.elim0) (X₀ := brownPath hB)
      (fun _ => measurable_const) mX measurable_const (measurable_brownPath hB) ?_ ?_ G
    swap
    · intro K η ε hη hε
      obtain ⟨δ, δ0, h⟩ := tight_of_fair (P := fairLaw) (l := atTop)
        (Y := fun (_ : ℝ) (η : Config) => η) (fun _ => measurable_id)
        (Eventually.of_forall fun _ => Measure.map_id) (T := fun T => T) tendsto_id
        (fun _ _ => 0) (fun _ => 0) K hη hε
      refine ⟨δ, δ0, h.mono fun T hT => le_trans
        (measureReal_mono ?_ (measure_ne_top _ _)) hT⟩
      rintro ω ⟨_, x, hx, y, hy, hxy, hb⟩
      refine ⟨x, hx, y, hy, hxy, ?_⟩
      change η < |-(prof T (S T ω) x) - -(prof T (S T ω) y)| at hb
      rw [neg_sub_neg, abs_sub_comm] at hb
      exact hb
    intro s G'
    have cm : Continuous fun f : ℝ →ᵇ ℝ =>
        ((Fin.elim0 : Fin 0 → ℝ), fun x : s => -((1 + |(x : ℝ)|) * f x)) :=
      continuous_const.prodMk (continuous_pi fun x =>
        (continuous_const.mul (continuous_eval_const (F := ℝ →ᵇ ℝ) (x : ℝ))).neg)
    set G1 : (ℝ →ᵇ ℝ) →ᵇ ℝ := G'.compContinuous ⟨_, cm⟩ with hG1
    set C : ℝ := ‖G'‖ with hC
    have nn : ∀ f, 0 ≤ G1 f + C := by
      intro f
      have h := G'.norm_coe_le_norm
        ((Fin.elim0 : Fin 0 → ℝ), fun x : s => -((1 + |(x : ℝ)|) * f x))
      rw [Real.norm_eq_abs] at h
      have := (abs_le.1 h).1
      change 0 ≤ G' ((Fin.elim0 : Fin 0 → ℝ), fun x : s => -((1 + |(x : ℝ)|) * f x)) + C
      linarith
    have cΦ : Continuous fun f => (G1 f + C).toNNReal :=
      continuous_real_toNNReal.comp (G1.continuous.add continuous_const)
    set Φ : (ℝ →ᵇ ℝ) →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfBound ⟨_, cΦ⟩ (2 * C)
      (fun f g => by
        change dist (G1 f + C).toNNReal (G1 g + C).toNNReal ≤ 2 * C
        rw [NNReal.dist_eq, Real.coe_toNNReal _ (nn f), Real.coe_toNNReal _ (nn g)]
        have a : ∀ f, |G1 f| ≤ C := fun f => by
          rw [← Real.norm_eq_abs]
          exact G'.norm_coe_le_norm _
        obtain ⟨a1, a2⟩ := abs_le.1 (a f)
        obtain ⟨b1, b2⟩ := abs_le.1 (a g)
        exact abs_le.2 ⟨by linarith, by linarith⟩) with hΦ
    have law := tendsto_startW_fair hB Φ
    have path := isRandomPath_twoSided hB (√2)
    have fl := fluct_twoSided hB (√2)
    have hC0 : (0 : ℝ) ≤ 272 * (√2) ^ 4 * (gaussFour + 3) := by
      have : 0 ≤ gaussFour := integral_nonneg fun x => by positivity
      positivity
    have mW : AEStronglyMeasurable (fun ω => wdiv (twoSided (√2) B ω)) (P.prod P) :=
      aestronglyMeasurable_wdiv path hC0 fl
    have shiftC : ∀ {D : Type} [MeasurableSpace D] (ρ : Measure D) [IsProbabilityMeasure ρ]
        (W : D → (ℝ →ᵇ ℝ)), AEStronglyMeasurable (fun b => G1 (W b)) ρ →
        ∫⁻ b, (Φ (W b) : ℝ≥0∞) ∂ρ = ENNReal.ofReal ((∫ b, G1 (W b) ∂ρ) + C) ∧
          0 ≤ (∫ b, G1 (W b) ∂ρ) + C := by
      intro D _ ρ _ W mW
      have i : Integrable (fun b => G1 (W b)) ρ :=
        Integrable.of_bound mW ‖G1‖ (ae_of_all _ fun b => G1.norm_coe_le_norm _)
      have e : ∫ b, (G1 (W b) + C) ∂ρ = (∫ b, G1 (W b) ∂ρ) + C := by
        rw [integral_add i (integrable_const C)]
        simp
      have i' : Integrable (fun b => G1 (W b) + C) ρ := i.add (integrable_const C)
      refine ⟨?_, ?_⟩
      · rw [← e, ofReal_integral_eq_lintegral_ofReal i' (ae_of_all _ fun b => nn _)]
        rfl
      · rw [← e]
        exact integral_nonneg fun b => nn _
    have me : MeasurableEmbedding fun η : Config => (η, (0 : ℤ)) :=
      measurableEmbedding_prod_mk_right 0
    have val : ∀ T η, G1 (startW T (η, 0)) =
        G' (Fin.elim0, fun x : s => (-prof T (S T η)) x) := by
      intro T η
      change G' (_, _) = G' (_, _)
      refine congrArg G' (Prod.ext rfl (funext fun x => ?_))
      have w : (0 : ℝ) < 1 + |(x : ℝ)| := by positivity
      change -((1 + |(x : ℝ)|) * startW T (η, 0) x) = -(rescale T 0 (heightOf η 0) x)
      rw [startW_apply, mul_div_cancel₀ _ w.ne']
    have m1 : ∀ T, AEStronglyMeasurable (fun η => G1 (startW T (η, 0))) fairLaw := by
      intro T
      simp only [val]
      exact (G'.continuous.measurable.comp (measurable_const.prodMk (measurable_pi_iff.2
        fun x : s => (continuous_eval_const (F := C(ℝ, ℝ)) (x : ℝ)).measurable.comp
          (mX T)))).aestronglyMeasurable
    have m2 : AEStronglyMeasurable (fun ω => G1 (wdiv (twoSided (√2) B ω))) (P.prod P) :=
      G1.continuous.comp_aestronglyMeasurable mW
    have c2 := shiftC (P.prod P) _ m2
    have c1 : ∀ T, _ := fun T => shiftC fairLaw (fun η => startW T (η, 0)) (m1 T)
    have law' : Tendsto (fun T => ENNReal.ofReal
        ((∫ η, G1 (startW T (η, 0)) ∂fairLaw) + C)) atTop
        (𝓝 (ENNReal.ofReal ((∫ ω, G1 (wdiv (twoSided (√2) B ω)) ∂(P.prod P)) + C))) := by
      rw [← c2.1]
      refine law.congr fun T => ?_
      rw [me.lintegral_map]
      exact (c1 T).1
    have r := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp law'
    have r' : Tendsto (fun T => (∫ η, G1 (startW T (η, 0)) ∂fairLaw) + C) atTop
        (𝓝 ((∫ ω, G1 (wdiv (twoSided (√2) B ω)) ∂(P.prod P)) + C)) := by
      rw [← ENNReal.toReal_ofReal c2.2]
      refine r.congr fun T => ?_
      exact ENNReal.toReal_ofReal (c1 T).2
    have r'' := r'.sub_const C
    simp only [add_sub_cancel_right] at r''
    have lim2 : ∫ ω, G1 (wdiv (twoSided (√2) B ω)) ∂(P.prod P) =
        ∫ ω, G' (Fin.elim0, fun x : s => (brownPath hB ω) x) ∂(P.prod P) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_wdiv_apply path hC0 fl] with ω hω
      change G' (_, _) = G' (_, _)
      refine congrArg G' (Prod.ext rfl (funext fun x => ?_))
      have w : (0 : ℝ) < 1 + |(x : ℝ)| := by positivity
      change -((1 + |(x : ℝ)|) * wdiv (twoSided (√2) B ω) x) = -twoSided (√2) B ω x
      rw [hω x, mul_div_cancel₀ _ w.ne']
    rw [lim2] at r''
    exact r''.congr fun T => integral_congr_ae (ae_of_all _ fun η => val T η)
  -- values at finitely many points
  have fdd : ∀ s : Finset ℝ, ∀ G : (Fin (n + 1) × s → ℝ) →ᵇ ℝ,
      Tendsto (fun T => ∫ ω, G (fun q => heightVector (exclusion p) (drift p) T t ω q.1 q.2)
        ∂(fairLaw.prod (clockLaw ℤ))) atTop (𝓝 (∫ ω, G (fun q => Z₀ ω q.1 q.2) ∂Q)) := by
    intro s G
    have conv := tendsto_heights_of_oneTime hp H κ hκ n t ht0 htm Config fairLaw S mS
      (fun _ _ => Even.zero) (fun _ _ => (Measure.map_id : fairLaw.map id = fairLaw)) 0 V (fun _ => measurable_const) ν start s
      (G.compContinuous ⟨Prod.snd, continuous_snd⟩)
    set G' : (Fin (n + 1) → C(ℝ, ℝ)) → ℝ := fun r => G (fun q => r q.1 q.2) with hG'
    have mG' : Measurable G' := G.continuous.measurable.comp (measurable_pi_iff.2 fun q =>
      (continuous_eval_const (q.2 : ℝ)).measurable.comp (measurable_pi_apply q.1))
    have lim : ∫ z, chainMean κ n (increments t) z.2
          (fun r => (G.compContinuous ⟨Prod.snd, continuous_snd⟩)
            (z.1, fun q => (Fin.cons z.2 r : Fin (n + 1) → C(ℝ, ℝ)) q.1 q.2)) ∂ν =
        ∫ q, G (fun q' => Z₀ q q'.1 q'.2) ∂Q := by
      rw [show (∫ q, G (fun q' => Z₀ q q'.1 q'.2) ∂Q) = ∫ q, G' (Z₀ q) ∂Q from rfl,
        limit G' mG' ‖G‖ (fun r => by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm _),
        hν, integral_map me0.aemeasurable]
      · rfl
      · have mF : Measurable fun q : ((Fin 0 → ℝ) × C(ℝ, ℝ)) × (Fin n → C(ℝ, ℝ)) =>
            G' (Fin.cons q.1.2 q.2) :=
          mG'.comp (mZ.comp (measurable_fst.snd.prodMk measurable_snd))
        exact (stronglyMeasurable_chainMean κ n (increments t) hd
          (A := (Fin 0 → ℝ) × C(ℝ, ℝ)) Prod.snd measurable_snd _ mF).aestronglyMeasurable
    rw [lim] at conv
    refine conv.congr fun T => ?_
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_wait_pos] with ω hω
    change G _ = G _
    congr 1
    funext q
    obtain ⟨m, x⟩ := q
    induction m using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero]
      change -(rescale T 0 (heightOf ω.1 0) x) =
        -scaledHeight (exclusion p) (drift p) T ω.2 ω.1 0 0 x
      unfold scaledHeight
      simp only [zero_mul, zero_div, state_zero supp hω]
      simp
    | succ i =>
      simp only [Fin.cases_succ]
      rfl
  have main : ∀ F : (Fin (n + 1) → C(ℝ, ℝ)) →ᵇ ℝ,
      Tendsto (fun T => ∫ ω, F (heightVector (exclusion p) (drift p) T t ω)
        ∂(fairLaw.prod (clockLaw ℤ))) atTop (𝓝 (∫ h, pathMeanFrom κ t h F ∂β)) := by
    intro F
    have conv := equilibrium_of_fdd (P' := Q) (exclusion p) (measurable_rate_exclusion p) hp t
      (fun i => (ht0 i).le) (fun s hs => Bridge.map_state_fairLaw supp hs) Z₀
      (fun k x => (continuous_eval_const x).measurable.comp ((measurable_pi_apply k).comp mZ))
      fdd F
    rwa [limit F F.continuous.measurable ‖F‖
      (fun r => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _)] at conv
  refine ⟨main, fun ρ _ hne F => ?_⟩
  set ρ₀ : (Fin (n + 1) → C(ℝ, ℝ)) →ᵇ ℝ := ρ.compContinuous ⟨fun v => v 0, continuous_apply 0⟩
    with hρ₀
  have num := main (ρ₀ * F)
  have den := main ρ₀
  have e1 : ∀ h, pathMeanFrom κ t h (⇑(ρ₀ * F)) = ρ h * pathMeanFrom κ t h F := by
    intro h
    unfold pathMeanFrom
    rw [← chainMean_const_mul]
    rfl
  have e2 : ∀ h, pathMeanFrom κ t h ρ₀ = ρ h := by
    intro h
    exact chainMean_const κ (ρ h) n (increments t) hd h
  simp only [e1] at num
  simp only [e2] at den
  exact num.div den hne

/-- **The equilibrium statement** from one time of TASEP from fixed starts. -/
theorem equilibriumStatement_of_oneTime (K : KPZExists)
    (H : EveryStartN (Finsupp.single 1 1) 1) : ExclusionEquilibriumStatement := by
  have d : drift (Finsupp.single 1 1) = 1 := by
    rw [drift, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton]
    simp
  have h := equilibriumLimit_of_oneTime H (d ▸ one_pos)
  rw [d] at h
  exact Bridge.equilibriumStatement_of_tasep K h

end FiniteRangeExclusion.Donsker
