/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Donsker.Start
public import FiniteRangeExclusion.Donsker.FunctionalLimit

/-!
# Random starts that converge uniformly on compact sets

`randomStart_compact`: let the rescaled height of a random start, independent of the clocks,
converge in law in `C(ℝ, ℝ)` (uniform convergence on compact sets) and have a tight linear bound.
Then the heights at finitely many later times, jointly with finitely many values of the start,
converge. This follows from the convergence from fixed starts. The start may carry a memory of
finitely many real numbers, which converge jointly with it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace FiniteRangeExclusion.Donsker

open FiniteRangeExclusion

/-- The rescaled height of a start. -/
noncomputable def prof (T : ℝ) (s : Config × ℤ) : C(ℝ, ℝ) :=
  ⟨rescale T 0 (heightOf s.1 s.2), continuous_rescale _ _ _⟩

theorem measurable_prof (T : ℝ) : Measurable (prof T) := by
  refine ContinuousMap.measurable_iff_eval.2 fun X => ?_
  change Measurable fun s : Config × ℤ => rescale T 0 (heightOf s.1 s.2) X
  unfold rescale interp
  have mh : ∀ x : ℤ, Measurable fun s : Config × ℤ => (heightOf s.1 s.2 x : ℝ) := by
    intro x
    simp only [heightOf_cast]
    have mstep : ∀ z : ℤ, Measurable fun s : Config × ℤ => (stepOf (s.1 z) : ℝ) := fun z =>
      (measurable_of_finite (fun b : Bool => (stepOf b : ℝ))).comp
        ((measurable_pi_apply z).comp measurable_fst)
    refine ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp measurable_snd).add ?_
    unfold walk
    split
    · exact Finset.measurable_fun_sum _ fun z _ => mstep z
    · exact (Finset.measurable_fun_sum _ fun z _ => mstep z).neg
  exact (((mh _).add (((mh _).sub (mh _)).const_mul _)).sub_const _).const_mul _

/-- The functions with `|f x| ≤ M (1 + |x|)`. -/
def bounded (M : ℝ) : Set C(ℝ, ℝ) := {f | ∀ X, |f X| ≤ M * (1 + |X|)}

theorem isClosed_bounded (M : ℝ) : IsClosed (bounded M) := by
  have e : bounded M = ⋂ X : ℝ, {f : C(ℝ, ℝ) | |f X| ≤ M * (1 + |X|)} := by
    ext f
    simp [bounded]
  rw [e]
  exact isClosed_iInter fun X =>
    isClosed_le (continuous_eval_const (F := C(ℝ, ℝ)) X).abs continuous_const

/-- `f` cut off at `± M (1 + |x|)`. -/
noncomputable def clip (M : ℝ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun x => max (-(M * (1 + |x|))) (min (f x) (M * (1 + |x|))), by
    have := f.continuous
    fun_prop⟩

theorem continuous_clip (M : ℝ) : Continuous (clip M) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun q : C(ℝ, ℝ) × ℝ =>
    max (-(M * (1 + |q.2|))) (min (q.1 q.2) (M * (1 + |q.2|)))
  have c : Continuous fun q : C(ℝ, ℝ) × ℝ => M * (1 + |q.2|) :=
    continuous_const.mul (continuous_const.add continuous_snd.abs)
  exact c.neg.max (continuous_eval.min c)

theorem clip_mem {M : ℝ} (hM : 0 ≤ M) (f : C(ℝ, ℝ)) : clip M f ∈ bounded M := by
  intro X
  have w : 0 ≤ M * (1 + |X|) := mul_nonneg hM (by positivity)
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clip_eq {M : ℝ} {f : C(ℝ, ℝ)} (h : f ∈ bounded M) : clip M f = f := by
  ext X
  obtain ⟨h1, h2⟩ := abs_le.1 (h X)
  change max (-(M * (1 + |X|))) (min (f X) (M * (1 + |X|))) = f X
  rw [min_eq_left h2, max_eq_right h1]

set_option maxHeartbeats 1600000 in
/-- **Random starts, uniformly on compact sets.** -/
theorem randomStart_compact {p : ℤ →₀ ℝ≥0} {m : ℕ} (H : EveryStartN p m)
    {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (S : ℝ → A → Config × ℤ) (mS : ∀ T, Measurable (S T))
    (hev : ∀ T, ∀ α, Even (S T α).2) {d : ℕ} (V : ℝ → A → (Fin d → ℝ))
    (mV : ∀ T, Measurable (V T))
    (ν : Measure ((Fin d → ℝ) × C(ℝ, ℝ))) [IsProbabilityMeasure ν]
    (hlaw : ∀ F : (Fin d → ℝ) × C(ℝ, ℝ) →ᵇ ℝ,
      Tendsto (fun T => ∫ α, F (V T α, -prof T (S T α)) ∂μ) atTop (𝓝 (∫ z, F z ∂ν)))
    (hlin : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ᶠ T in atTop,
      μ.real {α | prof T (S T α) ∉ bounded M} ≤ ε)
    (κ : ℝ → Kernel C(ℝ, ℝ) C(ℝ, ℝ)) (hκ : ∀ t > 0, IsKPZKernel t (κ t)) (n k : ℕ)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i) (htm : StrictMono t) (τ : Fin n → Fin m)
    (X : Fin n → ℝ) (y : Fin k → ℝ)
    (F : ((Fin d → ℝ) × ((Fin n → ℝ) × (Fin k → ℝ))) →ᵇ ℝ) :
    Tendsto (fun T => ∫ w, F (V T w.1, (fun i =>
        - scaledHeight (exclusion p) (drift p) T w.2 (S T w.1).1 (S T w.1).2 (t (τ i)) (X i),
        fun j => -prof T (S T w.1) (y j))) ∂(μ.prod (clockLaw ℤ)))
      atTop (𝓝 (∫ z, chainMean κ m (increments t) z.2
        (fun r => F (z.1, (fun i => r (τ i) (X i), fun j => z.2 (y j)))) ∂ν)) := by
  have := isProbabilityMeasure_clockLaw ℤ
  have hd : ∀ i : Fin m, IsMarkovKernel (κ (increments t i)) := by
    intro i
    refine (hκ _ ?_).markov
    unfold increments
    rcases i with ⟨i, hi⟩
    rcases i with _ | i
    · simpa using ht0 ⟨0, hi⟩
    · have e : (⟨i + 1, hi⟩ : Fin m).castSucc =
          (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin m).succ := rfl
      rw [e, Fin.cons_succ]
      exact sub_pos.2 (htm (Fin.mk_lt_mk.2 (Nat.lt_succ_self i)))
  set ev : C(ℝ, ℝ) → (Fin k → ℝ) := fun x j => x (y j) with hev'
  have cev : Continuous ev := continuous_pi fun j => continuous_eval_const (F := C(ℝ, ℝ)) (y j)
  set π : (Fin m → C(ℝ, ℝ)) → (Fin n → ℝ) := fun r i => r (τ i) (X i) with hπ
  have mπ : Measurable π := measurable_pi_iff.2 fun i =>
    (continuous_eval_const (X i)).measurable.comp (measurable_pi_apply _)
  set g₀ : (Fin d → ℝ) × C(ℝ, ℝ) → ℝ := fun z =>
    chainMean κ m (increments t) z.2 (fun r => F (z.1, (π r, ev z.2))) with hg₀
  have g₀b : ∀ z, |g₀ z| ≤ ‖F‖ := by
    intro z
    refine abs_chainMean_le κ m _ hd _ _ fun r => ?_
    rw [← Real.norm_eq_abs]
    exact F.norm_coe_le_norm _
  have sg₀ : StronglyMeasurable g₀ := by
    have mF : Measurable fun q : ((Fin d → ℝ) × C(ℝ, ℝ)) × (Fin m → C(ℝ, ℝ)) =>
        F (q.1.1, (π q.2, ev q.1.2)) :=
      F.continuous.measurable.comp (measurable_fst.fst.prodMk ((mπ.comp measurable_snd).prodMk
        (cev.measurable.comp measurable_fst.snd)))
    exact stronglyMeasurable_chainMean κ m (increments t) hd
      (A := (Fin d → ℝ) × C(ℝ, ℝ)) Prod.snd measurable_snd _ mF
  -- the conditional expectations given the start
  set obs : ℝ → (Config × ℤ) × Marks ℤ → (Fin n → ℝ) := fun T q i =>
    -scaledHeight (exclusion p) (drift p) T q.2 q.1.1 q.1.2 (t (τ i)) (X i) with hobs
  have mobs : ∀ T, Measurable (obs T) := fun T =>
    measurable_pi_iff.2 fun i => (measurable_scaledHeight p _ _ _ _).neg
  set Φ : ℝ → ((Fin d → ℝ) × (Config × ℤ)) × Marks ℤ → ℝ := fun T q =>
    F (q.1.1, (obs T (q.1.2, q.2), ev (-prof T q.1.2))) with hΦ
  have mneg : Measurable fun x : C(ℝ, ℝ) => -x := continuous_neg.measurable
  have mΦ : ∀ T, Measurable (Φ T) := fun T =>
    F.continuous.measurable.comp (measurable_fst.fst.prodMk
      (((mobs T).comp (measurable_fst.snd.prodMk measurable_snd)).prodMk
        (cev.measurable.comp (mneg.comp ((measurable_prof T).comp measurable_fst.snd)))))
  set gT : ℝ → (Fin d → ℝ) × (Config × ℤ) → ℝ := fun T s =>
    ∫ ω, Φ T (s, ω) ∂(clockLaw ℤ) with hgT
  have mgT : ∀ T, StronglyMeasurable (gT T) := fun T =>
    (mΦ T).stronglyMeasurable.integral_prod_right'
  have gTb : ∀ T s, |gT T s| ≤ ‖F‖ := by
    intro T s
    have := norm_integral_le_of_norm_le_const (μ := clockLaw ℤ) (C := ‖F‖)
      (f := fun ω => Φ T (s, ω)) (ae_of_all _ fun ω => F.norm_coe_le_norm _)
    simpa using this
  -- the approximating configurations of a start `x`
  have approx : ∀ M : ℝ, 0 ≤ M → ∀ x ∈ bounded M,
      ∃ (η : ℝ → Config) (a : ℝ → ℤ), (∀ T, Even (a T)) ∧
        (∀ᶠ T in atTop, prof T (η T, a T) ∈ bounded (M + 3)) ∧
        (∀ K : ℝ, TendstoUniformlyOn
          (fun T => rescale T 0 (heightOf (η T) (a T))) (-x : C(ℝ, ℝ)) atTop (Icc (-K) K)) ∧
        Tendsto (fun T => -prof T (η T, a T)) atTop (𝓝 x) := by
    intro M hM x hx
    obtain ⟨η, a, he, hb, hc⟩ := exists_approx_config (h₀ := fun y => -x y)
      x.continuous.neg hM (fun y => by rw [abs_neg]; exact hx y)
    refine ⟨η, a, he, hb, hc, ?_⟩
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    have sub : K ⊆ Icc (-R) R := by
      intro z hz
      have := hR hz
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      exact abs_le.1 this
    rw [Metric.tendstoUniformlyOn_iff]
    intro e epos
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hc R) e epos] with T hT z hz
    have h := hT z (sub hz)
    change dist (x z) (-(rescale T 0 (heightOf (η T) (a T)) z)) < e
    rw [Real.dist_eq] at h ⊢
    rw [abs_sub_comm] at h ⊢
    rw [show -(rescale T 0 (heightOf (η T) (a T)) z) - x z =
      -(rescale T 0 (heightOf (η T) (a T)) z - -x z) by ring, abs_neg]
    exact h
  -- continuous convergence of the conditional expectations
  have cc : ∀ M : ℝ, 0 ≤ M → ∀ x ∈ bounded M, ∀ (v : Fin d → ℝ) (vs : ℕ → Fin d → ℝ),
      Tendsto vs atTop (𝓝 v) → ∀ (Ts : ℕ → ℝ) (ss : ℕ → Config × ℤ),
      Tendsto Ts atTop atTop → (∀ j, Even (ss j).2) →
      (∀ j, prof (Ts j) (ss j) ∈ bounded (M + 3)) →
      Tendsto (fun j => -prof (Ts j) (ss j)) atTop (𝓝 x) →
      ∃ ms : ℕ → ℕ, Tendsto ms atTop atTop ∧
        Tendsto (fun j => gT (Ts (ms j)) (vs (ms j), ss (ms j))) atTop (𝓝 (g₀ (v, x))) := by
    intro M hM x hx v vs hv Ts ss hTs hss hbd hconv
    have next : ∀ j, ∃ k, j < k ∧ Ts j + 1 ≤ Ts k := fun j =>
      ((eventually_gt_atTop j).and (hTs.eventually_ge_atTop (Ts j + 1))).exists
    choose nx hnx using next
    set ms : ℕ → ℕ := fun j => Nat.rec 0 (fun _ i => nx i) j with hms
    have step : ∀ j, Ts (ms j) + 1 ≤ Ts (ms (j + 1)) := fun j => (hnx (ms j)).2
    have msmono : StrictMono ms := strictMono_nat_of_lt_succ fun j => (hnx (ms j)).1
    have mono : StrictMono fun j => Ts (ms j) := strictMono_nat_of_lt_succ fun j =>
      lt_of_lt_of_le (lt_add_one _) (step j)
    refine ⟨ms, msmono.tendsto_atTop, ?_⟩
    have Tsinf : Tendsto (fun j => Ts (ms j)) atTop atTop := hTs.comp msmono.tendsto_atTop
    obtain ⟨η, a, aeven, abound, aconv, -⟩ := approx M hM x hx
    classical
    have dec : ∀ T : ℝ, Decidable (∃ j, Ts (ms j) = T) := fun _ => Classical.propDecidable _
    set s' : ℝ → Config × ℤ := fun T : ℝ =>
      if h : ∃ j, Ts (ms j) = T then ss (ms h.choose) else (η T, a T) with hs'
    have s'T : ∀ j, s' (Ts (ms j)) = ss (ms j) := by
      intro j
      have h : ∃ i, Ts (ms i) = Ts (ms j) := ⟨j, rfl⟩
      simp only [hs', dif_pos h]
      rw [mono.injective h.choose_spec]
    have s'cases : ∀ T, (∃ j, Ts (ms j) = T ∧ s' T = ss (ms j)) ∨ s' T = (η T, a T) := by
      intro T
      rcases em (∃ j, Ts (ms j) = T) with h | h
      · exact Or.inl ⟨h.choose, h.choose_spec, dif_pos h⟩
      · exact Or.inr (dif_neg h)
    have late : ∀ N : ℕ, ∀ᶠ T in atTop, ∀ j, Ts (ms j) = T → N ≤ j := by
      intro N
      filter_upwards [eventually_gt_atTop (Ts (ms N))] with T hT j hj
      exact (mono.lt_iff_lt.1 (hj ▸ hT)).le
    have conv := fun Fo : (Fin n → ℝ) →ᵇ ℝ => H (fun T => (s' T).1) (fun T => (s' T).2)
      (fun T => by
        rcases s'cases T with ⟨j, -, h⟩ | h
        · rw [h]
          exact hss _
        · rw [h]
          exact aeven T) (M + 3) (by
        filter_upwards [abound] with T hT z
        rcases s'cases T with ⟨j, hj, h⟩ | h
        · rw [h, ← hj]
          exact hbd (ms j) z
        · rw [h]
          exact hT z) (-x : C(ℝ, ℝ)) (fun R => by
        rw [Metric.tendstoUniformlyOn_iff]
        intro e epos
        have u := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
          (hconv.comp msmono.tendsto_atTop)) (Icc (-R) R) isCompact_Icc
        obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 u e epos)
        filter_upwards [Metric.tendstoUniformlyOn_iff.1 (aconv R) e epos, late N]
          with T hT hl z hz
        rcases s'cases T with ⟨j, hj, h⟩ | h
        swap
        · rw [h]
          exact hT z hz
        have h1 := hN j (hl j hj) z hz
        change dist (x z) (-(rescale (Ts (ms j)) 0
          (heightOf (ss (ms j)).1 (ss (ms j)).2) z)) < e at h1
        rw [h, ← hj]
        change dist (-x z) (rescale (Ts (ms j)) 0
          (heightOf (ss (ms j)).1 (ss (ms j)).2) z) < e
        rw [← dist_neg_neg, neg_neg]
        exact h1) κ hκ n t ht0 htm τ X Fo
    have neg : -(-x : C(ℝ, ℝ)) = x := neg_neg x
    have := isMarkovKernel_chainKernel κ m (increments t) hd
    have conv : ∀ Fo : (Fin n → ℝ) →ᵇ ℝ, Tendsto (fun T => ∫ ω, Fo (fun i =>
        - scaledHeight (exclusion p) (drift p) T ω (s' T).1 (s' T).2 (t (τ i)) (X i))
          ∂(clockLaw ℤ)) atTop
        (𝓝 (pathMeanFrom κ t (-(-x : C(ℝ, ℝ))) (fun r => Fo (fun i => r (τ i).succ (X i))))) :=
      conv
    have lim : g₀ (v, x) =
        ∫ r, F (v, (π r, ev x)) ∂(chainKernel κ m (increments t) x) :=
      (integral_chainKernel κ m (increments t) hd _ (fun r => F (v, (π r, ev x)))
        (F.continuous.measurable.comp (measurable_const.prodMk (mπ.prodMk measurable_const)))
        (fun r => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _)).symm
    rw [lim]
    have evW : Tendsto (fun j => ev (-prof (Ts (ms j)) (ss (ms j)))) atTop (𝓝 (ev x)) :=
      (cev.tendsto x).comp (hconv.comp msmono.tendsto_atTop)
    refine tendsto_integral_of_continuous_convergence (l := atTop) (E := Fin n → ℝ)
      (U := fun _ : ℕ => Marks ℤ) (μ := fun _ => clockLaw ℤ)
      (φ := fun j ω => obs (Ts (ms j)) (ss (ms j), ω))
      (g := fun j ω => Φ (Ts (ms j)) ((vs (ms j), ss (ms j)), ω))
      (g₀ := fun o => F (v, (o, ev x))) (M := ‖F‖) (Z₀ := π)
      (P' := chainKernel κ m (increments t) x)
      (fun j ω => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _)
      (fun j => ((mΦ _).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (fun Ψ => ?_) (fun o ε' hε' => ?_) mπ.aestronglyMeasurable
      (F.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_const.prodMk
        (mπ.aestronglyMeasurable.prodMk aestronglyMeasurable_const)))
      (fun o => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _)
    · -- the observables converge in law
      set Ψr : (Fin n → ℝ) →ᵇ ℝ := Ψ.comp _ (NNReal.isometry_coe.lipschitz) with hΨr
      have cv : Tendsto (fun j => ∫ ω, Ψr (obs (Ts (ms j)) (ss (ms j), ω)) ∂(clockLaw ℤ)) atTop
          (𝓝 (pathMeanFrom κ t (-(-x : C(ℝ, ℝ))) (fun r => Ψr fun i => r (τ i).succ (X i)))) := by
        refine ((conv Ψr).comp Tsinf).congr fun j => ?_
        simp only [Function.comp_apply, hobs, s'T j]
      have e1 : ∫ r, Ψr (π r) ∂(chainKernel κ m (increments t) x) =
          pathMeanFrom κ t (-(-x : C(ℝ, ℝ))) (fun r => Ψr fun i => r (τ i).succ (X i)) := by
        rw [neg, integral_chainKernel κ m (increments t) hd _ (fun r => Ψr (π r))
          (Ψr.continuous.measurable.comp mπ) (M := ‖Ψr‖)
          (fun r => by rw [← Real.norm_eq_abs]; exact Ψr.norm_coe_le_norm _)]
        unfold pathMeanFrom
        simp only [Fin.cons_succ, hπ]
      rw [← e1] at cv
      have lint : ∀ {B : Type} [MeasurableSpace B] (ρ : Measure B) [IsProbabilityMeasure ρ]
          (Z : B → (Fin n → ℝ)), Measurable Z →
          ∫⁻ b, (Ψ (Z b) : ℝ≥0∞) ∂ρ = ENNReal.ofReal (∫ b, Ψr (Z b) ∂ρ) := by
        intro B _ ρ _ Z mZ
        have i : Integrable (fun b => Ψr (Z b)) ρ :=
          Integrable.of_bound (Ψr.continuous.comp_aestronglyMeasurable
            mZ.aestronglyMeasurable) ‖Ψr‖ (ae_of_all _ fun b => Ψr.norm_coe_le_norm _)
        rw [ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun b => (Ψ (Z b)).coe_nonneg)]
        refine lintegral_congr fun b => ?_
        change (Ψ (Z b) : ℝ≥0∞) = ENNReal.ofReal ((Ψ (Z b) : ℝ≥0) : ℝ)
        rw [ENNReal.ofReal_coe_nnreal]
      rw [lint _ π mπ]
      refine (ENNReal.tendsto_ofReal cv).congr fun j => ?_
      exact (lint (clockLaw ℤ) _
        ((mobs _).comp (measurable_const.prodMk measurable_id))).symm
    · -- continuous convergence of the test function
      have cF : ContinuousAt (fun q : (Fin d → ℝ) × ((Fin n → ℝ) × (Fin k → ℝ)) => F q)
          (v, (o, ev x)) := F.continuous.continuousAt
      obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.1 cF ε' hε'
      refine ⟨δ, δ0, ?_⟩
      filter_upwards [Metric.tendsto_nhds.1 evW δ δ0,
        Metric.tendsto_nhds.1 (hv.comp msmono.tendsto_atTop) δ δ0] with j hj hj' ω hω
      have := hδ (x := (vs (ms j),
          (obs (Ts (ms j)) (ss (ms j), ω), ev (-prof (Ts (ms j)) (ss (ms j))))))
        (by
          rw [Prod.dist_eq, Prod.dist_eq]
          exact max_lt hj' (max_lt hω hj))
      rw [Real.dist_eq] at this
      exact this.le
  letI : MetricSpace C(ℝ, ℝ) := compactMetric
  -- a time and a configuration close to `x` with a close conditional expectation
  have near : ∀ M : ℝ, 0 ≤ M → ∀ x ∈ bounded M, ∀ (v : Fin d → ℝ) (b e : ℝ), 0 < e →
      ∃ (T : ℝ) (s : Config × ℤ), b ≤ T ∧ Even s.2 ∧ prof T s ∈ bounded (M + 3) ∧
        dist (-prof T s) x < e ∧ |gT T (v, s) - g₀ (v, x)| < e := by
    intro M hM x hx v b e epos
    obtain ⟨η, a, aeven, abound, -, aconv⟩ := approx M hM x hx
    obtain ⟨N, hN⟩ := eventually_atTop.1 abound
    set Ts : ℕ → ℝ := fun j => N + j with hTs
    have Tsinf : Tendsto Ts atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have bd : ∀ j, prof (Ts j) (η (Ts j), a (Ts j)) ∈ bounded (M + 3) := fun j =>
      hN _ (le_add_of_nonneg_right j.cast_nonneg)
    obtain ⟨ms, msinf, h⟩ := cc M hM x hx v (fun _ => v) tendsto_const_nhds Ts
      (fun j => (η (Ts j), a (Ts j))) Tsinf (fun j => aeven _) bd (aconv.comp Tsinf)
    have hms : ∀ᶠ j in atTop, b ≤ Ts (ms j) ∧
        dist (-prof (Ts (ms j)) (η (Ts (ms j)), a (Ts (ms j)))) x < e :=
      ((Tsinf.comp msinf).eventually_ge_atTop b).and
        (Metric.tendsto_nhds.1 ((aconv.comp Tsinf).comp msinf) e epos)
    obtain ⟨j, h1, h2⟩ := (hms.and (Metric.tendsto_nhds.1 h e epos)).exists
    rw [Real.dist_eq] at h2
    exact ⟨Ts (ms j), _, h1.1, aeven _, bd _, h1.2, h2⟩
  set cl : ℝ → (Fin d → ℝ) × C(ℝ, ℝ) → (Fin d → ℝ) × C(ℝ, ℝ) := fun M z =>
    (z.1, clip M z.2) with hcl
  have ccl : ∀ M, Continuous (cl M) := fun M =>
    continuous_fst.prodMk ((continuous_clip M).comp continuous_snd)
  -- the limit is continuous on the functions with a linear bound
  have cg : ∀ M : ℝ, 0 ≤ M → Continuous fun z => g₀ (cl M z) := by
    intro M hM
    have on : ContinuousOn g₀ (univ ×ˢ bounded M) := by
      rintro ⟨v, x⟩ ⟨-, hx⟩
      rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
      intro zs hzs
      rw [tendsto_nhdsWithin_iff] at hzs
      obtain ⟨hz1, hz2⟩ := hzs
      refine tendsto_of_subseq_tendsto fun ns hns => ?_
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hns.eventually hz2)
      have pick : ∀ j : ℕ, ∃ (T : ℝ) (s : Config × ℤ), (j : ℝ) ≤ T ∧ Even s.2 ∧
          prof T s ∈ bounded (M + 3) ∧ dist (-prof T s) (zs (ns (N + j))).2 < 1 / (j + 1) ∧
          |gT T ((zs (ns (N + j))).1, s) - g₀ (zs (ns (N + j)))| < 1 / (j + 1) := fun j =>
        near M hM _ (hN _ (Nat.le_add_right _ _)).2 _ j _ (by positivity)
      choose Ts ss h1 h2 h3 h4 h5 using pick
      have Tsinf : Tendsto Ts atTop atTop :=
        tendsto_atTop_mono h1 tendsto_natCast_atTop_atTop
      have sub : Tendsto (fun j => zs (ns (N + j))) atTop (𝓝 (v, x)) := by
        have : Tendsto (fun j => ns (N + j)) atTop atTop :=
          hns.comp (tendsto_add_atTop_nat N |>.congr fun j => add_comm _ _)
        exact hz1.comp this
      have conv : Tendsto (fun j => -prof (Ts j) (ss j)) atTop (𝓝 x) := by
        rw [tendsto_iff_dist_tendsto_zero]
        have u : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1) + dist (zs (ns (N + j))).2 x) atTop
            (𝓝 (0 + 0)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.add
            (tendsto_iff_dist_tendsto_zero.1 sub.snd_nhds)
        rw [add_zero] at u
        exact squeeze_zero (fun _ => dist_nonneg)
          (fun j => (dist_triangle _ _ _).trans (add_le_add (h4 j).le le_rfl)) u
      obtain ⟨ms, msinf, h⟩ := cc M hM x hx v (fun j => (zs (ns (N + j))).1) sub.fst_nhds
        Ts ss Tsinf h2 h3 conv
      refine ⟨fun j => N + ms j, ?_⟩
      have u : Tendsto (fun j => 1 / ((ms j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp msinf
      have d' : Tendsto (fun j => g₀ (zs (ns (N + ms j))) -
          gT (Ts (ms j)) ((zs (ns (N + ms j))).1, ss (ms j))) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun j => ?_) u
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact (h5 (ms j)).le
      have := d'.add h
      rw [zero_add] at this
      exact this.congr fun j => sub_add_cancel _ _
    exact on.comp_continuous (ccl M) fun z => ⟨mem_univ _, clip_mem hM _⟩
  -- the probability that the start leaves the linear bound
  rw [Metric.tendsto_nhds]
  intro ε hε
  set e : ℝ := ε / (8 * (‖F‖ + 1)) with he
  have epos : 0 < e := by positivity
  obtain ⟨M₀, hM₀⟩ := hlin e epos
  set M : ℝ := max M₀ 0 with hM
  have M0 : 0 ≤ M := le_max_right _ _
  have sub : bounded M₀ ⊆ bounded M := fun f hf X =>
    (hf X).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have bad : ∀ᶠ T in atTop, μ.real {α | prof T (S T α) ∉ bounded M} ≤ e := by
    filter_upwards [hM₀] with T hT
    have le : {α | prof T (S T α) ∉ bounded M} ⊆ {α | prof T (S T α) ∉ bounded M₀} :=
      fun α (h : prof T (S T α) ∉ bounded M) (c : prof T (S T α) ∈ bounded M₀) => h (sub c)
    exact (measureReal_mono le (measure_ne_top _ _)).trans hT
  -- the same for the limit
  have negb : ∀ f : C(ℝ, ℝ), f ∈ bounded M → -f ∈ bounded M := fun f hf X => by
    rw [ContinuousMap.neg_apply, abs_neg]
    exact hf X
  have negb' : ∀ f : C(ℝ, ℝ), -f ∈ bounded M ↔ f ∈ bounded M := fun f =>
    ⟨fun h => by simpa using negb _ h, negb f⟩
  have mY : ∀ T, Measurable fun α => (V T α, -prof T (S T α)) := fun T =>
    (mV T).prodMk (mneg.comp ((measurable_prof T).comp (mS T)))
  have cb : IsClosed {z : (Fin d → ℝ) × C(ℝ, ℝ) | z.2 ∈ bounded M} :=
    (isClosed_bounded M).preimage continuous_snd
  have nbad : ν.real {z | z.2 ∈ bounded M}ᶜ ≤ e := by
    let μs : ℝ → ProbabilityMeasure ((Fin d → ℝ) × C(ℝ, ℝ)) := fun T =>
      ⟨μ.map (fun α => (V T α, -prof T (S T α))),
        (Measure.isProbabilityMeasure_map_iff (mY T).aemeasurable).2 inferInstance⟩
    let ν' : ProbabilityMeasure ((Fin d → ℝ) × C(ℝ, ℝ)) := ⟨ν, inferInstance⟩
    have weak : Tendsto μs atTop (𝓝 ν') := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      refine (hlaw f).congr fun T => ?_
      exact (integral_map (mY T).aemeasurable f.continuous.aestronglyMeasurable).symm
    have port := ProbabilityMeasure.le_liminf_measure_open_of_tendsto weak cb.isOpen_compl
    have le : liminf (fun T => (μs T : Measure ((Fin d → ℝ) × C(ℝ, ℝ)))
        {z | z.2 ∈ bounded M}ᶜ) atTop ≤ ENNReal.ofReal e := by
      refine liminf_le_of_frequently_le' (Eventually.frequently (bad.mono fun T hT => ?_))
      change μ.map (fun α => (V T α, -prof T (S T α))) {z | z.2 ∈ bounded M}ᶜ ≤ _
      rw [Measure.map_apply (mY T) cb.measurableSet.compl]
      have es : (fun α => (V T α, -prof T (S T α))) ⁻¹' {z | z.2 ∈ bounded M}ᶜ =
          {α | prof T (S T α) ∉ bounded M} := by
        ext α
        exact not_congr (negb' _)
      rw [es, ← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hT
    exact ENNReal.toReal_le_of_le_ofReal epos.le (port.trans le)
  classical
  set good : ℝ → Set A := fun T => {α | prof T (S T α) ∈ bounded M} with hgood
  have mgood : ∀ T, MeasurableSet (good T) := fun T =>
    (isClosed_bounded M).measurableSet.preimage ((measurable_prof T).comp (mS T))
  set φ : ℝ → A → (Fin d → ℝ) × C(ℝ, ℝ) := fun T α =>
    (V T α, clip M (-prof T (S T α))) with hφ
  set g : ℝ → A → ℝ := fun T α =>
    if α ∈ good T then gT T (V T α, S T α) else g₀ (φ T α) with hg
  have mφ : ∀ T, Measurable (φ T) := fun T =>
    (mV T).prodMk ((continuous_clip M).measurable.comp
      (mneg.comp ((measurable_prof T).comp (mS T))))
  have mg : ∀ T, AEStronglyMeasurable (g T) μ := fun T =>
    (Measurable.ite (mgood T) ((mgT T).measurable.comp ((mV T).prodMk (mS T)))
      (sg₀.measurable.comp (mφ T))).aestronglyMeasurable
  have gb : ∀ T α, |g T α| ≤ ‖F‖ := by
    intro T α
    simp only [hg]
    split
    · exact gTb _ _
    · exact g₀b _
  have main : Tendsto (fun T => ∫ α, g T α ∂μ) atTop (𝓝 (∫ z, g₀ (cl M z) ∂ν)) := by
    have idem : ∀ z, cl M (cl M z) = cl M z := fun z =>
      Prod.ext rfl (clip_eq (clip_mem M0 _))
    have e0 : (∫ z, g₀ (cl M z) ∂ν) = ∫ z, g₀ (cl M (cl M z)) ∂ν := by
      simp only [idem]
    rw [e0]
    refine tendsto_integral_of_continuous_convergence (E := (Fin d → ℝ) × C(ℝ, ℝ))
      (μ := fun _ : ℝ => μ) (φ := φ) (g := g) (g₀ := fun z => g₀ (cl M z)) (M := ‖F‖)
      (Z₀ := cl M) (P' := ν) gb mg (fun Ψ => ?_) (fun z ε' hε' => ?_)
      (ccl M).aestronglyMeasurable
      ((cg M M0).comp (ccl M)).aestronglyMeasurable (fun z => g₀b _)
    · set Ψr : (Fin d → ℝ) × C(ℝ, ℝ) →ᵇ ℝ :=
        (Ψ.comp _ (NNReal.isometry_coe.lipschitz)).compContinuous ⟨cl M, ccl M⟩ with hΨr
      have lint : ∀ {B : Type} [MeasurableSpace B] (ρ : Measure B) [IsProbabilityMeasure ρ]
          (Z : B → (Fin d → ℝ) × C(ℝ, ℝ)), Measurable Z →
          ∫⁻ b, (Ψ (cl M (Z b)) : ℝ≥0∞) ∂ρ = ENNReal.ofReal (∫ b, Ψr (Z b) ∂ρ) := by
        intro B _ ρ _ Z mZ
        have i : Integrable (fun b => Ψr (Z b)) ρ :=
          Integrable.of_bound (Ψr.continuous.measurable.comp mZ).aestronglyMeasurable ‖Ψr‖
            (ae_of_all _ fun b => Ψr.norm_coe_le_norm _)
        rw [ofReal_integral_eq_lintegral_ofReal i
          (ae_of_all _ fun b => (Ψ (cl M (Z b))).coe_nonneg)]
        refine lintegral_congr fun b => ?_
        change (Ψ (cl M (Z b)) : ℝ≥0∞) = ENNReal.ofReal ((Ψ (cl M (Z b)) : ℝ≥0) : ℝ)
        rw [ENNReal.ofReal_coe_nnreal]
      rw [lint ν (fun z => z) measurable_id]
      refine (ENNReal.tendsto_ofReal (hlaw Ψr)).congr fun T => ?_
      exact (lint μ _ (mY T)).symm
    · obtain ⟨v, x⟩ := z
      by_cases hx : x ∈ bounded M
      swap
      · obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 (isClosed_bounded M).isOpen_compl x hx
        refine ⟨δ, δ0, Eventually.of_forall fun T α h => ?_⟩
        rw [Prod.dist_eq] at h
        exact absurd (clip_mem M0 _) (hδ (lt_of_le_of_lt (le_max_right _ _) h))
      have c1 : ContinuousAt (fun y => g₀ (cl M y)) (v, x) := (cg M M0).continuousAt
      obtain ⟨δ₁, δ1, h1⟩ := Metric.continuousAt_iff.1 c1 ε' hε'
      have e1 : cl M (v, x) = (v, x) := Prod.ext rfl (clip_eq hx)
      have h2 : ∃ δ > 0, ∀ᶠ T in atTop, ∀ α ∈ good T, dist (φ T α) (v, x) < δ →
          |gT T (V T α, S T α) - g₀ (v, x)| ≤ ε' := by
        by_contra hcon
        push Not at hcon
        have pick : ∀ j : ℕ, ∃ (T : ℝ) (α : A), (j : ℝ) ≤ T ∧ α ∈ good T ∧
            dist (φ T α) (v, x) < 1 / (j + 1) ∧ ε' < |gT T (V T α, S T α) - g₀ (v, x)| := by
          intro j
          have := hcon (1 / (j + 1)) (by positivity)
          rw [frequently_atTop] at this
          obtain ⟨T, hT, α, h1, h2, h3⟩ := this j
          exact ⟨T, α, hT, h1, h2, h3⟩
        choose Ts αs h3 h4 h5 h6 using pick
        have Tsinf : Tendsto Ts atTop atTop :=
          tendsto_atTop_mono h3 tendsto_natCast_atTop_atTop
        have eqφ : ∀ j, (φ (Ts j) (αs j)).2 = -prof (Ts j) (S (Ts j) (αs j)) := fun j =>
          clip_eq (negb _ (h4 j))
        have both : Tendsto (fun j => φ (Ts j) (αs j)) atTop (𝓝 (v, x)) := by
          rw [tendsto_iff_dist_tendsto_zero]
          exact squeeze_zero (fun _ => dist_nonneg) (fun j => (h5 j).le)
            tendsto_one_div_add_atTop_nhds_zero_nat
        have conv : Tendsto (fun j => -prof (Ts j) (S (Ts j) (αs j))) atTop (𝓝 x) :=
          both.snd_nhds.congr eqφ
        have bd : ∀ j, prof (Ts j) (S (Ts j) (αs j)) ∈ bounded (M + 3) := fun j X =>
          (h4 j X).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        obtain ⟨ms, -, h⟩ := cc M M0 x hx v (fun j => V (Ts j) (αs j)) both.fst_nhds Ts
          (fun j => S (Ts j) (αs j)) Tsinf (fun j => hev _ _) bd conv
        obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.1 h ε' hε').exists
        rw [Real.dist_eq] at hj
        exact absurd (h6 (ms j)) (not_lt.2 hj.le)
      obtain ⟨δ₂, δ2, h2⟩ := h2
      refine ⟨min δ₁ δ₂, lt_min δ1 δ2, h2.mono fun T hT α hα => ?_⟩
      change |g T α - g₀ (cl M (v, x))| ≤ ε'
      simp only [hg]
      split
      · rename_i h
        rw [e1]
        exact hT α h (hα.trans_le (min_le_right _ _))
      · have := h1 (hα.trans_le (min_le_left _ _))
        rw [Real.dist_eq] at this
        have idem : cl M (φ T α) = φ T α := Prod.ext rfl (clip_eq (clip_mem M0 _))
        rw [idem] at this
        exact this.le
  -- assemble
  have split : ∀ T, ∫ w, F (V T w.1, (fun i =>
        - scaledHeight (exclusion p) (drift p) T w.2 (S T w.1).1 (S T w.1).2 (t (τ i)) (X i),
        fun j => -prof T (S T w.1) (y j))) ∂(μ.prod (clockLaw ℤ)) =
      ∫ α, gT T (V T α, S T α) ∂μ := by
    intro T
    have m' : Measurable fun w : A × Marks ℤ => ((V T w.1, S T w.1), w.2) :=
      (((mV T).comp measurable_fst).prodMk ((mS T).comp measurable_fst)).prodMk measurable_snd
    have iΦ : Integrable (fun w : A × Marks ℤ => Φ T ((V T w.1, S T w.1), w.2))
        (μ.prod (clockLaw ℤ)) :=
      Integrable.of_bound ((mΦ T).comp m').aestronglyMeasurable ‖F‖
        (ae_of_all _ fun q => F.norm_coe_le_norm _)
    change ∫ w : A × Marks ℤ, Φ T ((V T w.1, S T w.1), w.2) ∂(μ.prod (clockLaw ℤ)) = _
    rw [integral_prod _ iΦ]
  have diff : ∀ {B : Type} [MeasurableSpace B] (ρ : Measure B) [IsProbabilityMeasure ρ]
      (f h : B → ℝ), AEStronglyMeasurable f ρ → AEStronglyMeasurable h ρ →
      (∀ b, |f b| ≤ ‖F‖) → (∀ b, |h b| ≤ ‖F‖) → ∀ (s : Set B), MeasurableSet s →
      (∀ b ∉ s, f b = h b) → ρ.real s ≤ e →
      |(∫ b, f b ∂ρ) - ∫ b, h b ∂ρ| ≤ 2 * ‖F‖ * e := by
    intro B _ ρ _ f h mf mh bf bh s ms same hs
    have i1 : Integrable f ρ := Integrable.of_bound mf ‖F‖ (ae_of_all _ bf)
    have i2 : Integrable h ρ := Integrable.of_bound mh ‖F‖ (ae_of_all _ bh)
    rw [← integral_sub i1 i2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (g := s.indicator fun _ => 2 * ‖F‖)
      ((integrable_const _).indicator ms) (ae_of_all _ fun b => ?_)).trans ?_
    · by_cases hb : b ∈ s
      · rw [indicator_of_mem hb, Real.norm_eq_abs, two_mul]
        exact (abs_sub _ _).trans (add_le_add (bf b) (bh b))
      · rw [indicator_of_notMem hb, same b hb, sub_self, norm_zero]
    · rw [integral_indicator_const _ ms, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
  have small : 2 * ‖F‖ * e < ε / 3 := by
    rw [he, mul_div_assoc', div_lt_div_iff₀ (by positivity) three_pos]
    nlinarith [norm_nonneg F]
  have limd : |(∫ z, g₀ (cl M z) ∂ν) - ∫ z, g₀ z ∂ν| ≤ 2 * ‖F‖ * e :=
    diff ν _ _ (cg M M0).aestronglyMeasurable sg₀.aestronglyMeasurable (fun _ => g₀b _) g₀b
      {z | z.2 ∈ bounded M}ᶜ cb.measurableSet.compl
      (fun z hz => by
        have : cl M z = z := Prod.ext rfl (clip_eq (not_not.1 hz))
        rw [this]) nbad
  filter_upwards [bad, Metric.tendsto_nhds.1 main (ε / 3) (by positivity)] with T h1 h2
  rw [split T]
  have d1 : |(∫ α, gT T (V T α, S T α) ∂μ) - ∫ α, g T α ∂μ| ≤ 2 * ‖F‖ * e :=
    diff μ _ _ ((mgT T).comp_measurable ((mV T).prodMk (mS T))).aestronglyMeasurable (mg T)
      (fun _ => gTb _ _) (gb T) (good T)ᶜ (mgood T).compl
      (fun α hα => by
        have : α ∈ good T := not_not.1 hα
        simp only [hg, if_pos this]) h1
  change dist (∫ α, gT T (V T α, S T α) ∂μ) (∫ z, g₀ z ∂ν) < ε
  rw [Real.dist_eq] at h2 ⊢
  have t1 := abs_sub_le (∫ α, gT T (V T α, S T α) ∂μ) (∫ α, g T α ∂μ) (∫ z, g₀ z ∂ν)
  have t2 := abs_sub_le (∫ α, g T α ∂μ) (∫ z, g₀ (cl M z) ∂ν) (∫ z, g₀ z ∂ν)
  linarith

end FiniteRangeExclusion.Donsker
