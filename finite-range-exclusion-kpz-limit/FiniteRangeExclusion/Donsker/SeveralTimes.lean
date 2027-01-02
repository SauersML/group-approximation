/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Donsker.Markov
public import FiniteRangeExclusion.Donsker.CompactStart

/-!
# Several times from one time

`everyStartAt_of_one_time`: suppose that from every converging sequence of fixed starts the heights
at finitely many points at one time converge (`EveryStartN p 1`), and that they are tight
(`TightAt p`). Then the heights at finitely many times converge to the Markov chain of the
kernels. The state at the first time is a random start for the later times, by the Markov
property.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace FiniteRangeExclusion.Donsker

open FiniteRangeExclusion FiniteRangeExclusion.Bridge

variable {p : ℤ →₀ ℝ≥0}

/-- The state at the time `t` as a start for the later times: the height at `0` is moved by
`2 ⌊t T / 4⌋`, which keeps it even. -/
noncomputable def restart (p : ℤ →₀ ℝ≥0) (T t : ℝ) (ω : Marks ℤ) (η : Config) (a : ℤ) :
    Config × ℤ :=
  ((full p (t * T / drift p) ω η).1,
    a + 2 * (full p (t * T / drift p) ω η).2 - 2 * ⌊t * T / 4⌋)

/-- **Tightness at one time.** From every converging sequence of fixed starts, the rescaled height
at one time has a tight modulus of continuity on compact sets and a tight linear bound. -/
def TightAt (p : ℤ →₀ ℝ≥0) : Prop :=
  ∀ (η : ℝ → Config) (a : ℝ → ℤ), (∀ T, Even (a T)) →
    ∀ (A : ℝ), (∀ᶠ T in atTop, ∀ X,
        |rescale T 0 (heightOf (η T) (a T)) X| ≤ A * (1 + |X|)) →
    ∀ h₀ : C(ℝ, ℝ), (∀ K : ℝ, TendstoUniformlyOn
        (fun T => rescale T 0 (heightOf (η T) (a T))) h₀ atTop (Icc (-K) K)) →
    ∀ t : ℝ, 0 < t →
    (∀ K e ε : ℝ, 0 < e → 0 < ε → ∃ δ > 0, ∀ᶠ T in atTop,
        (clockLaw ℤ).real {ω | Rough (fun _ : Unit =>
          prof T (restart p T t ω (η T) (a T))) K δ e} ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ᶠ T in atTop,
        (clockLaw ℤ).real {ω | prof T (restart p T t ω (η T) (a T)) ∉ bounded M} ≤ ε)

theorem measurable_rescale_state (T c : ℝ) (a : ℤ) (X : ℝ) :
    Measurable fun S : Config × ℤ => rescale T c (heightOf S.1 (a + 2 * S.2)) X := by
  unfold rescale interp
  have mh : ∀ x : ℤ,
      Measurable fun S : Config × ℤ => (heightOf S.1 (a + 2 * S.2) x : ℝ) := by
    intro x
    simp only [heightOf_cast]
    have mstep : ∀ z : ℤ, Measurable fun S : Config × ℤ => (stepOf (S.1 z) : ℝ) := fun z =>
      (measurable_of_finite (fun b : Bool => (stepOf b : ℝ))).comp
        ((measurable_pi_apply z).comp measurable_fst)
    refine ((measurable_of_countable fun f : ℤ => ((a + 2 * f : ℤ) : ℝ)).comp
      measurable_snd).add ?_
    unfold walk
    split
    · exact Finset.measurable_fun_sum _ fun z _ => mstep z
    · exact (Finset.measurable_fun_sum _ fun z _ => mstep z).neg
  exact (((mh _).add (((mh _).sub (mh _)).const_mul _)).sub_const _).const_mul _

theorem heightOf_congr {η η' : Config} {N : ℝ} (h : ∀ y : ℤ, |(y : ℝ)| ≤ N → η y = η' y)
    (a : ℤ) {x : ℤ} (hx : |(x : ℝ)| ≤ N) : heightOf η a x = heightOf η' a x := by
  have key : ∀ u v : ℤ, -N ≤ (u : ℝ) → (v : ℝ) - 1 ≤ N → -N ≤ (v : ℝ) - 1 ∨ v ≤ u →
      (u : ℝ) ≤ N ∨ v ≤ u →
      ∑ y ∈ Finset.Ico u v, stepOf (η y) = ∑ y ∈ Finset.Ico u v, stepOf (η' y) := by
    intro u v hu hv _ _
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_Ico] at hy
    have h1 : (u : ℝ) ≤ y := by exact_mod_cast hy.1
    have h2 : (y : ℝ) ≤ v - 1 := by
      have : y ≤ v - 1 := by omega
      exact_mod_cast this
    rw [h y (abs_le.2 ⟨by linarith, by linarith⟩)]
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  have N0 : 0 ≤ N := (abs_nonneg _).trans hx
  unfold heightOf
  split
  · rename_i x0
    rcases eq_or_lt_of_le x0 with e | e
    · simp [← e]
    have e' : (1 : ℝ) ≤ x := by exact_mod_cast e
    rw [key 0 x (by simpa using N0) (by linarith) (Or.inl (by linarith))
      (Or.inl (by simpa using N0))]
  · rename_i x0
    have e : x < 0 := not_le.1 x0
    have e' : (x : ℝ) ≤ -1 := by
      have : x ≤ -1 := by omega
      exact_mod_cast this
    rw [key x 0 x1 (by simpa using by linarith) (Or.inl (by simpa using by linarith))
      (Or.inl (by linarith))]

theorem rescale_congr {η η' : Config} {T c X N : ℝ}
    (h : ∀ y : ℤ, |(y : ℝ)| ≤ N → η y = η' y) (a : ℤ)
    (hX : |2 * X * (T / 2) ^ (2 / 3 : ℝ)| + 2 ≤ N) :
    rescale T c (heightOf η a) X = rescale T c (heightOf η' a) X := by
  set z := 2 * X * (T / 2) ^ (2 / 3 : ℝ) with hz
  have f1 := Int.floor_le z
  have f2 := Int.lt_floor_add_one z
  have z1 := le_abs_self z
  have z2 := neg_abs_le z
  have e1 : heightOf η a ⌊z⌋ = heightOf η' a ⌊z⌋ :=
    heightOf_congr h a (abs_le.2 ⟨by linarith, by linarith⟩)
  have e2 : heightOf η a (⌊z⌋ + 1) = heightOf η' a (⌊z⌋ + 1) :=
    heightOf_congr h a (by
      rw [Int.cast_add, Int.cast_one]
      exact abs_le.2 ⟨by linarith, by linarith⟩)
  unfold rescale interp
  simp only [← hz, e1, e2]

theorem rescale_shift (T c c' : ℝ) (η : Config) (b k : ℤ) (X : ℝ) :
    rescale T c (heightOf η (b - 2 * k)) X =
      rescale T c' (heightOf η b) X + (T / 2) ^ (-(1 / 3 : ℝ)) * (c' - c - 2 * k) := by
  have h : (fun x => (heightOf η (b - 2 * k) x : ℝ)) =
      fun x => (heightOf η b x : ℝ) - 2 * k := by
    funext x
    rw [heightOf_cast, heightOf_cast]
    push_cast
    ring
  unfold rescale
  rw [h]
  unfold interp
  ring

/-- The error of the even shift vanishes. -/
theorem tendsto_shift_error (t : ℝ) :
    Tendsto (fun T : ℝ => (T / 2) ^ (-(1 / 3 : ℝ)) * (t * T / 2 - 2 * ⌊t * T / 4⌋))
      atTop (𝓝 0) := by
  have h : Tendsto (fun T : ℝ => 2 * (T / 2) ^ (-(1 / 3 : ℝ))) atTop (𝓝 (2 * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_id.atTop_div_const two_pos)).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have w : 0 ≤ (T / 2) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have f1 := Int.floor_le (t * T / 4)
  have f2 := Int.lt_floor_add_one (t * T / 4)
  have d : |t * T / 2 - 2 * ⌊t * T / 4⌋| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg w, mul_comm]
  exact mul_le_mul_of_nonneg_right d w

theorem isMarkovKernel_increments {κ : ℝ → Kernel C(ℝ, ℝ) C(ℝ, ℝ)}
    (hκ : ∀ t > 0, IsKPZKernel t (κ t)) {m : ℕ} {t : Fin m → ℝ} (ht0 : ∀ i, 0 < t i)
    (htm : StrictMono t) (i : Fin m) : IsMarkovKernel (κ (increments t i)) := by
  refine (hκ _ ?_).markov
  unfold increments
  rcases i with ⟨i, hi⟩
  rcases i with _ | i
  · simpa using ht0 ⟨0, hi⟩
  · have e : (⟨i + 1, hi⟩ : Fin m).castSucc =
        (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin m).succ := rfl
    rw [e, Fin.cons_succ]
    exact sub_pos.2 (htm (Fin.mk_lt_mk.2 (Nat.lt_succ_self i)))

/-- No times. -/
theorem everyStartN_zero (p : ℤ →₀ ℝ≥0) : EveryStartN p 0 := by
  intro η a _ A _ h₀ _ κ _ n t _ _ τ X F
  have := isProbabilityMeasure_clockLaw ℤ
  have e : ∀ f : Fin n → ℝ, f = fun i => (τ i).elim0 := fun f => funext fun i => (τ i).elim0
  have l : (fun T => ∫ ω, F (fun i =>
      - scaledHeight (exclusion p) (drift p) T ω (η T) (a T) (t (τ i)) (X i)) ∂(clockLaw ℤ)) =
        fun _ => F (fun i => (τ i).elim0) := by
    funext T
    rw [integral_congr_ae (ae_of_all _ fun ω => congrArg F (e _))]
    simp
  have r : pathMeanFrom κ t (-h₀) (fun r => F (fun i => r (τ i).succ (X i))) =
      F (fun i => (τ i).elim0) :=
    congrArg F (e _)
  rw [l, r]
  exact tendsto_const_nhds

theorem measurable_full_at (p : ℤ →₀ ℝ≥0) (v : ℝ) (η : Config) :
    Measurable fun ω => full p v ω η :=
  measurable_state_comp (exclusion p) (measurable_rate_exclusion p) v
    (f := fun _ : Marks ℤ => η) (g := fun ω => ω) measurable_const measurable_id

theorem measurable_restart (p : ℤ →₀ ℝ≥0) (T t : ℝ) (η : Config) (a : ℤ) :
    Measurable fun ω => restart p T t ω η a := by
  have m : Measurable fun ω => full p (t * T / drift p) ω η :=
    measurable_full_at p (t * T / drift p) η
  exact m.fst.prodMk
    ((measurable_of_countable fun f : ℤ => a + 2 * f - 2 * ⌊t * T / 4⌋).comp m.snd)

set_option maxHeartbeats 1600000 in
/-- The state at one time converges in law, as a random start. -/
theorem tendsto_restart (H : EveryStartN p 1) (Ht : TightAt p) (η : ℝ → Config) (a : ℝ → ℤ)
    (ha : ∀ T, Even (a T)) (A : ℝ) (hA : ∀ᶠ T in atTop, ∀ X,
      |rescale T 0 (heightOf (η T) (a T)) X| ≤ A * (1 + |X|)) (h₀ : C(ℝ, ℝ))
    (hh : ∀ K : ℝ, TendstoUniformlyOn (fun T => rescale T 0 (heightOf (η T) (a T))) h₀ atTop
      (Icc (-K) K))
    (κ : ℝ → Kernel C(ℝ, ℝ) C(ℝ, ℝ)) (hκ : ∀ t > 0, IsKPZKernel t (κ t)) (t0 : ℝ)
    (t00 : 0 < t0) (G : C(ℝ, ℝ) →ᵇ ℝ) :
    Tendsto (fun T => ∫ ω, G (-prof T (restart p T t0 ω (η T) (a T))) ∂(clockLaw ℤ)) atTop
      (𝓝 (∫ x, G x ∂(κ t0 (-h₀)))) := by
  have := isProbabilityMeasure_clockLaw ℤ
  have := (hκ t0 t00).markov
  set S : ℝ → Marks ℤ → Config × ℤ := fun T ω => restart p T t0 ω (η T) (a T) with hS
  have mS : ∀ T, Measurable (S T) := fun T => measurable_restart p T t0 (η T) (a T)
  set Z : ℝ → Marks ℤ → Unit → C(ℝ, ℝ) := fun T ω _ => -prof T (S T ω) with hZ
  have mZ : ∀ T (k : Unit) (x : ℝ), Measurable fun ω => Z T ω k x := fun T _ x =>
    (continuous_eval_const (F := C(ℝ, ℝ)) x).measurable.comp
      ((continuous_neg.measurable).comp ((measurable_prof T).comp (mS T)))
  set err : ℝ → ℝ := fun T =>
    (T / 2) ^ (-(1 / 3 : ℝ)) * (t0 * T / 2 - 2 * ⌊t0 * T / 4⌋) with herr
  have fdd : ∀ s : Finset ℝ, ∀ F : (Unit × s → ℝ) →ᵇ ℝ,
      Tendsto (fun T => ∫ ω, F (fun q => Z T ω q.1 q.2) ∂(clockLaw ℤ)) atTop
        (𝓝 (∫ x : C(ℝ, ℝ), F (fun q => x q.2) ∂(κ t0 (-h₀)))) := by
    intro s
    have mZv : ∀ T, Measurable fun ω => fun q : Unit × s => Z T ω q.1 q.2 := fun T =>
      measurable_pi_iff.2 fun q => mZ T q.1 q.2
    have mZ₀ : Measurable fun x : C(ℝ, ℝ) => fun q : Unit × s => x q.2 :=
      measurable_pi_iff.2 fun q => (continuous_eval_const (q.2 : ℝ)).measurable
    have law : ConvLaw atTop (fun T ω (q : Unit × s) => Z T ω q.1 q.2) (clockLaw ℤ)
        (fun (x : C(ℝ, ℝ)) (q : Unit × s) => x q.2) (κ t0 (-h₀)) := by
      refine convLaw_of_lipschitz (fun T => (mZv T).aestronglyMeasurable)
        mZ₀.aestronglyMeasurable fun Fl ⟨C, hC⟩ ⟨K, hK⟩ => ?_
      have bFl : ∀ y, ‖Fl y‖ ≤ ‖Fl 0‖ + C := by
        intro y
        have h1 := hC y 0
        rw [dist_eq_norm] at h1
        have h2 := norm_le_norm_add_norm_sub' (Fl y) (Fl 0)
        linarith
      set e := s.equivFin with he
      set X : Fin s.card → ℝ := fun i => (e.symm i : ℝ) with hX
      set V : (Fin s.card → ℝ) → (Unit × s → ℝ) := fun v q => v (e q.2) with hV
      have cV : Continuous V := continuous_pi fun q => continuous_apply _
      set Fb : (Fin s.card → ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun v => Fl (V v)) (hK.continuous.comp cV) _ (fun v => bFl _) with hFb
      set obs : ℝ → Marks ℤ → (Fin s.card → ℝ) := fun T ω i =>
        -scaledHeight (exclusion p) (drift p) T ω (η T) (a T) t0 (X i) with hobs
      have mobs : ∀ T, Measurable (obs T) := fun T => measurable_pi_iff.2 fun i =>
        ((measurable_scaledHeight p _ _ _ _).comp
          (measurable_const.prodMk measurable_id :
          Measurable fun ω : Marks ℤ => ((η T, a T), ω))).neg
      have conv : Tendsto (fun T => ∫ ω, Fb (obs T ω) ∂(clockLaw ℤ)) atTop
          (𝓝 (pathMeanFrom κ (fun _ : Fin 1 => t0) (-h₀)
            (fun r => Fb (fun i => r (Fin.succ 0) (X i))))) :=
        H η a ha A hA h₀ hh κ hκ s.card (fun _ => t0) (fun _ => t00)
          (Subsingleton.strictMono _) (fun _ => 0) X Fb
      have r : pathMeanFrom κ (fun _ : Fin 1 => t0) (-h₀)
            (fun r => Fb (fun i => r (Fin.succ 0) (X i))) =
          ∫ x, Fb (fun i => x (X i)) ∂(κ (increments (fun _ : Fin 1 => t0) 0) (-h₀)) := by
        unfold pathMeanFrom
        simp only [Fin.cons_succ]
        rfl
      have i0 : increments (fun _ : Fin 1 => t0) 0 = t0 := by simp [increments]
      have back : ∀ x : C(ℝ, ℝ), Fb (fun i => x (X i)) = Fl (fun q => x q.2) := by
        intro x
        change Fl (V fun i => x (X i)) = _
        refine congrArg Fl (funext fun q => ?_)
        simp only [hV, hX, Equiv.symm_apply_apply]
      rw [r, i0] at conv
      simp only [back] at conv
      have diff : Tendsto (fun T => (∫ ω, Fl (fun q => Z T ω q.1 q.2) ∂(clockLaw ℤ)) -
          ∫ ω, Fb (obs T ω) ∂(clockLaw ℤ)) atTop (𝓝 0) := by
        have e0 : Tendsto (fun T => (K : ℝ) * |err T|) atTop (𝓝 ((K : ℝ) * |0|)) :=
          (tendsto_shift_error t0).abs.const_mul _
        rw [abs_zero, mul_zero] at e0
        refine squeeze_zero_norm (fun T => ?_) e0
        have i1 : Integrable (fun ω => Fl (fun q => Z T ω q.1 q.2)) (clockLaw ℤ) :=
          Integrable.of_bound (hK.continuous.comp_aestronglyMeasurable
            (mZv T).aestronglyMeasurable) _ (ae_of_all _ fun ω => bFl _)
        have i2 : Integrable (fun ω => Fb (obs T ω)) (clockLaw ℤ) :=
          Integrable.of_bound (Fb.continuous.comp_aestronglyMeasurable
            (mobs T).aestronglyMeasurable) ‖Fb‖ (ae_of_all _ fun ω => Fb.norm_coe_le_norm _)
        rw [← integral_sub i1 i2]
        refine (norm_integral_le_of_norm_le_const (C := (K : ℝ) * |err T|)
          (ae_of_all _ fun ω => ?_)).trans (by simp)
        change ‖Fl (fun q => Z T ω q.1 q.2) - Fl (V (obs T ω))‖ ≤ _
        rw [← dist_eq_norm]
        refine (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
        refine (dist_pi_le_iff (abs_nonneg _)).2 fun q => ?_
        have v : Z T ω q.1 q.2 = V (obs T ω) q - err T := by
          have x : X (e q.2) = q.2 := by simp only [hX, Equiv.symm_apply_apply]
          change -(rescale T 0 (heightOf (S T ω).1 (S T ω).2) q.2) = obs T ω (e q.2) - err T
          simp only [hobs, x, hS, restart, herr, full]
          rw [rescale_shift T 0 (t0 * T / 2)]
          unfold scaledHeight
          ring
        rw [Real.dist_eq, v, sub_sub_cancel_left, abs_neg]
      have := diff.add conv
      rw [zero_add] at this
      exact this.congr fun T => sub_add_cancel _ _
    exact law
  have modulus : ∀ K e ε : ℝ, 0 < e → 0 < ε →
      ∃ δ > 0, ∀ᶠ T in atTop, (clockLaw ℤ).real {ω | Rough (Z T ω) K δ e} ≤ ε := by
    intro K e ε e0 ε0
    obtain ⟨δ, δ0, h⟩ := (Ht η a ha A hA h₀ hh t0 t00).1 K e ε e0 ε0
    refine ⟨δ, δ0, h.mono fun T hT => ?_⟩
    have es : {ω | Rough (Z T ω) K δ e} =
        {ω | Rough (fun _ : Unit => prof T (restart p T t0 ω (η T) (a T))) K δ e} := by
      ext ω
      simp only [mem_setOf_eq, Rough, hZ, hS, ContinuousMap.neg_apply, neg_sub_neg, abs_sub_comm]
    rw [es]
    exact hT
  have main := convLaw_of_fdd_of_modulus (l := atTop) (P := clockLaw ℤ) (P' := κ t0 (-h₀))
    (Z := Z) (Z₀ := fun (x : C(ℝ, ℝ)) (_ : Unit) => x) mZ
    (fun _ x => (continuous_eval_const (F := C(ℝ, ℝ)) x).measurable) fdd modulus
    (G.compContinuous ⟨fun z : Unit → C(ℝ, ℝ) => z (), continuous_apply ()⟩)
  exact main

set_option maxHeartbeats 1600000 in
/-- One more time. -/
theorem everyStartN_succ (hd : 0 < drift p) (H : EveryStartN p 1) (Ht : TightAt p) {m : ℕ}
    (IH : EveryStartN p (m + 1)) : EveryStartN p (m + 2) := by
  intro η a ha A hA h₀ hh κ hκ n t ht0 htm τ X F
  have := isProbabilityMeasure_clockLaw ℤ
  have hp : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [drift, h, Finset.sum_empty] at hd
    exact lt_irrefl _ hd
  -- the later times
  set u : Fin (m + 1) → ℝ := fun i => t i.succ - t 0 with hu
  have u0 : ∀ i, 0 < u i := fun i => sub_pos.2 (htm (Fin.succ_pos i))
  have um : StrictMono u := fun i j h =>
    sub_lt_sub_right (htm (Fin.succ_lt_succ_iff.2 h)) _
  set τ' : Fin n → Fin (m + 1) := fun i => if h : τ i = 0 then 0 else (τ i).pred h with hτ'
  have succτ : ∀ i, τ i ≠ 0 → (τ' i).succ = τ i := by
    intro i h
    simp only [hτ', dif_neg h, Fin.succ_pred]
  set S : ℝ → Marks ℤ → Config × ℤ := fun T ω => restart p T (t 0) ω (η T) (a T) with hS
  have mfull : ∀ (v : ℝ) (η : Config), Measurable fun ω => full p v ω η := fun v η =>
    measurable_full_at p v η
  have mS : ∀ T, Measurable (S T) := by
    intro T
    exact (mfull _ _).fst.prodMk
      ((measurable_of_countable fun f : ℤ => a T + 2 * f - 2 * ⌊t 0 * T / 4⌋).comp
        (mfull _ _).snd)
  have even_S : ∀ T ω, Even (S T ω).2 := fun T ω =>
    ((ha T).add (even_two_mul _)).sub (even_two_mul _)
  have := (hκ (t 0) (ht0 0)).markov
  have hlaw := tendsto_restart H Ht η a ha A hA h₀ hh κ hκ (t 0) (ht0 0)
  have hlin := (Ht η a ha A hA h₀ hh (t 0) (ht0 0)).2
  set err : ℝ → ℝ := fun T =>
    (T / 2) ^ (-(1 / 3 : ℝ)) * (t 0 * T / 2 - 2 * ⌊t 0 * T / 4⌋) with herr
  have err0 : Tendsto err atTop (𝓝 0) := tendsto_shift_error (t 0)
  -- the limit
  set π : (Fin (m + 2) → C(ℝ, ℝ)) → (Fin n → ℝ) := fun r i => r (τ i) (X i) with hπ
  have mπ : Measurable π := measurable_pi_iff.2 fun i =>
    (continuous_eval_const (X i)).measurable.comp (measurable_pi_apply _)
  have mk := fun i => isMarkovKernel_increments hκ ht0 htm i
  have mku := fun i => isMarkovKernel_increments hκ u0 um i
  have := isMarkovKernel_chainKernel κ (m + 2) (increments t) mk
  -- the observables
  set obs : ℝ → Marks ℤ → (Fin n → ℝ) := fun T ω i =>
    -scaledHeight (exclusion p) (drift p) T ω (η T) (a T) (t (τ i)) (X i) with hobs
  have mobs : ∀ T, Measurable (obs T) := fun T => measurable_pi_iff.2 fun i =>
    ((measurable_scaledHeight p _ _ _ _).comp
      (measurable_const.prodMk measurable_id :
          Measurable fun ω : Marks ℤ => ((η T, a T), ω))).neg
  set Z : ℝ → Marks ℤ × Marks ℤ → (Fin n → ℝ) := fun T w i =>
    if τ i = 0 then -prof T (S T w.1) (X i)
    else -scaledHeight (exclusion p) (drift p) T w.2 (S T w.1).1 (S T w.1).2 (u (τ' i)) (X i)
    with hZ
  have mZ : ∀ T, Measurable (Z T) := by
    intro T
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : τ i = 0
    · simp only [hZ, if_pos h]
      exact (continuous_eval_const (F := C(ℝ, ℝ)) (X i)).measurable.comp
        ((continuous_neg.measurable).comp ((measurable_prof T).comp ((mS T).comp measurable_fst)))
    · simp only [hZ, if_neg h]
      exact ((measurable_scaledHeight p _ _ _ _).comp
        (((mS T).comp measurable_fst).prodMk measurable_snd)).neg
  -- the Markov property
  have markov : ∀ Fo : (Fin n → ℝ) →ᵇ ℝ, ∀ T, 0 ≤ T →
      ∫ ω, Fo (obs T ω) ∂(clockLaw ℤ) =
        ∫ w, Fo (fun i => Z T w i + err T) ∂((clockLaw ℤ).prod (clockLaw ℤ)) := by
    intro Fo T hT
    set s : ℝ := t 0 * T / drift p with hs
    have s0 : 0 ≤ s := div_nonneg (mul_nonneg (ht0 0).le hT) hd.le
    set v : Fin (m + 1) → ℝ := fun j => u j * T / drift p with hv
    have v0 : ∀ j, 0 ≤ v j := fun j => div_nonneg (mul_nonneg (u0 j).le hT) hd.le
    have sv : ∀ j, s + v j = t j.succ * T / drift p := by
      intro j
      simp only [hs, hv, hu]
      ring
    set o : Config × ℤ → (Fin (m + 1) → Config × ℤ) → (Fin n → ℝ) := fun S₀ Tt i =>
      if τ i = 0 then -rescale T (t 0 * T / 2) (heightOf S₀.1 (a T + 2 * S₀.2)) (X i)
      else -rescale T (t (τ i) * T / 2)
        (heightOf (Tt (τ' i)).1 (a T + 2 * (Tt (τ' i)).2)) (X i) with ho
    have mo : Measurable fun q : (Config × ℤ) × (Fin (m + 1) → Config × ℤ) => o q.1 q.2 := by
      refine measurable_pi_iff.2 fun i => ?_
      by_cases h : τ i = 0
      · simp only [ho, if_pos h]
        exact ((measurable_rescale_state T _ _ (X i)).comp measurable_fst).neg
      · simp only [ho, if_neg h]
        exact ((measurable_rescale_state T _ _ (X i)).comp
          ((measurable_pi_apply _).comp measurable_snd)).neg
    set C : ℝ := ‖Fo‖ with hC
    have bd : ∀ y, 0 ≤ Fo y + C ∧ Fo y + C ≤ 2 * C := by
      intro y
      have h := Fo.norm_coe_le_norm y
      rw [Real.norm_eq_abs] at h
      obtain ⟨h1, h2⟩ := abs_le.1 h
      exact ⟨by linarith, by linarith⟩
    set L : ℝ := (∑ i : Fin n, |2 * X i * (T / 2) ^ (2 / 3 : ℝ)|) + 2 with hL
    have hL' : ∀ i, |2 * X i * (T / 2) ^ (2 / 3 : ℝ)| + 2 ≤ L := fun i =>
      add_le_add (Finset.single_le_sum (f := fun i => |2 * X i * (T / 2) ^ (2 / 3 : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) le_rfl
    have key := lintegral_state_add_local (ι := Fin (m + 1)) hp s0 v0 (η T) (L := L)
      (M := ENNReal.ofReal (2 * C)) ENNReal.ofReal_ne_top
      (fun S₀ Tt => ENNReal.ofReal (Fo (o S₀ Tt) + C))
      (ENNReal.measurable_ofReal.comp ((Fo.continuous.measurable.comp mo).add_const C))
      (fun S₀ Tt => ENNReal.ofReal_le_ofReal (bd _).2)
      (fun S₀ S₁ Tt Tt' h1 h2 => by
        have e : o S₀ Tt = o S₁ Tt' := by
          funext i
          by_cases h : τ i = 0
          · simp only [ho, if_pos h]
            rw [h1.2, rescale_congr h1.1 _ (hL' i)]
          · simp only [ho, if_neg h]
            rw [(h2 _).2, rescale_congr (h2 _).1 _ (hL' i)]
        rw [e])
    have left : ∀ ω : Marks ℤ,
        o (full p s ω (η T)) (fun j => full p (s + v j) ω (η T)) = obs T ω := by
      intro ω
      funext i
      by_cases h : τ i = 0
      · simp only [ho, if_pos h, hobs, h]
        rfl
      · simp only [ho, if_neg h, hobs, sv, succτ i h]
        rfl
    have right : ∀ w : Marks ℤ × Marks ℤ,
        o (full p s w.1 (η T)) (fun j => shiftFlux (full p s w.1 (η T)).2
          (full p (v j) w.2 (full p s w.1 (η T)).1)) = fun i => Z T w i + err T := by
      intro w
      funext i
      by_cases h : τ i = 0
      · simp only [ho, hZ, if_pos h]
        change _ = -(rescale T 0 (heightOf (S T w.1).1 (S T w.1).2) (X i)) + err T
        simp only [hS, restart, herr, ← hs]
        rw [rescale_shift T 0 (t 0 * T / 2)]
        ring
      · simp only [ho, hZ, if_neg h]
        unfold scaledHeight
        simp only [hS, restart, herr, ← hs, shiftFlux]
        have tu : u (τ' i) = t (τ i) - t 0 := by
          simp only [hu, succτ i h]
        have e1 : a T + 2 * (full p s w.1 (η T)).2 - 2 * ⌊t 0 * T / 4⌋ +
              2 * (state (exclusion p) w.2 (u (τ' i) * T / drift p) (full p s w.1 (η T)).1).2 =
            (a T + 2 * ((full p s w.1 (η T)).2 +
              (full p (v (τ' i)) w.2 (full p s w.1 (η T)).1).2)) - 2 * ⌊t 0 * T / 4⌋ := by
          simp only [full, hv]
          ring
        rw [e1, rescale_shift T (u (τ' i) * T / 2) (t (τ i) * T / 2)]
        have e2 : t (τ i) * T / 2 - u (τ' i) * T / 2 = t 0 * T / 2 := by
          rw [tu]
          ring
        rw [e2]
        simp only [full, hv]
        ring
    simp only [left] at key
    have mr : Measurable fun w : Marks ℤ × Marks ℤ => fun i => Z T w i + err T :=
      measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp (mZ T)).add_const _
    have mg : Measurable fun w : Marks ℤ × Marks ℤ =>
        ENNReal.ofReal (Fo (fun i => Z T w i + err T) + C) :=
      ENNReal.measurable_ofReal.comp ((Fo.continuous.measurable.comp mr).add_const C)
    have key' : ∫⁻ ω, ENNReal.ofReal (Fo (obs T ω) + C) ∂(clockLaw ℤ) =
        ∫⁻ w, ENNReal.ofReal (Fo (fun i => Z T w i + err T) + C)
          ∂((clockLaw ℤ).prod (clockLaw ℤ)) := by
      rw [lintegral_prod _ mg.aemeasurable, key]
      refine lintegral_congr fun ω => lintegral_congr fun ω' => ?_
      rw [right (ω, ω')]
    have conv : ∀ {B : Type} [MeasurableSpace B] (ν : Measure B) [IsProbabilityMeasure ν]
        (W : B → (Fin n → ℝ)), Measurable W →
        ∫⁻ b, ENNReal.ofReal (Fo (W b) + C) ∂ν = ENNReal.ofReal ((∫ b, Fo (W b) ∂ν) + C) ∧
          0 ≤ (∫ b, Fo (W b) ∂ν) + C := by
      intro B _ ν _ W mW
      have i : Integrable (fun b => Fo (W b)) ν :=
        Integrable.of_bound (Fo.continuous.comp_aestronglyMeasurable mW.aestronglyMeasurable)
          ‖Fo‖ (ae_of_all _ fun b => Fo.norm_coe_le_norm _)
      have e : ∫ b, (Fo (W b) + C) ∂ν = (∫ b, Fo (W b) ∂ν) + C := by
        rw [integral_add i (integrable_const C)]
        simp
      have i' : Integrable (fun b => Fo (W b) + C) ν := i.add (integrable_const C)
      refine ⟨?_, ?_⟩
      · rw [← e, ofReal_integral_eq_lintegral_ofReal i' (ae_of_all _ fun b => (bd _).1)]
      · rw [← e]
        exact integral_nonneg fun b => (bd _).1
    have c1 := conv (clockLaw ℤ) (obs T) (mobs T)
    have c2 := conv ((clockLaw ℤ).prod (clockLaw ℤ)) _ mr
    rw [c1.1, c2.1, ENNReal.ofReal_eq_ofReal_iff c1.2 c2.2] at key'
    exact add_right_cancel key'
  have law : ConvLaw atTop obs (clockLaw ℤ) π
      (chainKernel κ (m + 2) (increments t) (-h₀)) := by
    refine convLaw_of_lipschitz (fun T => (mobs T).aestronglyMeasurable)
      mπ.aestronglyMeasurable fun Fl ⟨C, hC⟩ ⟨K, hK⟩ => ?_
    have bFl : ∀ y, ‖Fl y‖ ≤ ‖Fl 0‖ + C := by
      intro y
      have h1 := hC y 0
      rw [dist_eq_norm] at h1
      have h2 := norm_le_norm_add_norm_sub' (Fl y) (Fl 0)
      linarith
    set Fb : (Fin n → ℝ) →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup Fl hK.continuous _ bFl with hFb
    -- the function of the later observables and the start
    set Ψ : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun q i =>
      if τ i = 0 then q.2 i else q.1 i with hΨ
    have cΨ : Continuous Ψ := by
      refine continuous_pi fun i => ?_
      by_cases h : τ i = 0
      · simp only [hΨ, if_pos h]
        exact (continuous_apply i).comp continuous_snd
      · simp only [hΨ, if_neg h]
        exact (continuous_apply i).comp continuous_fst
    have c2 : Continuous fun z : (Fin 0 → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) => Ψ z.2 :=
      cΨ.comp continuous_snd
    set Ψ2 : C((Fin 0 → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)), Fin n → ℝ) := ⟨_, c2⟩ with hΨ2
    set ν₀ : Measure ((Fin 0 → ℝ) × C(ℝ, ℝ)) :=
      (κ (t 0) (-h₀)).map (fun g => (Fin.elim0, g)) with hν₀
    have me : Measurable fun g : C(ℝ, ℝ) => ((Fin.elim0 : Fin 0 → ℝ), g) :=
      measurable_const.prodMk measurable_id
    have : IsProbabilityMeasure ν₀ :=
      (Measure.isProbabilityMeasure_map_iff me.aemeasurable).2 inferInstance
    have hlaw0 : ∀ G : (Fin 0 → ℝ) × C(ℝ, ℝ) →ᵇ ℝ,
        Tendsto (fun T => ∫ ω, G (Fin.elim0, -prof T (S T ω)) ∂(clockLaw ℤ)) atTop
          (𝓝 (∫ z, G z ∂ν₀)) := by
      intro G
      rw [hν₀, integral_map me.aemeasurable G.continuous.aestronglyMeasurable]
      exact hlaw (G.compContinuous ⟨fun g => (Fin.elim0, g),
        continuous_const.prodMk continuous_id⟩)
    have conv := randomStart_compact IH (clockLaw ℤ) S mS even_S
      (fun _ _ => (Fin.elim0 : Fin 0 → ℝ)) (fun _ => measurable_const) ν₀ hlaw0 hlin
      κ hκ n n u u0 um τ' X X (Fb.compContinuous Ψ2)
    have lim : ∫ z, chainMean κ (m + 1) (increments u) z.2
          (fun r => (Fb.compContinuous Ψ2)
            (z.1, (fun i => r (τ' i) (X i), fun j => z.2 (X j)))) ∂ν₀ =
        ∫ r, Fl (π r) ∂(chainKernel κ (m + 2) (increments t) (-h₀)) := by
      have bπ : ∀ r, |Fl (π r)| ≤ ‖Fl 0‖ + C := fun r => by
        rw [← Real.norm_eq_abs]
        exact bFl _
      have mFπ : Measurable fun r => Fl (π r) := hK.continuous.measurable.comp mπ
      rw [integral_chainKernel κ (m + 2) (increments t) mk _ _ mFπ bπ]
      have tail : Fin.tail (increments t) = increments u := by
        funext i
        unfold Fin.tail increments
        induction i using Fin.cases with
        | zero =>
          rw [← Fin.succ_castSucc, Fin.cons_succ]
          simp [hu]
        | succ j =>
          rw [← Fin.succ_castSucc, Fin.cons_succ, ← Fin.succ_castSucc, Fin.cons_succ]
          simp only [hu]
          ring
      have i0 : increments t 0 = t 0 := by simp [increments]
      set M : C(ℝ, ℝ) → ℝ := fun g => chainMean κ (m + 1) (increments u) g
        (fun r => Fl (π (Fin.cons g r))) with hM
      have r : chainMean κ (m + 2) (increments t) (-h₀) (fun r => Fl (π r)) =
          ∫ g, M g ∂(κ (t 0) (-h₀)) := by
        change ∫ g, chainMean κ (m + 1) (Fin.tail (increments t)) g
          (fun r => Fl (π (Fin.cons g r))) ∂(κ (increments t 0) (-h₀)) = _
        rw [tail, i0]
      have mcons : Measurable fun q : C(ℝ, ℝ) × (Fin (m + 1) → C(ℝ, ℝ)) =>
          Fl (π (Fin.cons q.1 q.2)) := by
        refine mFπ.comp (measurable_pi_iff.2 fun j => ?_)
        induction j using Fin.cases with
        | zero => simpa using measurable_fst
        | succ j =>
          simp only [Fin.cons_succ]
          exact (measurable_pi_apply j).comp measurable_snd
      have sm : StronglyMeasurable M :=
        stronglyMeasurable_chainMean κ (m + 1) (increments u) mku (A := C(ℝ, ℝ)) id
          measurable_id _ mcons
      have sm' : AEStronglyMeasurable (fun z : (Fin 0 → ℝ) × C(ℝ, ℝ) =>
          chainMean κ (m + 1) (increments u) z.2
            (fun r => (Fb.compContinuous Ψ2)
              (z.1, (fun i => r (τ' i) (X i), fun j => z.2 (X j))))) ν₀ := by
        have e : (fun z : (Fin 0 → ℝ) × C(ℝ, ℝ) => chainMean κ (m + 1) (increments u) z.2
            (fun r => (Fb.compContinuous Ψ2)
              (z.1, (fun i => r (τ' i) (X i), fun j => z.2 (X j))))) =
            fun z => chainMean κ (m + 1) (increments u) z.2
              (fun r => Fl (Ψ (fun i => r (τ' i) (X i), fun j => z.2 (X j)))) := rfl
        rw [e]
        refine (stronglyMeasurable_chainMean κ (m + 1) (increments u) mku
          (A := (Fin 0 → ℝ) × C(ℝ, ℝ)) Prod.snd measurable_snd
          (fun q => Fl (Ψ (fun i => q.2 (τ' i) (X i), fun j => q.1.2 (X j))))
          ?_).aestronglyMeasurable
        refine (hK.continuous.comp cΨ).measurable.comp ((measurable_pi_iff.2 fun i => ?_).prodMk
          (measurable_pi_iff.2 fun j => ?_))
        · exact (continuous_eval_const (X i)).measurable.comp
            ((measurable_pi_apply _).comp measurable_snd)
        · exact (continuous_eval_const (F := C(ℝ, ℝ)) (X j)).measurable.comp
            measurable_fst.snd
      rw [r, hν₀, integral_map me.aemeasurable (hν₀ ▸ sm')]
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      change chainMean κ (m + 1) (increments u) g _ = chainMean κ (m + 1) (increments u) g _
      congr 1
      funext r
      change Fl (Ψ _) = Fl (π _)
      refine congrArg Fl (funext fun i => ?_)
      by_cases h : τ i = 0
      · simp only [hΨ, hπ, if_pos h, h, Fin.cons_zero]
      · simp only [hΨ, hπ, if_neg h]
        rw [← succτ i h, Fin.cons_succ]
    rw [lim] at conv
    have iZ : ∀ T, ∫ w, (Fb.compContinuous Ψ2)
          ((Fin.elim0 : Fin 0 → ℝ), (fun i =>
          -scaledHeight (exclusion p) (drift p) T w.2 (S T w.1).1 (S T w.1).2 (u (τ' i)) (X i),
          fun j => -prof T (S T w.1) (X j))) ∂((clockLaw ℤ).prod (clockLaw ℤ)) =
        ∫ w, Fl (Z T w) ∂((clockLaw ℤ).prod (clockLaw ℤ)) := by
      intro T
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      change Fl (Ψ _) = Fl (Z T w)
      rfl
    have conv' := conv.congr iZ
    -- the error of the shift
    have diff : Tendsto (fun T => (∫ ω, Fl (obs T ω) ∂(clockLaw ℤ)) -
        ∫ w, Fl (Z T w) ∂((clockLaw ℤ).prod (clockLaw ℤ))) atTop (𝓝 0) := by
      have e0 : Tendsto (fun T => (K : ℝ) * |err T|) atTop (𝓝 ((K : ℝ) * |0|)) :=
        err0.abs.const_mul _
      rw [abs_zero, mul_zero] at e0
      refine squeeze_zero_norm' ?_ e0
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have h := markov Fb T hT
      change ∫ ω, Fl (obs T ω) ∂(clockLaw ℤ) =
        ∫ w, Fl (fun i => Z T w i + err T) ∂((clockLaw ℤ).prod (clockLaw ℤ)) at h
      have mr : Measurable fun w : Marks ℤ × Marks ℤ => fun i => Z T w i + err T :=
        measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp (mZ T)).add_const _
      have i1 : Integrable (fun w => Fl (fun i => Z T w i + err T))
          ((clockLaw ℤ).prod (clockLaw ℤ)) :=
        Integrable.of_bound (hK.continuous.comp_aestronglyMeasurable mr.aestronglyMeasurable)
          _ (ae_of_all _ fun w => bFl _)
      have i2 : Integrable (fun w => Fl (Z T w)) ((clockLaw ℤ).prod (clockLaw ℤ)) :=
        Integrable.of_bound (hK.continuous.comp_aestronglyMeasurable
          (mZ T).aestronglyMeasurable) _ (ae_of_all _ fun w => bFl _)
      rw [h, ← integral_sub i1 i2]
      refine (norm_integral_le_of_norm_le_const (C := (K : ℝ) * |err T|)
        (ae_of_all _ fun w => ?_)).trans (by simp)
      rw [← dist_eq_norm]
      refine (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
      refine (dist_pi_le_iff (abs_nonneg _)).2 fun i => ?_
      rw [Real.dist_eq, add_sub_cancel_left]
    have := diff.add conv'
    rw [zero_add] at this
    exact this.congr fun T => sub_add_cancel _ _
  have e : pathMeanFrom κ t (-h₀) (fun r => F (fun i => r (τ i).succ (X i))) =
      ∫ r, F (π r) ∂(chainKernel κ (m + 2) (increments t) (-h₀)) := by
    rw [integral_chainKernel κ (m + 2) (increments t) mk _ (fun r => F (π r))
      (F.continuous.measurable.comp mπ) (M := ‖F‖)
      (fun r => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _)]
    unfold pathMeanFrom
    simp only [Fin.cons_succ, hπ]
  rw [e]
  exact law F

/-- **Several times from one time.** -/
theorem everyStartAt_of_one_time (hd : 0 < drift p) (H : EveryStartN p 1) (Ht : TightAt p) :
    EveryStartAt p := by
  have all : ∀ m, EveryStartN p m := by
    intro m
    induction m with
    | zero => exact everyStartN_zero p
    | succ m ih =>
      cases m with
      | zero => exact H
      | succ m => exact everyStartN_succ hd H Ht ih
  intro η a ha A hA h₀ hh κ hκ m n
  exact all m η a ha A hA h₀ hh κ hκ n

end FiniteRangeExclusion.Donsker
