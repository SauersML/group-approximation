/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.EveryStart
public import FiniteRangeExclusion.Donsker.SeveralTimes
public import FiniteRangeExclusion.Donsker.Law

/-!
# The KPZ fixed point exists

The transition kernels of the KPZ fixed point are the limits of TASEP: tightness at one time
(`Donsker.TightAt`) and the limit of the distribution functions (`tendsto_cdf_heights`).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset FiniteRangeExclusion.Growth
open scoped ENNReal NNReal Topology Nat BoundedContinuousFunction

namespace FiniteRangeExclusion.Tasep

open Donsker

/-! ## Compact sets of functions -/

/-- Functions bounded at `0` with given moduli of continuity. -/
def moduli (M : ℝ) (δ : ℕ → ℝ) : Set C(ℝ, ℝ) :=
  {f | |f 0| ≤ M ∧ ∀ k : ℕ, ∀ x ∈ Icc (-(k : ℝ)) k, ∀ y ∈ Icc (-(k : ℝ)) k,
    |x - y| ≤ δ k → |f x - f y| ≤ 1 / ((k : ℝ) + 1)}

set_option maxHeartbeats 1600000 in
theorem isCompact_moduli (M : ℝ) {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k) : IsCompact (moduli M δ) := by
  set S : Set (ℝ → ℝ) := {g | |g 0| ≤ M ∧ ∀ k : ℕ, ∀ x ∈ Icc (-(k : ℝ)) k,
    ∀ y ∈ Icc (-(k : ℝ)) k, |x - y| ≤ δ k → |g x - g y| ≤ 1 / ((k : ℝ) + 1)} with hS
  have near : ∀ g ∈ S, ∀ (x₀ e : ℝ), 0 < e → ∃ r > 0, ∀ x, |x - x₀| < r → |g x - g x₀| < e := by
    intro g hg x₀ e he
    obtain ⟨k, hk⟩ : ∃ k : ℕ, max (|x₀| + 1) (1 / e) < k := exists_nat_gt _
    have hk1 : |x₀| + 1 < k := (le_max_left _ _).trans_lt hk
    have hk2 : 1 / ((k : ℝ) + 1) < e := by
      have h1 : 1 / e < k := (le_max_right _ _).trans_lt hk
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ he] at h1
      nlinarith
    refine ⟨min (δ k) 1, lt_min (hδ k) one_pos, fun x hx => ?_⟩
    have hx1 : |x - x₀| < 1 := hx.trans_le (min_le_right _ _)
    have m0 : x₀ ∈ Icc (-(k : ℝ)) k := abs_le.1 (by linarith)
    have m1 : x ∈ Icc (-(k : ℝ)) k := by
      refine abs_le.1 ?_
      have := abs_sub_abs_le_abs_sub x x₀
      linarith
    exact (hg.2 k x m1 x₀ m0 (hx.le.trans (min_le_left _ _))).trans_lt hk2
  have cont : ∀ g ∈ S, Continuous g := by
    intro g hg
    refine Metric.continuous_iff.2 fun x₀ e he => ?_
    obtain ⟨r, hr, h⟩ := near g hg x₀ e he
    exact ⟨r, hr, fun x hx => h x hx⟩
  have bound : ∀ x : ℝ, ∃ B : ℝ, ∀ g ∈ S, |g x| ≤ B := by
    intro x
    obtain ⟨k, hk⟩ := exists_nat_gt |x|
    obtain ⟨n, hn⟩ := exists_nat_gt (|x| / δ k)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (abs_nonneg _) (hδ k).le) hn
    refine ⟨M + n * (1 / ((k : ℝ) + 1)), fun g hg => ?_⟩
    have step : ∀ j : ℕ, j ≤ n → |g (j * (x / n))| ≤ M + j * (1 / ((k : ℝ) + 1)) := by
      intro j
      induction j with
      | zero => intro _; simpa using hg.1
      | succ j ih =>
        intro hj
        have mem : ∀ i : ℕ, i ≤ n → (i : ℝ) * (x / n) ∈ Icc (-(k : ℝ)) k := by
          intro i hi
          refine abs_le.1 ?_
          rw [abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast, mul_div_assoc', div_le_iff₀ hn0]
          have h1 : (i : ℝ) ≤ n := by exact_mod_cast hi
          calc (i : ℝ) * |x| ≤ n * |x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ ≤ k * n := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right hk.le hn0.le
        have d : |((j + 1 : ℕ) : ℝ) * (x / n) - j * (x / n)| ≤ δ k := by
          have e : ((j + 1 : ℕ) : ℝ) * (x / n) - j * (x / n) = x / n := by
            push_cast
            ring
          rw [e, abs_div, Nat.abs_cast, div_le_iff₀ hn0]
          rw [div_lt_iff₀ (hδ k)] at hn
          linarith
        have h1 := hg.2 k _ (mem (j + 1) hj) _ (mem j (by omega)) d
        have h2 := ih (by omega)
        have h3 := abs_sub_abs_le_abs_sub (g (((j + 1 : ℕ) : ℝ) * (x / n))) (g (j * (x / n)))
        have e : (M + ((j + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)))
            = (M + j * (1 / ((k : ℝ) + 1))) + 1 / ((k : ℝ) + 1) := by
          push_cast
          ring
        rw [e]
        linarith
    have := step n le_rfl
    rwa [mul_div_cancel₀ _ hn0.ne'] at this
  choose B hB using bound
  have closed : IsClosed S := by
    have e : S = {g : ℝ → ℝ | |g 0| ≤ M} ∩ ⋂ k : ℕ, ⋂ x ∈ Icc (-(k : ℝ)) k,
        ⋂ y ∈ Icc (-(k : ℝ)) k, ⋂ (_ : |x - y| ≤ δ k),
          {g : ℝ → ℝ | |g x - g y| ≤ 1 / ((k : ℝ) + 1)} := by
      ext g
      simp only [hS, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    rw [e]
    refine (isClosed_le (continuous_apply 0).abs continuous_const).inter
      (isClosed_iInter fun k => isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_)
    exact isClosed_le ((continuous_apply x).sub (continuous_apply y)).abs continuous_const
  have compact : IsCompact S := by
    refine (isCompact_univ_pi fun x => isCompact_Icc (a := -B x) (b := B x)).of_isClosed_subset
      closed fun g hg x _ => abs_le.1 (hB x g hg)
  have image : ContinuousMap.toFun '' moduli M δ = S := by
    ext g
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact hf
    · intro hg
      exact ⟨⟨g, cont g hg⟩, hg, rfl⟩
  refine ArzelaAscoli.isCompact_of_equicontinuous _ (image ▸ compact) ?_
  intro x₀
  refine Metric.equicontinuousAt_iff.2 fun e he => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, max (|x₀| + 1) (1 / e) < k := exists_nat_gt _
  have hk1 : |x₀| + 1 < k := (le_max_left _ _).trans_lt hk
  have hk2 : 1 / ((k : ℝ) + 1) < e := by
    have h1 : 1 / e < k := (le_max_right _ _).trans_lt hk
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ he] at h1
    nlinarith
  refine ⟨min (δ k) 1, lt_min (hδ k) one_pos, fun x hx f => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have hx1 : |x - x₀| < 1 := hx.trans_le (min_le_right _ _)
  have m0 : x₀ ∈ Icc (-(k : ℝ)) k := abs_le.1 (by linarith)
  have m1 : x ∈ Icc (-(k : ℝ)) k := by
    refine abs_le.1 ?_
    have := abs_sub_abs_le_abs_sub x x₀
    linarith
  refine (f.2.2 k x₀ m0 x m1 ?_).trans_lt hk2
  rw [abs_sub_comm]
  exact hx.le.trans (min_le_left _ _)

/-! ## The law of the height profile -/

section

variable (η : ℝ → Config) (a : ℝ → ℤ) (t : ℝ)

/-- The height profile at the time `t`, with the sign of `Challenge`. -/
noncomputable def profileAt (T : ℝ) (ω : Marks ℤ) : C(ℝ, ℝ) :=
  -prof T (restart Bridge.tasep T t ω (η T) (a T))

theorem measurable_profileAt (T : ℝ) : Measurable (profileAt η a t T) := by
  have h1 : Measurable fun ω : Marks ℤ => restart Bridge.tasep T t ω (η T) (a T) := by
    have f : Measurable fun ω : Marks ℤ => full Bridge.tasep (t * T / drift Bridge.tasep) ω (η T) :=
      (measurable_full Bridge.tasep (t * T / drift Bridge.tasep)).comp
        (show Measurable fun ω : Marks ℤ => (η T, ω) from measurable_const.prodMk measurable_id)
    refine (measurable_fst.comp f).prodMk ?_
    exact (measurable_of_countable fun z : ℤ => a T + 2 * z - 2 * ⌊t * T / 4⌋).comp
      (measurable_snd.comp f)
  have h2 : Measurable fun ω : Marks ℤ => prof T (restart Bridge.tasep T t ω (η T) (a T)) :=
    (measurable_prof T).comp h1
  exact (continuous_neg (G := C(ℝ, ℝ))).measurable.comp h2

theorem abs_profileAt_sub_gridHeight {T : ℝ} (hT : 0 < T) (X : ℝ) (ω : Marks ℤ) :
    |profileAt η a t T ω X - gridHeight η a T t X ω| ≤ 3 * (T / 2) ^ (-(1 / 3 : ℝ)) := by
  have hδ : 0 ≤ (T / 2) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by positivity) _
  set S := state (exclusion Bridge.tasep) ω (t * T) (η T) with hS
  set z : ℝ := 2 * X * (T / 2) ^ (2 / 3 : ℝ) with hz
  set c : ℤ := ⌊t * T / 4⌋ with hc
  -- the shift of the height at `0`
  have shift : ∀ x : ℤ, heightOf S.1 (a T + 2 * S.2 - 2 * c) x
      = heightOf S.1 (a T + 2 * S.2) x - 2 * c := by
    intro x
    unfold heightOf
    split_ifs <;> ring
  have e : profileAt η a t T ω X = -((T / 2) ^ (-(1 / 3 : ℝ))
      * (interp (fun x => (heightOf S.1 (a T + 2 * S.2) x : ℝ)) z - 2 * c)) := by
    change -(rescale T 0 (heightOf (restart Bridge.tasep T t ω (η T) (a T)).1
      (restart Bridge.tasep T t ω (η T) (a T)).2) X) = _
    have er : restart Bridge.tasep T t ω (η T) (a T) = (S.1, a T + 2 * S.2 - 2 * c) := by
      unfold restart full
      rw [drift_tasep, div_one, ← hS, ← hc]
    rw [er]
    unfold rescale interp
    simp only [shift, ← hz]
    push_cast
    ring
  rw [e]
  unfold gridHeight
  rw [← hS, ← hz]
  have h1 := abs_interp_heightOf_sub S.1 (a T + 2 * S.2) z
  have c1 := Int.floor_le (t * T / 4)
  have c2 := Int.lt_floor_add_one (t * T / 4)
  rw [← hc] at c1 c2
  set u := interp (fun x => (heightOf S.1 (a T + 2 * S.2) x : ℝ)) z with hu
  set v : ℝ := (heightOf S.1 (a T + 2 * S.2) ⌊z⌋ : ℝ) with hv
  set d : ℝ := (T / 2) ^ (-(1 / 3 : ℝ)) with hd
  rw [show -(d * (u - 2 * c)) - d * (t * T / 2 - v) = -(d * ((u - v) + (t * T / 2 - 2 * c))) by
    ring, abs_neg, abs_mul, abs_of_nonneg hδ, mul_comm (3 : ℝ)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hδ
  have h2 : |t * T / 2 - 2 * (c : ℝ)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  linarith

end

set_option maxHeartbeats 1600000 in
/-- **Tightness of the laws of the profiles** along any sequence of times going to infinity. -/
theorem exists_compact_profiles (htight : TightAt Bridge.tasep) {η : ℝ → Config} {a : ℝ → ℤ}
    (ha : ∀ T, Even (a T)) {A : ℝ}
    (hA : ∀ᶠ T in atTop, ∀ X, |rescale T 0 (heightOf (η T) (a T)) X| ≤ A * (1 + |X|))
    {h₀ : C(ℝ, ℝ)} (hconv : ∀ K : ℝ, TendstoUniformlyOn
      (fun T => rescale T 0 (heightOf (η T) (a T))) h₀ atTop (Icc (-K) K))
    {t : ℝ} (ht : 0 < t) {Ts : ℕ → ℝ} (hTs : Tendsto Ts atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set C(ℝ, ℝ), IsCompact K ∧ ∀ n,
      (clockLaw ℤ).real {ω | profileAt η a t (Ts n) ω ∉ K} ≤ ε := by
  have hclock : IsProbabilityMeasure (clockLaw ℤ) := by unfold clockLaw; infer_instance
  obtain ⟨hmod, hbd⟩ := htight η a ha A hA h₀ hconv t ht
  -- the height at `0`
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ n, (clockLaw ℤ).real
      {ω | M < |profileAt η a t (Ts n) ω 0|} ≤ ε / 2 := by
    obtain ⟨M1, hM1⟩ := hbd (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hTs.eventually hM1)
    have one : ∀ n, ∃ M : ℝ, (clockLaw ℤ).real
        {ω | M < |profileAt η a t (Ts n) ω 0|} ≤ ε / 2 := by
      intro n
      have m : Measurable fun ω => |profileAt η a t (Ts n) ω 0| :=
        (((continuous_eval_const (F := C(ℝ, ℝ)) (0 : ℝ)).measurable).comp
          (measurable_profileAt η a t (Ts n))).abs
      have lim : Tendsto (fun k : ℕ => (clockLaw ℤ)
          {ω | (k : ℝ) < |profileAt η a t (Ts n) ω 0|}) atTop (𝓝 0) := by
        have h := tendsto_measure_iInter_atTop (μ := clockLaw ℤ)
          (s := fun k : ℕ => {ω | (k : ℝ) < |profileAt η a t (Ts n) ω 0|})
          (fun k => (measurableSet_lt measurable_const m).nullMeasurableSet)
          (fun i j hij ω hω => lt_of_le_of_lt (Nat.cast_le.2 hij) hω) ⟨0, measure_ne_top _ _⟩
        have e : (⋂ k : ℕ, {ω | (k : ℝ) < |profileAt η a t (Ts n) ω 0|}) = ∅ := by
          refine eq_empty_of_forall_notMem fun ω hω => ?_
          obtain ⟨k, hk⟩ := exists_nat_gt |profileAt η a t (Ts n) ω 0|
          exact absurd (mem_iInter.1 hω k) (not_lt.2 hk.le)
        rwa [e, measure_empty] at h
      obtain ⟨k, hk⟩ := (lim.eventually_le_const (u := ENNReal.ofReal (ε / 2))
        (ENNReal.ofReal_pos.2 (by positivity))).exists
      exact ⟨k, ENNReal.toReal_le_of_le_ofReal (by positivity) hk⟩
    choose Mn hMn using one
    refine ⟨max (M1 * 1) (∑ n ∈ Finset.range N, |Mn n|), fun n => ?_⟩
    rcases lt_or_ge n N with h | h
    · refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hMn n)
      intro ω hω
      have h1 := Finset.single_le_sum (f := fun n => |Mn n|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 h)
      exact lt_of_le_of_lt ((le_abs_self _).trans (h1.trans (le_max_right _ _))) hω
    · refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hN n h)
      intro ω hω hb
      have h1 := hb 0
      rw [abs_zero, add_zero] at h1
      have h2 : |profileAt η a t (Ts n) ω 0|
          = |prof (Ts n) (restart Bridge.tasep (Ts n) t ω (η (Ts n)) (a (Ts n))) 0| := by
        change |-(prof (Ts n) (restart Bridge.tasep (Ts n) t ω (η (Ts n)) (a (Ts n)))) 0| = _
        rw [abs_neg]
      rw [mem_ofPred_eq, h2] at hω
      exact absurd (h1.trans (le_max_left _ _)) (not_le.2 hω)
  -- the moduli
  have moduli_k : ∀ k : ℕ, ∃ δ > 0, ∀ n, (clockLaw ℤ).real
      {ω | Rough (fun _ : Unit => profileAt η a t (Ts n) ω) k δ (1 / ((k : ℝ) + 1))}
        ≤ ε / 2 * (1 / 2) ^ (k + 1) := by
    intro k
    set e : ℝ := 1 / ((k : ℝ) + 1) with he
    set q : ℝ := ε / 2 * (1 / 2) ^ (k + 1) with hq
    have he0 : 0 < e := by positivity
    have hq0 : 0 < q := by positivity
    obtain ⟨δ0, hδ0, h0⟩ := hmod k e q he0 hq0
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hTs.eventually h0)
    have one : ∀ n, ∃ δ > 0, (clockLaw ℤ).real
        {ω | Rough (fun _ : Unit => profileAt η a t (Ts n) ω) k δ e} ≤ q := by
      intro n
      exact tendsto_measureReal_rough (P' := clockLaw ℤ)
        (fun ω (_ : Unit) => profileAt η a t (Ts n) ω)
        (fun _ x => ((continuous_eval_const (F := C(ℝ, ℝ)) x).measurable).comp
          (measurable_profileAt η a t (Ts n))) k he0 hq0
    choose dn hdn0 hdn using one
    have mono : ∀ (n : ℕ) (d d' : ℝ), d ≤ d' →
        {ω | Rough (fun _ : Unit => profileAt η a t (Ts n) ω) k d e}
          ⊆ {ω | Rough (fun _ : Unit => profileAt η a t (Ts n) ω) k d' e} := by
      rintro n d d' hd ω ⟨i, x, hx, y, hy, h1, h2⟩
      exact ⟨i, x, hx, y, hy, h1.trans hd, h2⟩
    have hne : (insert δ0 ((Finset.range N).image dn)).Nonempty := insert_nonempty _ _
    set δ : ℝ := (insert δ0 ((Finset.range N).image dn)).min' hne with hδ
    refine ⟨δ, ?_, fun n => ?_⟩
    · rw [hδ, Finset.lt_min'_iff]
      intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · exact hδ0
      · obtain ⟨n, _, rfl⟩ := mem_image.1 hy
        exact hdn0 n
    rcases lt_or_ge n N with h | h
    · refine le_trans (measureReal_mono (mono n δ (dn n) ?_) (measure_ne_top _ _)) (hdn n)
      exact Finset.min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (Finset.mem_range.2 h)))
    · refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hN n h)
      refine (mono n δ δ0 (Finset.min'_le _ _ (mem_insert_self _ _))).trans ?_
      rintro ω ⟨i, x, hx, y, hy, h1, h2⟩
      refine ⟨i, x, hx, y, hy, h1, ?_⟩
      have e1 : |profileAt η a t (Ts n) ω x - profileAt η a t (Ts n) ω y|
          = |prof (Ts n) (restart Bridge.tasep (Ts n) t ω (η (Ts n)) (a (Ts n))) x
            - prof (Ts n) (restart Bridge.tasep (Ts n) t ω (η (Ts n)) (a (Ts n))) y| := by
        change |-(prof (Ts n) _) x - -(prof (Ts n) _) y| = _
        rw [neg_sub_neg, abs_sub_comm]
      rwa [e1] at h2
  choose δ hδ0 hδ using moduli_k
  refine ⟨moduli M δ, isCompact_moduli M hδ0, fun n => ?_⟩
  set bad0 : Set (Marks ℤ) := {ω | M < |profileAt η a t (Ts n) ω 0|} with hb0
  set bad : ℕ → Set (Marks ℤ) := fun k => {ω | Rough (fun _ : Unit => profileAt η a t (Ts n) ω) k
    (δ k) (1 / ((k : ℝ) + 1))} with hb
  have sub : {ω | profileAt η a t (Ts n) ω ∉ moduli M δ} ⊆ bad0 ∪ ⋃ k, bad k := by
    intro ω hω
    by_contra c
    rw [mem_union, not_or, mem_iUnion] at c
    obtain ⟨c1, c2⟩ := c
    refine hω ⟨not_lt.1 c1, fun k x hx y hy hxy => ?_⟩
    exact not_lt.1 fun h => c2 ⟨k, (), x, hx, y, hy, hxy, h⟩
  have geo : HasSum (fun k : ℕ => ε / 2 * (1 / 2 : ℝ) ^ (k + 1)) (ε / 2) := by
    have h := (hasSum_geometric_two.mul_left (ε / 2 * (1 / 2)))
    have e : ε / 2 * (1 / 2) * 2 = ε / 2 := by ring
    rw [e] at h
    refine h.congr_fun fun k => ?_
    rw [pow_succ]
    ring
  have U : (clockLaw ℤ) (⋃ k, bad k) ≤ ENNReal.ofReal (ε / 2) := by
    refine (measure_iUnion_le _).trans ?_
    rw [← geo.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) geo.summable]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [← ofReal_measureReal (measure_ne_top (clockLaw ℤ) (bad k))]
    exact ENNReal.ofReal_le_ofReal (hδ k n)
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  have U' : (clockLaw ℤ).real (⋃ k, bad k) ≤ ε / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) U
  have := hM n
  rw [← hb0] at this
  linarith

/-! ## The limit law -/

/-- The set `g (x i) ≤ c i`. -/
def below {m : ℕ} (x c : Fin m → ℝ) : Set C(ℝ, ℝ) := {g | ∀ i, g (x i) ≤ c i}

/-- The values at finitely many points. -/
def evalAt {m : ℕ} (x : Fin m → ℝ) (g : C(ℝ, ℝ)) : Fin m → ℝ := fun i => g (x i)

theorem continuous_evalAt {m : ℕ} (x : Fin m → ℝ) : Continuous (evalAt x) :=
  continuous_pi fun i => continuous_eval_const (x i)

/-- The law `μ` has the distribution functions of the KPZ fixed point from `h` at the time `t`. -/
def HasFdd (t : ℝ) (h : ℝ → ℝ) (μ : Measure C(ℝ, ℝ)) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ),
    IsBrownianReal W P → ∀ (m : ℕ) (x : Fin m → ℝ), StrictMono x → ∀ c : Fin m → ℝ,
      μ.real (below x c) = fredholm m (fun i u j u' => extKernel P W h t (x i) u (x j) u') c

theorem fredholm_zero (K : Fin 0 → ℝ → Fin 0 → ℝ → ℝ) (c : Fin 0 → ℝ) : fredholm 0 K c = 1 := by
  unfold fredholm
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    have : IsEmpty (Fin n → Fin 0) := ⟨fun f => (f ⟨0, Nat.pos_of_ne_zero hn⟩).elim0⟩
    simp

set_option maxHeartbeats 1600000 in
/-- **A weak limit of the profiles along an ultrafilter has the distribution functions.** -/
theorem hasFdd_of_tendsto {η : ℝ → Config} {a : ℝ → ℤ} {A : ℝ}
    (hA : ∀ᶠ T in atTop, ∀ X, |rescale T 0 (heightOf (η T) (a T)) X| ≤ A * (1 + |X|))
    {h₀ : C(ℝ, ℝ)} (hconv : ∀ K : ℝ, TendstoUniformlyOn
      (fun T => rescale T 0 (heightOf (η T) (a T))) h₀ atTop (Icc (-K) K))
    {t : ℝ} (ht : 0 < t) {Ts : ℕ → ℝ} (hTs : Tendsto Ts atTop atTop)
    {𝒰 : Filter ℕ} [𝒰.NeBot] (h𝒰 : 𝒰 ≤ atTop)
    {ρ : ℕ → ProbabilityMeasure C(ℝ, ℝ)}
    (hρ : ∀ n, (ρ n : Measure C(ℝ, ℝ)) = (clockLaw ℤ).map (profileAt η a t (Ts n)))
    {ν : ProbabilityMeasure C(ℝ, ℝ)}
    (hν : ∀ f : C(ℝ, ℝ) →ᵇ ℝ, Tendsto (fun n => ∫ g, f g ∂(ρ n : Measure C(ℝ, ℝ))) 𝒰
      (𝓝 (∫ g, f g ∂(ν : Measure C(ℝ, ℝ))))) :
    HasFdd t (fun z => -h₀ z) (ν : Measure C(ℝ, ℝ)) := by
  intro Ω _ P _ W hW m x hx c
  have hclock : IsProbabilityMeasure (clockLaw ℤ) := by unfold clockLaw; infer_instance
  rcases m with _ | k
  · rw [fredholm_zero]
    have e : below x c = univ := eq_univ_of_forall fun g i => i.elim0
    rw [e, probReal_univ]
  set g₀ : ℝ → ℝ := fun z => -h₀ z with hg₀
  set F : (Fin (k + 1) → ℝ) → ℝ := fun s =>
    fredholm (k + 1) (fun i u j u' => extKernel P W g₀ t (x i) u (x j) u') s with hF
  -- the laws of the values and of the grid values
  set V : ℕ → Marks ℤ → Fin (k + 1) → ℝ := fun n ω p => gridHeight η a (Ts n) t (x p) ω with hV
  have hVm : ∀ n, Measurable (V n) := fun n =>
    Measurable.of_eval fun p => measurable_gridHeight η a (Ts n) t (x p)
  set μ : ℕ → ProbabilityMeasure (Fin (k + 1) → ℝ) := fun n =>
    ⟨(clockLaw ℤ).map (V n), (Measure.isProbabilityMeasure_map_iff (hVm n).aemeasurable).2 inferInstance⟩ with hμ
  have Em : Measurable (evalAt x) := (continuous_evalAt x).measurable
  set νx : ProbabilityMeasure (Fin (k + 1) → ℝ) :=
    ⟨(ν : Measure C(ℝ, ℝ)).map (evalAt x), (Measure.isProbabilityMeasure_map_iff Em.aemeasurable).2 inferInstance⟩
    with hνx
  have weak : Tendsto μ 𝒰 (𝓝 νx) := by
    refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun f ⟨C, hC⟩ ⟨L, hL⟩ => ?_
    have hfc : Continuous f := hL.continuous
    have bd : ∀ v : Fin (k + 1) → ℝ, ‖f v‖ ≤ |f 0| + C := by
      intro v
      have := hC v 0
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]
      have t1 := abs_sub_abs_le_abs_sub (f v) (f 0)
      linarith
    set G : C(ℝ, ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun g => f (evalAt x g)) (hfc.comp (continuous_evalAt x)) (|f 0| + C)
      (fun g => bd _) with hG
    have h1 := hν G
    have int : ∀ H : Marks ℤ → Fin (k + 1) → ℝ, Measurable H →
        Integrable (fun ω => f (H ω)) (clockLaw ℤ) := fun H hH =>
      Integrable.of_bound (hfc.measurable.comp hH).aestronglyMeasurable (|f 0| + C)
        (ae_of_all _ fun ω => bd _)
    set H : ℕ → Marks ℤ → Fin (k + 1) → ℝ := fun n ω => evalAt x (profileAt η a t (Ts n) ω) with hH
    have hHm : ∀ n, Measurable (H n) := fun n => Em.comp (measurable_profileAt η a t (Ts n))
    have m1 : ∀ n, ∫ g, G g ∂(ρ n : Measure C(ℝ, ℝ)) = ∫ ω, f (H n ω) ∂(clockLaw ℤ) := by
      intro n
      rw [hρ, integral_map (measurable_profileAt η a t (Ts n)).aemeasurable
        G.continuous.aestronglyMeasurable]
      rfl
    have m2 : ∫ g, G g ∂(ν : Measure C(ℝ, ℝ)) = ∫ v, f v ∂(νx : Measure (Fin (k + 1) → ℝ)) := by
      simp only [hνx, ProbabilityMeasure.coe_mk]
      rw [integral_map Em.aemeasurable hfc.aestronglyMeasurable]
      rfl
    have m3 : ∀ n, ∫ v, f v ∂(μ n : Measure (Fin (k + 1) → ℝ))
        = ∫ ω, f (V n ω) ∂(clockLaw ℤ) := by
      intro n
      simp only [hμ, ProbabilityMeasure.coe_mk]
      exact integral_map (hVm n).aemeasurable hfc.aestronglyMeasurable
    simp only [m1, m2] at h1
    simp only [m3]
    have hδ0 : Tendsto (fun n => (L : ℝ) * (3 * (Ts n / 2) ^ (-(1 / 3 : ℝ)))) atTop (𝓝 0) := by
      have := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        (hTs.atTop_div_const (two_pos : (0 : ℝ) < 2))).const_mul (3 : ℝ)).const_mul (L : ℝ)
      simpa using this
    have h2 : Tendsto (fun n => (∫ ω, f (V n ω) ∂(clockLaw ℤ))
        - ∫ ω, f (H n ω) ∂(clockLaw ℤ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hδ0
      filter_upwards [hTs.eventually_gt_atTop 0] with n hn
      rw [← integral_sub (int _ (hVm n)) (int _ (hHm n))]
      refine (norm_integral_le_of_norm_le_const (C := (L : ℝ) * (3 * (Ts n / 2) ^ (-(1 / 3 : ℝ))))
        (ae_of_all _ fun ω => ?_)).trans_eq (by rw [probReal_univ, mul_one])
      rw [← dist_eq_norm]
      refine (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
      refine (dist_pi_le_iff (mul_nonneg (by norm_num)
        (Real.rpow_nonneg (by positivity) _))).2 fun p => ?_
      rw [Real.dist_eq, abs_sub_comm]
      exact abs_profileAt_sub_gridHeight η a t hn (x p) ω
    have := (h2.mono_left h𝒰).add h1
    rw [zero_add] at this
    exact this.congr fun n => sub_add_cancel _ _
  -- the distribution functions of the grid values
  have cdf : ∀ s : Fin (k + 1) → ℝ, Tendsto (fun n => (μ n : Measure (Fin (k + 1) → ℝ)).real
      {v | ∀ p, v p ≤ s p}) 𝒰 (𝓝 (F s)) := by
    intro s
    have hm : MeasurableSet {v : Fin (k + 1) → ℝ | ∀ p, v p ≤ s p} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun p => measurableSet_le (measurable_pi_apply p)
        measurable_const
    have e2 : ∀ n, (μ n : Measure (Fin (k + 1) → ℝ)).real {v | ∀ p, v p ≤ s p}
        = (clockLaw ℤ).real {ω | ∀ p, gridHeight η a (Ts n) t (x (Fin.rev (Fin.rev p))) ω
          ≤ s (Fin.rev (Fin.rev p))} := by
      intro n
      simp only [hμ, ProbabilityMeasure.coe_mk, Fin.rev_rev]
      rw [map_measureReal_apply (hVm n) hm]
      rfl
    have hZ : StrictAnti fun p : Fin (k + 1) => x (Fin.rev p) := fun p p' h =>
      hx (Fin.rev_lt_rev.2 h)
    have h1 := (tendsto_cdf_heights (P := P) (W := W) hW η a hA h₀ hconv ht (k := k)
      (X := fun p => x (Fin.rev p)) (s := fun p => s (Fin.rev p)) hZ).comp hTs
    have e3 : fredholm (k + 1) (fun i u j u' =>
          extKernel P W g₀ t (x (Fin.rev i)) u (x (Fin.rev j)) u') (fun p => s (Fin.rev p))
        = F s := fredholm_reindex Fin.revPerm
      (fun i u j u' => extKernel P W g₀ t (x i) u (x j) u') s
    rw [← hg₀, e3] at h1
    refine (h1.mono_left h𝒰).congr fun n => ?_
    rw [e2]
    simp only [Function.comp, Fin.rev_rev]
    refine congrArg (clockLaw ℤ).real (Set.ext fun ω => ?_)
    exact ⟨fun h p => by simpa only [Fin.rev_rev] using h (Fin.rev p), fun h p => h _⟩
  -- the portmanteau theorem
  have closed : ∀ s : Fin (k + 1) → ℝ, IsClosed {v : Fin (k + 1) → ℝ | ∀ p, v p ≤ s p} := by
    intro s
    simp only [ofPred_forall]
    exact isClosed_iInter fun p => isClosed_le (continuous_apply p) continuous_const
  have opn : ∀ s : Fin (k + 1) → ℝ, IsOpen {v : Fin (k + 1) → ℝ | ∀ p, v p < s p} := by
    intro s
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun p => isOpen_lt (continuous_apply p) continuous_const
  have lower : ∀ s, F s ≤ (νx : Measure (Fin (k + 1) → ℝ)).real {v | ∀ p, v p ≤ s p} := by
    intro s
    have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto weak (closed s)
    have h2 : Tendsto (fun n => (μ n : Measure (Fin (k + 1) → ℝ)) {v | ∀ p, v p ≤ s p}) 𝒰
        (𝓝 (ENNReal.ofReal (F s))) := by
      refine (ENNReal.tendsto_ofReal (cdf s)).congr fun n => ?_
      exact ofReal_measureReal (measure_ne_top _ _)
    rw [h2.limsup_eq] at h1
    have h3 := ENNReal.toReal_mono (measure_ne_top _ _) h1
    rwa [ENNReal.toReal_ofReal (ge_of_tendsto' (cdf s) fun n => measureReal_nonneg)] at h3
  have upper : ∀ s, (νx : Measure (Fin (k + 1) → ℝ)).real {v | ∀ p, v p < s p} ≤ F s := by
    intro s
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto weak (opn s)
    have h2 : Tendsto (fun n => (μ n : Measure (Fin (k + 1) → ℝ)) {v | ∀ p, v p ≤ s p}) 𝒰
        (𝓝 (ENNReal.ofReal (F s))) := by
      refine (ENNReal.tendsto_ofReal (cdf s)).congr fun n => ?_
      exact ofReal_measureReal (measure_ne_top _ _)
    have h3 : (νx : Measure (Fin (k + 1) → ℝ)) {v | ∀ p, v p < s p} ≤ ENNReal.ofReal (F s) := by
      refine h1.trans ?_
      rw [← h2.liminf_eq]
      exact liminf_le_liminf (.of_forall fun n => measure_mono fun v hv p => (hv p).le)
    exact ENNReal.toReal_le_of_le_ofReal
      (ge_of_tendsto' (cdf s) fun n => measureReal_nonneg) h3
  -- right continuity
  have right : Tendsto (fun j : ℕ => F (fun p => c p + 1 / ((j : ℝ) + 1))) atTop (𝓝 (F c)) := by
    obtain ⟨B, hB, eq⟩ := exists_standardBM_version hW
    have hg₀c : Continuous g₀ := h₀.continuous.neg
    have hg₀b : ∀ y, |g₀ y| ≤ A * (1 + |y|) := by
      intro y
      have h1 : Tendsto (fun T => rescale T 0 (heightOf (η T) (a T)) y) atTop (𝓝 (h₀ y)) :=
        (hconv |y|).tendsto_at ⟨neg_abs_le y, le_abs_self y⟩
      rw [hg₀]
      dsimp only
      rw [abs_neg]
      exact le_of_tendsto h1.abs (hA.mono fun T hT => hT y)
    obtain ⟨⟨w, hw0, f, g, hd⟩, _⟩ := front_fredholm_aux (P := P) (B := B) (W := W) hB eq ht hx c
      hg₀c hg₀b (L := fun i => (i : ℝ≥0) + 1) (fun i => by positivity)
      (tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop)
    exact tendsto_fredholm_right (fun i u j u' => extKernel P W g₀ t (x i) u (x j) u') c w hw0 hd
  have goal : (νx : Measure (Fin (k + 1) → ℝ)).real {v | ∀ p, v p ≤ c p} = F c := by
    refine le_antisymm ?_ (lower c)
    refine ge_of_tendsto' right fun j => ?_
    refine le_trans (measureReal_mono (fun v hv p => ?_) (measure_ne_top _ _)) (upper _)
    have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    linarith [show v p ≤ c p from hv p]
  have hm : MeasurableSet {v : Fin (k + 1) → ℝ | ∀ p, v p ≤ c p} := (closed c).measurableSet
  simp only [hνx, ProbabilityMeasure.coe_mk] at goal
  rw [map_measureReal_apply Em hm] at goal
  exact goal

set_option maxHeartbeats 1600000 in
/-- The distribution functions determine the law. -/
theorem eq_of_below {μ ν : Measure C(ℝ, ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (m : ℕ) (x : Fin m → ℝ), StrictMono x → ∀ c, μ.real (below x c) = ν.real (below x c)) :
    μ = ν := by
  -- at any finitely many points
  have fin : ∀ s : Finset ℝ, μ.map (fun g (y : s) => g y) = ν.map (fun g (y : s) => g y) := by
    intro s
    set x : Fin s.card → ℝ := s.orderEmbOfFin rfl with hx
    have hxm : StrictMono x := (s.orderEmbOfFin rfl).strictMono
    have same : μ.map (evalAt x) = ν.map (evalAt x) := by
      have Em : Measurable (evalAt x) := (continuous_evalAt x).measurable
      have : IsProbabilityMeasure (μ.map (evalAt x)) :=
        (Measure.isProbabilityMeasure_map_iff Em.aemeasurable).2 inferInstance
      have : IsProbabilityMeasure (ν.map (evalAt x)) :=
        (Measure.isProbabilityMeasure_map_iff Em.aemeasurable).2 inferInstance
      have hm : ∀ c : Fin s.card → ℝ, MeasurableSet (univ.pi fun i => Iic (c i)) := fun c =>
        MeasurableSet.univ_pi fun _ => measurableSet_Iic
      have key : ∀ c : Fin s.card → ℝ,
          μ.map (evalAt x) (univ.pi fun i => Iic (c i))
            = ν.map (evalAt x) (univ.pi fun i => Iic (c i)) := by
        intro c
        rw [Measure.map_apply Em (hm c), Measure.map_apply Em (hm c)]
        have e : evalAt x ⁻¹' (univ.pi fun i => Iic (c i)) = below x c := by
          ext g
          simp only [mem_preimage, Set.mem_univ_pi, mem_Iic]
          rfl
        rw [e, ← ofReal_measureReal (measure_ne_top μ _), ← ofReal_measureReal (measure_ne_top ν _),
          h _ x hxm c]
      have t1 : Tendsto (fun n : ℕ => μ.map (evalAt x) (univ.pi fun _ => Iic (n : ℝ))) atTop
          (𝓝 1) := by
        have mono : Monotone fun n : ℕ => univ.pi fun _ : Fin s.card => Iic (n : ℝ) :=
          fun i j hij v hv p hp => le_trans (hv p hp) (Nat.cast_le.2 hij)
        have h1 := tendsto_measure_iUnion_atTop (μ := μ.map (evalAt x)) mono
        have e : (⋃ n : ℕ, univ.pi fun _ : Fin s.card => Iic (n : ℝ)) = univ := by
          refine eq_univ_of_forall fun v => mem_iUnion.2 ?_
          obtain ⟨n, hn⟩ := exists_nat_gt (∑ p, |v p|)
          refine ⟨n, fun p _ => ?_⟩
          exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |v p|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ p)).trans hn.le)
        rwa [e, measure_univ] at h1
      refine Measure.ext_of_generateFrom_of_iUnion
        (C := Set.pi univ '' Set.pi univ fun _ : Fin s.card => Set.range (Iic : ℝ → Set ℝ))
        (B := fun n : ℕ => univ.pi fun _ => Iic (n : ℝ)) ?_ ?_ ?_ ?_ ?_ ?_
      · have e : (inferInstance : MeasurableSpace (Fin s.card → ℝ))
            = MeasurableSpace.generateFrom (Set.pi univ '' Set.pi univ
              fun _ : Fin s.card => Set.range (Iic : ℝ → Set ℝ)) := by
          refine (generateFrom_eq_pi (C := fun _ : Fin s.card => Set.range (Iic : ℝ → Set ℝ))
            (fun _ => ?_) fun _ => ?_).symm
          · rw [← borel_eq_generateFrom_Iic]
            exact (BorelSpace.measurable_eq (α := ℝ)).symm
          · exact ⟨fun n : ℕ => Iic (n : ℝ), fun n => ⟨n, rfl⟩, by
              refine eq_univ_of_forall fun v => mem_iUnion.2 ?_
              obtain ⟨n, hn⟩ := exists_nat_gt v
              exact ⟨n, hn.le⟩⟩
        exact e
      · exact IsPiSystem.pi fun _ => isPiSystem_Iic
      · refine eq_univ_of_forall fun v => mem_iUnion.2 ?_
        obtain ⟨n, hn⟩ := exists_nat_gt (∑ p, |v p|)
        refine ⟨n, fun p _ => ?_⟩
        exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |v p|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ p)).trans hn.le)
      · intro n
        exact ⟨fun _ => Iic (n : ℝ), fun _ _ => ⟨n, rfl⟩, rfl⟩
      · intro n
        exact measure_ne_top _ _
      · rintro _ ⟨u, hu, rfl⟩
        choose c hc using fun i => hu i (mem_univ i)
        have e : Set.pi univ u = univ.pi fun i => Iic (c i) :=
          Set.pi_congr rfl fun i _ => (hc i).symm
        rw [e]
        exact key c
    set R : (Fin s.card → ℝ) → (s → ℝ) := fun v y => v ((s.orderIsoOfFin rfl).symm y) with hR
    have Rm : Measurable R := Measurable.of_eval fun y => measurable_pi_apply _
    have e : (fun g : C(ℝ, ℝ) => fun y : s => g y) = R ∘ evalAt x := by
      funext g y
      change g y = g (x ((s.orderIsoOfFin rfl).symm y))
      have : x ((s.orderIsoOfFin rfl).symm y) = y := by
        rw [hx, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      rw [this]
    rw [e, ← Measure.map_map Rm (continuous_evalAt x).measurable,
      ← Measure.map_map Rm (continuous_evalAt x).measurable, same]
  -- the laws of the values at the rationals
  set E : C(ℝ, ℝ) → ℚ → ℝ := fun g q => g (q : ℝ) with hE
  have Ec : Continuous E := continuous_pi fun q => continuous_eval_const (q : ℝ)
  have Em : Measurable E := Ec.measurable
  have fin' : ∀ s : Finset ℚ, μ.map (fun g (q : s) => g ((q : ℚ) : ℝ))
      = ν.map (fun g (q : s) => g ((q : ℚ) : ℝ)) := by
    intro s
    set s' : Finset ℝ := s.image fun q : ℚ => (q : ℝ) with hs'
    set R : (s' → ℝ) → (s → ℝ) := fun v q =>
      v ⟨((q : ℚ) : ℝ), mem_image_of_mem _ q.2⟩ with hR
    have Rm : Measurable R := Measurable.of_eval fun q => measurable_pi_apply _
    have mr : Measurable fun (g : C(ℝ, ℝ)) (y : s') => g y :=
      Measurable.of_eval fun y => (continuous_eval_const (y : ℝ)).measurable
    have e : (fun (g : C(ℝ, ℝ)) (q : s) => g ((q : ℚ) : ℝ))
        = R ∘ fun (g : C(ℝ, ℝ)) (y : s') => g y := rfl
    rw [e, ← Measure.map_map Rm mr, ← Measure.map_map Rm mr, fin s']
  have all : μ.map E = ν.map E := by
    have hμ : IsProjectiveLimit (μ.map E)
        (fun s : Finset ℚ => μ.map (fun g (q : s) => g ((q : ℚ) : ℝ))) := by
      intro s
      rw [Measure.map_map (Finset.measurable_restrict s) Em]
      rfl
    have hν : IsProjectiveLimit (ν.map E)
        (fun s : Finset ℚ => μ.map (fun g (q : s) => g ((q : ℚ) : ℝ))) := by
      intro s
      rw [Measure.map_map (Finset.measurable_restrict s) Em, fin' s]
      rfl
    have : ∀ s : Finset ℚ, IsFiniteMeasure (μ.map (fun g (q : s) => g ((q : ℚ) : ℝ))) :=
      fun s => inferInstance
    exact hμ.unique hν
  have inj : Function.Injective E := by
    intro f g h
    refine ContinuousMap.ext fun x => congrFun
      (Rat.denseRange_cast.equalizer f.continuous g.continuous (funext fun q => ?_)) x
    exact congrFun h q
  exact (Ec.measurableEmbedding inj).map_injective all

/-- Existence and uniqueness of the limit law, for any approximation of the start. -/
theorem exists_limitLaw (htight : TightAt Bridge.tasep) {h : ℝ → ℝ} (hh : Continuous h)
    (hg : LinearGrowth h) {t : ℝ} (ht : 0 < t) :
    ∃ μ : Measure C(ℝ, ℝ), IsProbabilityMeasure μ ∧ HasFdd t h μ := by
  have hclock : IsProbabilityMeasure (clockLaw ℤ) := by unfold clockLaw; infer_instance
  obtain ⟨A, hA⟩ := hg
  have hA0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (hA 0)
    simpa using this
  obtain ⟨η, a, ha, hb, hconv⟩ := exists_approx_config (h₀ := fun z => -h z) hh.neg hA0
    (fun x => by rw [abs_neg]; exact hA x)
  set Ts : ℕ → ℝ := fun n => n with hTs
  have hTsl : Tendsto Ts atTop atTop := tendsto_natCast_atTop_atTop
  set ρ : ℕ → ProbabilityMeasure C(ℝ, ℝ) := fun n =>
    ⟨(clockLaw ℤ).map (profileAt η a t (Ts n)),
      (Measure.isProbabilityMeasure_map_iff (measurable_profileAt η a t (Ts n)).aemeasurable).2 inferInstance⟩ with hρ
  have tight : IsTightMeasureSet
      {((μ : ProbabilityMeasure C(ℝ, ℝ)) : Measure C(ℝ, ℝ)) | μ ∈ Set.range ρ} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
    obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
      rcases eq_or_ne ε ⊤ with rfl | h
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, ENNReal.ofReal_toReal_le⟩
    obtain ⟨K, hK, hKr⟩ := exists_compact_profiles htight ha hb
      (h₀ := ⟨fun z => -h z, hh.neg⟩) hconv ht hTsl hr0
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    change (clockLaw ℤ).map (profileAt η a t (Ts n)) Kᶜ ≤ ε
    rw [Measure.map_apply (measurable_profileAt η a t (Ts n)) hK.measurableSet.compl,
      ← ofReal_measureReal (measure_ne_top _ _)]
    exact (ENNReal.ofReal_le_ofReal (hKr n)).trans hr
  have compact := isCompact_closure_of_isTightMeasureSet tight
  set 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop with h𝒰
  have h𝒰le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ν, _, hν⟩ := compact.ultrafilter_le_nhds (𝒰.map ρ) (by
    rw [le_principal_iff]
    exact Filter.univ_mem' fun n => subset_closure ⟨n, rfl⟩)
  have lim : Tendsto ρ (𝒰 : Filter ℕ) (𝓝 ν) := hν
  have fdd := hasFdd_of_tendsto (η := η) (a := a) (A := A + 3) hb
    (h₀ := ⟨fun z => -h z, hh.neg⟩) hconv ht hTsl h𝒰le (ρ := ρ) (fun _ => rfl) (ν := ν)
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 lim)
  refine ⟨(ν : Measure C(ℝ, ℝ)), inferInstance, ?_⟩
  have e : (fun z => -(⟨fun z => -h z, hh.neg⟩ : C(ℝ, ℝ)) z) = h := by
    funext z
    exact neg_neg _
  rwa [e] at fdd

/-- **The profiles of TASEP converge** to the law with the distribution functions. -/
theorem tendsto_profiles (htight : TightAt Bridge.tasep) {η : ℝ → Config} {a : ℝ → ℤ}
    (ha : ∀ T, Even (a T)) {A : ℝ}
    (hA : ∀ᶠ T in atTop, ∀ X, |rescale T 0 (heightOf (η T) (a T)) X| ≤ A * (1 + |X|))
    {h₀ : C(ℝ, ℝ)} (hconv : ∀ K : ℝ, TendstoUniformlyOn
      (fun T => rescale T 0 (heightOf (η T) (a T))) h₀ atTop (Icc (-K) K))
    {t : ℝ} (ht : 0 < t) {μ : Measure C(ℝ, ℝ)} [IsProbabilityMeasure μ]
    (hμ : HasFdd t (fun z => -h₀ z) μ) {Ts : ℕ → ℝ} (hTs : Tendsto Ts atTop atTop)
    (f : C(ℝ, ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, f (profileAt η a t (Ts n) ω) ∂(clockLaw ℤ)) atTop
      (𝓝 (∫ g, f g ∂μ)) := by
  have hclock : IsProbabilityMeasure (clockLaw ℤ) := by unfold clockLaw; infer_instance
  set ρ : ℕ → ProbabilityMeasure C(ℝ, ℝ) := fun n =>
    ⟨(clockLaw ℤ).map (profileAt η a t (Ts n)),
      (Measure.isProbabilityMeasure_map_iff (measurable_profileAt η a t (Ts n)).aemeasurable).2 inferInstance⟩ with hρ
  have e : ∀ n, ∫ ω, f (profileAt η a t (Ts n) ω) ∂(clockLaw ℤ)
      = ∫ g, f g ∂(ρ n : Measure C(ℝ, ℝ)) := by
    intro n
    simp only [hρ, ProbabilityMeasure.coe_mk]
    rw [integral_map (measurable_profileAt η a t (Ts n)).aemeasurable
      f.continuous.aestronglyMeasurable]
  simp only [e]
  set ν₀ : ProbabilityMeasure C(ℝ, ℝ) := ⟨μ, inferInstance⟩ with hν₀
  have lim : Tendsto ρ atTop (𝓝 ν₀) := by
    refine tendsto_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
    -- the laws are tight from some time on
    have tight : IsTightMeasureSet
        {((μ : ProbabilityMeasure C(ℝ, ℝ)) : Measure C(ℝ, ℝ)) | μ ∈ Set.range ρ} := by
      refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
      obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
        rcases eq_or_ne ε ⊤ with rfl | h
        · exact ⟨1, one_pos, le_top⟩
        · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, ENNReal.ofReal_toReal_le⟩
      obtain ⟨K, hK, hKr⟩ := exists_compact_profiles htight ha hA hconv ht hTs hr0
      refine ⟨K, hK, ?_⟩
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      change (clockLaw ℤ).map (profileAt η a t (Ts n)) Kᶜ ≤ ε
      rw [Measure.map_apply (measurable_profileAt η a t (Ts n)) hK.measurableSet.compl,
        ← ofReal_measureReal (measure_ne_top _ _)]
      exact (ENNReal.ofReal_le_ofReal (hKr n)).trans hr
    have compact := isCompact_closure_of_isTightMeasureSet tight
    obtain ⟨ν, _, hν⟩ := compact.ultrafilter_le_nhds (𝒰.map ρ) (by
      rw [le_principal_iff]
      exact Filter.univ_mem' fun n => subset_closure ⟨n, rfl⟩)
    have limν : Tendsto ρ (𝒰 : Filter ℕ) (𝓝 ν) := hν
    have fdd := hasFdd_of_tendsto (η := η) (a := a) (A := A) hA (h₀ := h₀) hconv ht hTs h𝒰
      (ρ := ρ) (fun _ => rfl) (ν := ν)
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 limν)
    have : ν = ν₀ := by
      refine Subtype.ext (eq_of_below fun m x hx c => ?_)
      obtain ⟨Ω, _, P, W, _, hW⟩ := exists_isBrownianReal
      change (ν : Measure C(ℝ, ℝ)).real (below x c) = μ.real (below x c)
      rw [fdd Ω P W hW m x hx c, hμ Ω P W hW m x hx c]
    rwa [this] at limν
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 lim f

/-! ## The kernels -/

theorem isProbabilityMeasure_dirac' : IsProbabilityMeasure (Measure.dirac (0 : C(ℝ, ℝ))) :=
  inferInstance

/-- The law of the KPZ fixed point at the time `t` from `h`. -/
noncomputable def kpzLaw (t : ℝ) (h : C(ℝ, ℝ)) : Measure C(ℝ, ℝ) :=
  open Classical in
  if H : ∃ μ : Measure C(ℝ, ℝ), IsProbabilityMeasure μ ∧ HasFdd t h μ then H.choose
  else Measure.dirac 0

instance (t : ℝ) (h : C(ℝ, ℝ)) : IsProbabilityMeasure (kpzLaw t h) := by
  unfold kpzLaw
  split_ifs with H
  · exact H.choose_spec.1
  · infer_instance

theorem hasFdd_kpzLaw (htight : TightAt Bridge.tasep) {t : ℝ} (ht : 0 < t) {h : C(ℝ, ℝ)}
    (hg : LinearGrowth h) : HasFdd t h (kpzLaw t h) := by
  have H := exists_limitLaw htight h.continuous hg ht
  unfold kpzLaw
  rw [dif_pos H]
  exact H.choose_spec.2

set_option maxHeartbeats 1600000 in
/-- The law depends continuously on the start, as long as the growth is bounded. -/
theorem continuous_kpzLaw (htight : TightAt Bridge.tasep) {t : ℝ} (ht : 0 < t) {A : ℝ}
    (hA : 0 ≤ A) (f : C(ℝ, ℝ) →ᵇ ℝ) :
    Continuous fun h => ∫ g, f g ∂(kpzLaw t (clip A h)) := by
  refine continuous_iff_seqContinuous.2 fun hs h₁ hlim => ?_
  set u : ℕ → C(ℝ, ℝ) := fun n => clip A (hs n) with hu
  set v : C(ℝ, ℝ) := clip A h₁ with hv
  have uv : Tendsto u atTop (𝓝 v) := ((continuous_clip A).tendsto h₁).comp hlim
  have ub : ∀ n x, |u n x| ≤ A * (1 + |x|) := fun n x => clip_mem hA (hs n) x
  have vb : ∀ x, |v x| ≤ A * (1 + |x|) := fun x => clip_mem hA h₁ x
  change Tendsto (fun n => ∫ g, f g ∂(kpzLaw t (u n))) atTop (𝓝 (∫ g, f g ∂(kpzLaw t v)))
  -- approximations of the starts
  have ap : ∀ w : C(ℝ, ℝ), (∀ x, |w x| ≤ A * (1 + |x|)) → ∃ (η : ℝ → Config) (a : ℝ → ℤ),
      (∀ T, Even (a T)) ∧ (∀ᶠ T in atTop, ∀ X,
        |rescale T 0 (heightOf (η T) (a T)) X| ≤ (A + 3) * (1 + |X|)) ∧
      ∀ R : ℝ, TendstoUniformlyOn (fun T => rescale T 0 (heightOf (η T) (a T)))
        (fun z => -w z) atTop (Icc (-R) R) := fun w hw =>
    exists_approx_config (h₀ := fun z => -w z) w.continuous.neg hA
      (fun x => by rw [abs_neg]; exact hw x)
  choose η a ha hb hc using fun n => ap (u n) (ub n)
  -- times at which the approximations are good
  have pick : ∀ (n : ℕ) (b : ℝ), ∃ T, b ≤ T ∧ (∀ T' ≥ T,
        (∀ X, |rescale T' 0 (heightOf (η n T') (a n T')) X| ≤ (A + 3) * (1 + |X|)) ∧
        ∀ x ∈ Icc (-(n : ℝ)) n, |rescale T' 0 (heightOf (η n T') (a n T')) x - -(u n x)|
          < 1 / ((n : ℝ) + 1)) ∧
      |∫ ω, f (profileAt (η n) (a n) t T ω) ∂(clockLaw ℤ) - ∫ g, f g ∂(kpzLaw t (u n))|
        < 1 / ((n : ℝ) + 1) := by
    intro n b
    have good : ∀ᶠ T' in atTop,
        (∀ X, |rescale T' 0 (heightOf (η n T') (a n T')) X| ≤ (A + 3) * (1 + |X|)) ∧
        ∀ x ∈ Icc (-(n : ℝ)) n, |rescale T' 0 (heightOf (η n T') (a n T')) x - -(u n x)|
          < 1 / ((n : ℝ) + 1) := by
      refine (hb n).and ?_
      have h1 := Metric.tendstoUniformlyOn_iff.1 (hc n n) (1 / ((n : ℝ) + 1)) (by positivity)
      refine h1.mono fun T hT x hx => ?_
      have := hT x hx
      rwa [Real.dist_eq, abs_sub_comm] at this
    obtain ⟨T0, hT0⟩ := eventually_atTop.1 good
    have fdd : HasFdd t (fun z => -(⟨fun z => -(u n) z, (u n).continuous.neg⟩ : C(ℝ, ℝ)) z)
        (kpzLaw t (u n)) := by
      have e : (fun z => -(⟨fun z => -(u n) z, (u n).continuous.neg⟩ : C(ℝ, ℝ)) z) = u n := by
        funext z
        exact neg_neg _
      rw [e]
      exact hasFdd_kpzLaw htight ht ⟨A, ub n⟩
    have lim := tendsto_profiles htight (ha n) (hb n)
      (h₀ := ⟨fun z => -(u n) z, (u n).continuous.neg⟩) (hc n) ht fdd
      (Ts := fun k : ℕ => (k : ℝ)) tendsto_natCast_atTop_atTop f
    have h2 := Metric.tendsto_nhds.1 lim (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨k, hk1, hk2⟩ := (h2.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (max b T0))).exists
    refine ⟨k, (le_max_left _ _).trans hk2, fun T' hT' => hT0 T' ?_, ?_⟩
    · exact ((le_max_right _ _).trans hk2).trans hT'
    · rwa [Real.dist_eq] at hk1
  choose Tp hTp1 hTp2 hTp3 using pick
  let Ts : ℕ → ℝ := Nat.rec (Tp 0 0) fun n T => Tp (n + 1) (T + 1)
  have Ts0 : Ts 0 = Tp 0 0 := rfl
  have Tss : ∀ n, Ts (n + 1) = Tp (n + 1) (Ts n + 1) := fun _ => rfl
  have step : ∀ n, Ts n + 1 ≤ Ts (n + 1) := fun n => by rw [Tss]; exact hTp1 _ _
  have mono : StrictMono Ts := strictMono_nat_of_lt_succ fun n =>
    lt_of_lt_of_le (lt_add_one _) (step n)
  have grow : ∀ n : ℕ, Ts 0 + n ≤ Ts n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := step n
      push_cast
      linarith
  have Tsl : Tendsto Ts atTop atTop :=
    tendsto_atTop_mono grow (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have atn : ∀ n, (∀ T' ≥ Ts n,
        (∀ X, |rescale T' 0 (heightOf (η n T') (a n T')) X| ≤ (A + 3) * (1 + |X|)) ∧
        ∀ x ∈ Icc (-(n : ℝ)) n, |rescale T' 0 (heightOf (η n T') (a n T')) x - -(u n x)|
          < 1 / ((n : ℝ) + 1)) ∧
      |∫ ω, f (profileAt (η n) (a n) t (Ts n) ω) ∂(clockLaw ℤ) - ∫ g, f g ∂(kpzLaw t (u n))|
        < 1 / ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero => exact ⟨hTp2 0 0, hTp3 0 0⟩
    | succ n => exact ⟨hTp2 (n + 1) (Ts n + 1), hTp3 (n + 1) (Ts n + 1)⟩
  -- the glued approximation
  have ex : ∀ T : ℝ, ∃ n : ℕ, T < Ts (n + 1) := by
    intro T
    obtain ⟨n, hn⟩ := (Tsl.eventually_gt_atTop T).exists
    exact ⟨n, hn.trans (mono (Nat.lt_succ_self _))⟩
  classical
  set ix : ℝ → ℕ := fun T => Nat.find (ex T) with hix
  have ix_at : ∀ n, ix (Ts n) = n := by
    intro n
    refine (Nat.find_eq_iff _).2 ⟨mono (Nat.lt_succ_self _), fun m hm => not_lt.2 ?_⟩
    exact mono.monotone (Nat.succ_le_of_lt hm)
  have ix_le : ∀ T, Ts 0 ≤ T → Ts (ix T) ≤ T := by
    intro T hT
    rcases h : ix T with _ | m
    · exact hT
    have := Nat.find_min (ex T) (show m < Nat.find (ex T) by
      change m < ix T
      omega)
    exact not_lt.1 this
  have ix_top : ∀ N, ∀ᶠ T in atTop, N ≤ ix T := by
    intro N
    filter_upwards [eventually_ge_atTop (Ts N)] with T hT
    by_contra c
    have h1 := Nat.find_spec (ex T)
    have h2 : Ts (ix T + 1) ≤ Ts N := mono.monotone (by omega)
    exact absurd (h1.trans_le h2) (not_lt.2 hT)
  set η' : ℝ → Config := fun T => η (ix T) T with hη'
  set a' : ℝ → ℤ := fun T => a (ix T) T with ha'
  have hb' : ∀ᶠ T in atTop, ∀ X,
      |rescale T 0 (heightOf (η' T) (a' T)) X| ≤ (A + 3) * (1 + |X|) := by
    filter_upwards [eventually_ge_atTop (Ts 0)] with T hT
    exact ((atn (ix T)).1 T (ix_le T hT)).1
  have hc' : ∀ R : ℝ, TendstoUniformlyOn (fun T => rescale T 0 (heightOf (η' T) (a' T)))
      (⟨fun z => -v z, v.continuous.neg⟩ : C(ℝ, ℝ)) atTop (Icc (-R) R) := by
    intro R
    refine Metric.tendstoUniformlyOn_iff.2 fun e he => ?_
    have unif : TendstoUniformlyOn (fun n x => u n x) v atTop (Icc (-R) R) :=
      (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 uv) _ isCompact_Icc
    obtain ⟨N1, hN1⟩ := eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.1 unif (e / 2) (by positivity))
    obtain ⟨N2, hN2⟩ := exists_nat_gt (max R (2 / e))
    filter_upwards [ix_top (max N1 N2), eventually_ge_atTop (Ts 0)] with T h1 h2 x hx
    have hn : (N2 : ℝ) ≤ ix T := by exact_mod_cast le_trans (le_max_right _ _) h1
    have hR : R < ix T := ((le_max_left _ _).trans_lt hN2).trans_le hn
    have h3 := ((atn (ix T)).1 T (ix_le T h2)).2 x
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h4 := hN1 (ix T) (le_trans (le_max_left _ _) h1) x hx
    have h5 : 1 / ((ix T : ℝ) + 1) < e / 2 := by
      have h6 : 2 / e < ix T := ((le_max_right _ _).trans_lt hN2).trans_le hn
      rw [div_lt_iff₀ he] at h6
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    rw [Real.dist_eq] at h4 ⊢
    change |-v x - rescale T 0 (heightOf (η (ix T) T) (a (ix T) T)) x| < e
    have t1 := abs_sub_le (-v x) (-(u (ix T) x)) (rescale T 0 (heightOf (η (ix T) T) (a (ix T) T)) x)
    have t2 : |-v x - -(u (ix T) x)| = |v x - u (ix T) x| := by
      rw [neg_sub_neg, abs_sub_comm]
    rw [t2, abs_sub_comm (-(u (ix T) x))] at t1
    linarith
  have fdd : HasFdd t (fun z => -(⟨fun z => -v z, v.continuous.neg⟩ : C(ℝ, ℝ)) z)
      (kpzLaw t v) := by
    have e : (fun z => -(⟨fun z => -v z, v.continuous.neg⟩ : C(ℝ, ℝ)) z) = v := by
      funext z
      exact neg_neg _
    rw [e]
    exact hasFdd_kpzLaw htight ht ⟨A, vb⟩
  have lim := tendsto_profiles htight (η := η') (a := a') (fun T => ha (ix T) T) hb'
    (h₀ := ⟨fun z => -v z, v.continuous.neg⟩) hc' ht fdd (Ts := Ts) Tsl f
  have diff : Tendsto (fun n => (∫ g, f g ∂(kpzLaw t (u n)))
      - ∫ ω, f (profileAt η' a' t (Ts n) ω) ∂(clockLaw ℤ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have e : ∀ ω, profileAt η' a' t (Ts n) ω = profileAt (η n) (a n) t (Ts n) ω := by
      intro ω
      unfold profileAt
      simp only [hη', ha', ix_at]
    simp only [e]
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (atn n).2.le
  have := diff.add lim
  rw [zero_add] at this
  exact this.congr fun n => sub_add_cancel _ _

/-- The starts of linear growth. -/
theorem measurableSet_linearGrowth : MeasurableSet {h : C(ℝ, ℝ) | LinearGrowth h} := by
  have e : {h : C(ℝ, ℝ) | LinearGrowth h} = ⋃ n : ℕ, bounded n := by
    ext h
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨A, hA⟩
      obtain ⟨n, hn⟩ := exists_nat_gt A
      exact ⟨n, fun x => (hA x).trans (mul_le_mul_of_nonneg_right hn.le (by positivity))⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, hn⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => (isClosed_bounded _).measurableSet

/-- **The KPZ fixed point exists**, given tightness of TASEP at one time. -/
theorem kpzExists_of_tightAt (htight : TightAt Bridge.tasep) : KPZExists := by
  refine ⟨?_, exists_isBrownianReal, exists_isBrownianLaw⟩
  classical
  -- the kernel for one time
  have one : ∀ t : ℝ, 0 < t → ∃ κ : Kernel C(ℝ, ℝ) C(ℝ, ℝ), IsKPZKernel t κ := by
    intro t ht
    set ν : C(ℝ, ℝ) → Measure C(ℝ, ℝ) := fun h =>
      if LinearGrowth h then kpzLaw t h else Measure.dirac 0 with hν
    have hprob : ∀ h, IsProbabilityMeasure (ν h) := by
      intro h
      simp only [hν]
      split_ifs <;> infer_instance
    have integ : ∀ f : C(ℝ, ℝ) →ᵇ ℝ, Measurable fun h => ∫ g, f g ∂(ν h) := by
      intro f
      have m1 : Measurable fun h => ∫ g, f g ∂(kpzLaw t (h : C(ℝ, ℝ)))
          * (if LinearGrowth h then (1 : ℝ) else 0) := by
        refine measurable_of_tendsto_metrizable
          (f := fun n : ℕ => fun h : C(ℝ, ℝ) => (∫ g, f g ∂(kpzLaw t (clip n h)))
            * (if LinearGrowth h then (1 : ℝ) else 0)) (fun n => ?_) (tendsto_pi_nhds.2 fun h => ?_)
        · exact (continuous_kpzLaw htight ht (Nat.cast_nonneg n) f).measurable.mul
            (Measurable.ite measurableSet_linearGrowth measurable_const measurable_const)
        by_cases hg : LinearGrowth h
        swap
        · simp only [if_neg hg, mul_zero]
          exact tendsto_const_nhds
        obtain ⟨A, hA⟩ := hg
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop A] with n hn
        have : clip n h = h := clip_eq fun x =>
          (hA x).trans (mul_le_mul_of_nonneg_right hn (by positivity))
        rw [this]
      have e : (fun h => ∫ g, f g ∂(ν h)) = fun h =>
          ∫ g, f g ∂(kpzLaw t h) * (if LinearGrowth h then (1 : ℝ) else 0)
          + f 0 * (1 - if LinearGrowth h then (1 : ℝ) else 0) := by
        funext h
        simp only [hν]
        split_ifs
        · ring
        · rw [integral_dirac]
          ring
      rw [e]
      have ind : Measurable fun h : C(ℝ, ℝ) => if LinearGrowth h then (1 : ℝ) else 0 :=
        Measurable.ite measurableSet_linearGrowth measurable_const measurable_const
      exact m1.add (measurable_const.mul (measurable_const.sub ind))
    have meas : Measurable ν := by
      refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
        (S := {s : Set C(ℝ, ℝ) | IsClosed s}) ?_ isPiSystem_isClosed fun s hs => ?_
      · rw [BorelSpace.measurable_eq (α := C(ℝ, ℝ))]
        exact borel_eq_generateFrom_isClosed
      have hs' : IsClosed s := hs
      letI : MetricSpace C(ℝ, ℝ) := TopologicalSpace.metrizableSpaceMetric C(ℝ, ℝ)
      have lim : ∀ h, Tendsto (fun n : ℕ => ∫⁻ g, (hs'.apprSeq n g : ℝ≥0∞) ∂(ν h)) atTop
          (𝓝 (ν h s)) := fun h =>
        HasOuterApproxClosed.tendsto_lintegral_apprSeq hs' (ν h)
      refine measurable_of_tendsto_metrizable (fun n => ?_) (tendsto_pi_nhds.2 lim)
      set f : C(ℝ, ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun g => (hs'.apprSeq n g : ℝ))
        (NNReal.continuous_coe.comp (hs'.apprSeq n).continuous) 1
        (fun g => by
          rw [Real.norm_eq_abs, NNReal.abs_eq]
          exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hs' n g) with hf
      have e : (fun h => ∫⁻ g, (hs'.apprSeq n g : ℝ≥0∞) ∂(ν h))
          = fun h => ENNReal.ofReal (∫ g, f g ∂(ν h)) := by
        funext h
        have := hprob h
        rw [ofReal_integral_eq_lintegral_ofReal (f.integrable (ν h))
          (ae_of_all _ fun g => (hs'.apprSeq n g).coe_nonneg)]
        exact lintegral_congr fun g => (ENNReal.ofReal_coe_nnreal).symm
      rw [e]
      exact ENNReal.measurable_ofReal.comp (integ f)
    refine ⟨⟨ν, meas⟩, ⟨⟨hprob⟩, fun h hg Ω _ P _ W hW m x hx c => ?_⟩⟩
    have e : ν h = kpzLaw t h := if_pos hg
    change (ν h (below x c)).toReal = _
    rw [e]
    exact hasFdd_kpzLaw htight ht hg Ω P W hW m x hx c
  choose κ hκ using one
  refine ⟨fun t => if ht : 0 < t then κ t ht else 0, fun t ht => ?_⟩
  simp only [dif_pos ht]
  exact hκ t ht

end FiniteRangeExclusion.Tasep
