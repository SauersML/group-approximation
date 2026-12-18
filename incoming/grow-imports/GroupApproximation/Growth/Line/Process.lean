import Mathlib.MeasureTheory.Function.Floor
import GroupApproximation.Growth.Frame.Statement
import GroupApproximation.Growth.Line.Continuation
import GroupApproximation.Growth.Line.Powers
import GroupApproximation.Growth.Line.States

/-!
# A process on the line: the derivative of its means

Let `X` be a process on the line that grows by the rule (`GrowsFrom`), and let `Z` be a product of
functions of few heights at times up to `σ`.

* `measurable_path`: a function of few heights along `X` is measurable in time and chance together.
* `mean_sub`: for `σ ≤ s ≤ t` the mean of `Z * G (X t)` minus that of `Z * G (X s)` is the integral
  from `s` to `t` of the mean of `Z * (generator of G) (X r)`.
* `hasDerivWithinAt_mean`: so the derivative in time puts the generator before `G`.
* `exists_list`: `lineChain` has this form in its last interval of time.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace GroupApproximation.Growth.Line

universe u

theorem Sees.measurable {S : Finset ℤ} {F : Front → ℝ} (hF : Sees S F) : Measurable F :=
  measurable_of_sites hF

/-- The times `(⌊r * (n + 1)⌋₊ + 1) / (n + 1)` tend to `r` from the right. -/
theorem tendsto_grid (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ (((⌊(t : ℝ) * (n + 1)⌋₊ : ℝ) + 1) / (n + 1)).toNNReal) atTop (𝓝[>] t) := by
  have h1 : ∀ n : ℕ, (t : ℝ) < ((⌊(t : ℝ) * (n + 1)⌋₊ : ℝ) + 1) / (n + 1) := fun n ↦ by
    rw [lt_div_iff₀ (by positivity)]
    exact Nat.lt_floor_add_one _
  have h2 : ∀ n : ℕ, ((⌊(t : ℝ) * (n + 1)⌋₊ : ℝ) + 1) / (n + 1) ≤ t + 1 / ((n : ℝ) + 1) := fun n ↦ by
    rw [add_div]
    refine add_le_add ?_ le_rfl
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have h3 : Tendsto (fun n : ℕ ↦ ((⌊(t : ℝ) * (n + 1)⌋₊ : ℝ) + 1) / ((n : ℝ) + 1)) atTop
      (𝓝 (t : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n ↦ (h1 n).le) h2
    have h4 : Tendsto (fun n : ℕ ↦ (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 ((t : ℝ) + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at h4
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
  · have h5 := (continuous_real_toNNReal.tendsto (t : ℝ)).comp h3
    rw [Real.toNNReal_coe] at h5
    exact h5
  · exact Real.lt_toNNReal_iff_coe_lt.2 (h1 n)

/-! ### Several times along a path -/

section Path

variable {Ω : Type u}

/-- The product of functions at earlier times. -/
def past (X : ℝ≥0 → Ω → Front) (L : List ((Front → ℝ) × ℝ≥0)) (ω : Ω) : ℝ :=
  (L.map fun g ↦ g.1 (X g.2 ω)).prod

theorem past_cons (X : ℝ≥0 → Ω → Front) (g : (Front → ℝ) × ℝ≥0) (L : List ((Front → ℝ) × ℝ≥0))
    (ω : Ω) : past X (g :: L) ω = g.1 (X g.2 ω) * past X L ω := by
  rw [past, List.map_cons, List.prod_cons, past]

theorem abs_past_le {X : ℝ≥0 → Ω → Front} {B : ℝ} (hB : 0 ≤ B) (L : List ((Front → ℝ) × ℝ≥0))
    (hL : ∀ g ∈ L, ∀ h, |g.1 h| ≤ B) (ω : Ω) : |past X L ω| ≤ B ^ L.length := by
  induction L with
  | nil => simp [past]
  | cons g L ih =>
    rw [past_cons, abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hL g List.mem_cons_self _)
      (ih fun g' hg' ↦ hL g' (List.mem_cons_of_mem _ hg')) (abs_nonneg _) hB

/-- In its last interval of time `lineChain` is a function of the front at the end, times a past that
does not depend on this interval. -/
theorem exists_list (X : ℝ≥0 → Ω → Front) (F : Front → ℝ) : ∀ (l : List ((Front → ℝ) × ℝ)) (s : ℝ),
    0 ≤ s → (∀ g ∈ l, 0 ≤ g.2) → ∃ (L : List ((Front → ℝ) × ℝ≥0)) (σ : ℝ), s ≤ σ ∧
      L.length = l.length + 1 ∧ (∀ g ∈ L, g.1 ∈ F :: l.map Prod.fst ∧ (g.2 : ℝ) ≤ σ) ∧
      ∀ (t : ℝ) (G : Front → ℝ) (ω : Ω),
        lineChain X s (l ++ [(F, t)]) G ω = past X L ω * G (X (σ + t).toNNReal ω)
  | [], s, hs, _ => by
    refine ⟨[(F, s.toNNReal)], s, le_rfl, rfl, fun g hg ↦ ?_, fun t G ω ↦ ?_⟩
    · rw [List.mem_singleton.1 hg]
      exact ⟨List.mem_cons_self, (Real.coe_toNNReal s hs).le⟩
    · rw [past_cons, past, List.map_nil, List.prod_nil, mul_one]
      rfl
  | (F', s') :: l, s, hs, hl => by
    have h1 : 0 ≤ s' := hl (F', s') List.mem_cons_self
    obtain ⟨L, σ, h2, h3, h4, h5⟩ := exists_list X F l (s + s') (add_nonneg hs h1)
      fun g hg ↦ hl g (List.mem_cons_of_mem _ hg)
    refine ⟨(F', s.toNNReal) :: L, σ, (le_add_of_nonneg_right h1).trans h2, ?_, fun g hg ↦ ?_,
      fun t G ω ↦ ?_⟩
    · rw [List.length_cons, h3, List.length_cons]
    · rw [List.map_cons]
      rcases List.mem_cons.1 hg with rfl | hg
      · refine ⟨List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        change (s.toNNReal : ℝ) ≤ σ
        rw [Real.coe_toNNReal s hs]
        exact (le_add_of_nonneg_right h1).trans h2
      · refine ⟨?_, (h4 g hg).2⟩
        rcases List.mem_cons.1 (h4 g hg).1 with h6 | h6
        · rw [h6]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h6)
    · rw [past_cons, mul_assoc, ← h5 t G ω]
      rfl

/-- An interval of time of length zero at the end. -/
theorem lineChain_append_zero (X : ℝ≥0 → Ω → Front) (F G : Front → ℝ) (ω : Ω) :
    ∀ (l : List ((Front → ℝ) × ℝ)) (s : ℝ),
      lineChain X s (l ++ [(F, 0)]) G ω = lineChain X s l (fun h ↦ F h * G h) ω
  | [], s => by
    change F (X s.toNNReal ω) * G (X (s + 0).toNNReal ω) = F (X s.toNNReal ω) * G (X s.toNNReal ω)
    rw [add_zero]
  | (F', s') :: l, s => by
    change F' (X s.toNNReal ω) * lineChain X (s + s') (l ++ [(F, 0)]) G ω =
      F' (X s.toNNReal ω) * lineChain X (s + s') l (fun h ↦ F h * G h) ω
    rw [lineChain_append_zero X F G ω l (s + s')]

end Path

/-! ### The means of the process -/

section Process

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ} {c k : ℝ} {h₀ : Front}
  {X : ℝ≥0 → Ω → Front}

/-- **Functions of few heights along the process are measurable in time and chance together.**  The
paths are constant for a while after every time, so one may replace the time by a slightly later one
with countably many values. -/
theorem measurable_path (hX : GrowsFrom P m c k h₀ X) {S : Finset ℤ} {F : Front → ℝ}
    (hF : Sees S F) : Measurable fun z : ℝ × Ω ↦ F (X z.1.toNNReal z.2) := by
  -- the time as a function `u` of a natural number `v z`
  have h2 : ∀ u : ℕ → ℝ≥0, Measurable fun y : ℕ × Ω ↦ F (X (u y.1) y.2) := fun u ↦
    measurable_from_prod_countable_right fun j ↦ hF.measurable.comp (hX.measurable (u j))
  have h3 : ∀ (u : ℕ → ℝ≥0) (v : ℝ × Ω → ℕ), Measurable v →
      Measurable fun z : ℝ × Ω ↦ F (X (u (v z)) z.2) := fun u v hv ↦ by
    have h4 : Measurable fun z : ℝ × Ω ↦ (v z, z.2) := hv.prodMk measurable_snd
    exact (h2 u).comp h4
  have h5 : ∀ n : ℕ, Measurable fun z : ℝ × Ω ↦ ⌊(z.1.toNNReal : ℝ) * (n + 1)⌋₊ := fun n ↦ by
    have h4 : Measurable fun z : ℝ × Ω ↦ (z.1.toNNReal : ℝ) :=
      (measurable_real_toNNReal.comp measurable_fst).coe_nnreal_real
    exact (h4.mul_const ((n : ℝ) + 1)).nat_floor
  have h1 : ∀ n : ℕ, Measurable fun z : ℝ × Ω ↦
      F (X (((⌊(z.1.toNNReal : ℝ) * (n + 1)⌋₊ : ℝ) + 1) / (n + 1)).toNNReal z.2) := fun n ↦
    h3 (fun j ↦ (((j : ℝ) + 1) / (n + 1)).toNNReal)
      (fun z ↦ ⌊(z.1.toNNReal : ℝ) * (n + 1)⌋₊) (h5 n)
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun z ↦ ?_)
  have h4 : ∀ᶠ s in 𝓝[>] z.1.toNNReal, F (X s z.2) = F (X z.1.toNNReal z.2) := by
    filter_upwards [(eventually_all_finset S).2 fun x _ ↦ hX.right z.2 z.1.toNNReal x] with s hs
    exact hF _ _ hs
  have h6 : ∀ᶠ n : ℕ in atTop, F (X z.1.toNNReal z.2) =
      F (X (((⌊(z.1.toNNReal : ℝ) * (n + 1)⌋₊ : ℝ) + 1) / (n + 1)).toNNReal z.2) :=
    ((tendsto_grid z.1.toNNReal).eventually h4).mono fun _ hn ↦ hn.symm
  exact tendsto_const_nhds.congr' h6

theorem measurable_past (hX : ∀ t, Measurable (X t)) (L : List ((Front → ℝ) × ℝ≥0))
    (hL : ∀ g ∈ L, FewSites g.1) : Measurable (past X L) := by
  induction L with
  | nil =>
    have h1 : past X [] = fun _ ↦ 1 := funext fun _ ↦ by rw [past, List.map_nil, List.prod_nil]
    rw [h1]
    exact measurable_const
  | cons g L ih =>
    obtain ⟨_, S, hS⟩ := hL g List.mem_cons_self
    have h1 : past X (g :: L) = fun ω ↦ g.1 (X g.2 ω) * past X L ω := funext fun ω ↦ past_cons X g L ω
    rw [h1]
    exact ((Sees.measurable hS).comp (hX _)).mul
      (ih fun g' hg' ↦ hL g' (List.mem_cons_of_mem _ hg'))

/-- The mean of the past times a function of the heights at time `t`. -/
noncomputable def mean (P : Measure Ω) (X : ℝ≥0 → Ω → Front) (L : List ((Front → ℝ) × ℝ≥0))
    (G : Front → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, past X L ω * G (X t.toNNReal ω) ∂P

theorem abs_mean_le (hX : GrowsFrom P m c k h₀ X) {L : List ((Front → ℝ) × ℝ≥0)} {D : ℝ}
    (hD : ∀ ω, |past X L ω| ≤ D) {G : Front → ℝ} {C : ℝ} (hG : ∀ h, |G h| ≤ C) (t : ℝ) :
    |mean P X L G t| ≤ D * C := by
  have := hX.prob
  have h1 : ∀ ω, ‖past X L ω * G (X t.toNNReal ω)‖ ≤ D * C := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hD ω) (hG _) (abs_nonneg _) ((abs_nonneg _).trans (hD ω))
  have h2 := norm_integral_le_of_norm_le_const (μ := P) (Eventually.of_forall h1)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h2

/-- **The means of the process follow the generator.** -/
theorem mean_sub (hX : GrowsFrom P m c k h₀ X) {L : List ((Front → ℝ) × ℝ≥0)} {D σ : ℝ}
    (hD : ∀ ω, |past X L ω| ≤ D) (hL : ∀ g ∈ L, FewSites g.1 ∧ (g.2 : ℝ) ≤ σ) {G : Front → ℝ}
    (hG : FewSites G) (hG' : FewSites (lineGen m (1 + c) c k G)) {s t : ℝ} (h0 : 0 ≤ s) (hs : σ ≤ s)
    (hst : s ≤ t) :
    IntervalIntegrable (mean P X L (lineGen m (1 + c) c k G)) volume s t ∧
      mean P X L G t - mean P X L G s = ∫ r in s..t, mean P X L (lineGen m (1 + c) c k G) r := by
  have := hX.prob
  obtain ⟨⟨C, hC⟩, S, hS⟩ := hG
  obtain ⟨⟨C', hC'⟩, S', hS'⟩ := hG'
  have hZ := measurable_past hX.measurable L fun g hg ↦ (hL g hg).1
  have hD0 : ∀ ω : Ω, 0 ≤ D := fun ω ↦ (abs_nonneg _).trans (hD ω)
  -- the integrand on the product of chance and time
  have h1 : Integrable (Function.uncurry fun (ω : Ω) (r : ℝ) ↦
      past X L ω * lineGen m (1 + c) c k G (X r.toNNReal ω)) (P.prod (volume.restrict (Ioc s t))) := by
    refine Integrable.of_bound (C := D * C') ?_ (Eventually.of_forall fun z ↦ ?_)
    · exact ((hZ.comp measurable_fst).mul
        ((measurable_path hX hS').comp measurable_swap)).aestronglyMeasurable
    · change ‖past X L z.1 * lineGen m (1 + c) c k G (X z.2.toNNReal z.1)‖ ≤ D * C'
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hD _) (hC' _) (abs_nonneg _) (hD0 z.1)
  have h2 := integral_integral_swap h1
  have h3 : ∀ r : ℝ, Integrable (fun ω ↦ past X L ω * G (X r.toNNReal ω)) P := fun r ↦ by
    refine Integrable.of_bound (C := D * C) ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact (hZ.mul ((Sees.measurable hS).comp (hX.measurable _))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hD ω) (hC _) (abs_nonneg _) (hD0 ω)
  have h4 : IntervalIntegrable (mean P X L (lineGen m (1 + c) c k G)) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 h1.integral_prod_right
  refine ⟨h4, ?_⟩
  -- the martingale property
  have h5 := hX.martingale G ⟨⟨C, hC⟩, S, hS⟩ s.toNNReal t.toNNReal (Real.toNNReal_le_toNNReal hst) L
    fun g hg ↦ ⟨(hL g hg).1, by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal s h0]
      exact (hL g hg).2.trans hs⟩
  rw [Real.coe_toNNReal s h0, Real.coe_toNNReal t (h0.trans hst)] at h5
  have h6 : ∀ ω, (G (X t.toNNReal ω) - G (X s.toNNReal ω) -
      ∫ r in s..t, lineGen m (1 + c) c k G (X r.toNNReal ω)) *
        (L.map fun g ↦ g.1 (X g.2 ω)).prod =
      past X L ω * G (X t.toNNReal ω) - past X L ω * G (X s.toNNReal ω) -
        ∫ r in Ioc s t, past X L ω * lineGen m (1 + c) c k G (X r.toNNReal ω) := fun ω ↦ by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hst]
    change _ * past X L ω = _
    ring
  have h7 : ∫ ω, (past X L ω * G (X t.toNNReal ω) - past X L ω * G (X s.toNNReal ω) -
      ∫ r in Ioc s t, past X L ω * lineGen m (1 + c) c k G (X r.toNNReal ω)) ∂P = 0 :=
    (integral_congr_ae (Eventually.of_forall h6)).symm.trans h5
  have h8 : ∫ ω, (past X L ω * G (X t.toNNReal ω) - past X L ω * G (X s.toNNReal ω) -
      ∫ r in Ioc s t, past X L ω * lineGen m (1 + c) c k G (X r.toNNReal ω)) ∂P =
      ∫ ω, (past X L ω * G (X t.toNNReal ω) - past X L ω * G (X s.toNNReal ω)) ∂P -
        ∫ ω, (∫ r in Ioc s t, past X L ω * lineGen m (1 + c) c k G (X r.toNNReal ω)) ∂P :=
    integral_sub ((h3 t).sub (h3 s)) h1.integral_prod_left
  have h9 : ∫ ω, (past X L ω * G (X t.toNNReal ω) - past X L ω * G (X s.toNNReal ω)) ∂P =
      mean P X L G t - mean P X L G s := integral_sub (h3 t) (h3 s)
  have h10 : ∫ ω, (∫ r in Ioc s t, past X L ω * lineGen m (1 + c) c k G (X r.toNNReal ω)) ∂P =
      ∫ r in s..t, mean P X L (lineGen m (1 + c) c k G) r := by
    rw [intervalIntegral.integral_of_le hst]
    exact h2
  rw [h8, h9, h10] at h7
  exact sub_eq_zero.1 h7

/-- **The derivative in time of the means of the process.** -/
theorem hasDerivWithinAt_mean (hX : GrowsFrom P m c k h₀ X) {L : List ((Front → ℝ) × ℝ≥0)} {D σ : ℝ}
    (hσ : 0 ≤ σ) (hD : ∀ ω, |past X L ω| ≤ D) (hL : ∀ g ∈ L, FewSites g.1 ∧ (g.2 : ℝ) ≤ σ)
    {G : Front → ℝ} (hG : ∀ n, FewSites ((lineGen m (1 + c) c k)^[n] G)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ mean P X L G (σ + s))
      (mean P X L (lineGen m (1 + c) c k G) (σ + t)) (Ici 0) t := by
  obtain ⟨⟨C, hC⟩, -⟩ := hG 2
  -- both orders of the two times
  have key : ∀ (G : Front → ℝ), FewSites G → FewSites (lineGen m (1 + c) c k G) → ∀ s r : ℝ, σ ≤ s →
      σ ≤ r → IntervalIntegrable (mean P X L (lineGen m (1 + c) c k G)) volume s r ∧
        mean P X L G r - mean P X L G s =
          ∫ x in s..r, mean P X L (lineGen m (1 + c) c k G) x := by
    intro G h1 h2 s r hs hr
    rcases le_total s r with h3 | h3
    · exact mean_sub hX hD hL h1 h2 (hσ.trans hs) hs h3
    · obtain ⟨h4, h5⟩ := mean_sub hX hD hL h1 h2 (hσ.trans hr) hr h3
      refine ⟨h4.symm, ?_⟩
      rw [intervalIntegral.integral_symm, ← h5]
      ring
  -- the mean of the generator changes slowly
  have h1 : ∀ s r : ℝ, σ ≤ s → σ ≤ r →
      |mean P X L (lineGen m (1 + c) c k G) r - mean P X L (lineGen m (1 + c) c k G) s| ≤
        D * C * |r - s| := by
    intro s r hs hr
    have h2 : ∀ x ∈ uIoc s r, ‖mean P X L (lineGen m (1 + c) c k (lineGen m (1 + c) c k G)) x‖ ≤
        D * C := fun x _ ↦ abs_mean_le hX hD hC x
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const h2
    rw [Real.norm_eq_abs] at h3
    rwa [(key (lineGen m (1 + c) c k G) (hG 1) (hG 2) s r hs hr).2]
  refine hasDerivWithinAt_of_quadratic (K := D * C) fun s hs ↦ ?_
  have ht' : σ ≤ σ + t := le_add_of_nonneg_right ht
  have hs' : σ ≤ σ + s := le_add_of_nonneg_right hs
  obtain ⟨h2, h3⟩ := key G (hG 0) (hG 1) (σ + t) (σ + s) ht' hs'
  have h4 : mean P X L G (σ + s) - mean P X L G (σ + t) -
      (s - t) * mean P X L (lineGen m (1 + c) c k G) (σ + t) =
      ∫ x in (σ + t)..(σ + s), (mean P X L (lineGen m (1 + c) c k G) x -
        mean P X L (lineGen m (1 + c) c k G) (σ + t)) := by
    rw [h3, intervalIntegral.integral_sub h2 intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul, add_sub_add_left_eq_sub]
  have hDC : 0 ≤ D * C := (abs_nonneg _).trans (abs_mean_le hX hD hC 0)
  rw [h4]
  have h5 : ∀ x ∈ uIoc (σ + t) (σ + s), ‖mean P X L (lineGen m (1 + c) c k G) x -
      mean P X L (lineGen m (1 + c) c k G) (σ + t)‖ ≤ D * C * |s - t| := by
    intro x hx
    have hx' := uIoc_subset_uIcc hx
    have h6 : |x - (σ + t)| ≤ |σ + s - (σ + t)| := abs_sub_left_of_mem_uIcc hx'
    rw [add_sub_add_left_eq_sub] at h6
    exact (h1 _ _ ht' ((le_inf ht' hs').trans hx'.1)).trans (mul_le_mul_of_nonneg_left h6 hDC)
  have h7 := intervalIntegral.norm_integral_le_of_norm_le_const h5
  rw [add_sub_add_left_eq_sub, Real.norm_eq_abs] at h7
  rwa [pow_two, ← mul_assoc]

end Process

end GroupApproximation.Growth.Line
