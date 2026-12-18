import GroupApproximation.KExclusion.Price.Boxes
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Clocks with another rate

`rateLaw r` is the law of independent clocks that ring at the rate `r`, for `r ≥ 0`; for `r = 1` it
is `blockLaw`.

* `integral_best_rate`: every place `x` has a price `A x` at the time zero.  With the clocks in a
  finite set `s`, the least prices at *all* places at the time `n` have the law of the prices that
  the rule `pay` makes in the time `r * n` with clocks of rate one.
* `map_price_rate`: the price from `x` to `y` in `n` units of time with clocks of the rate `r` has
  the law of the price in `n'` units of time with clocks of rate one, if `r * n = n'`.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology
open scoped ENNReal Nat BoundedContinuousFunction

namespace GroupApproximation.KExclusion.Price

open Growth Growth.Rings
open Growth.Line (Reading field poissonClock rates)

variable {a b r : ℝ} {A : ℤ → ℝ}

/-! ### The law of the clocks -/

/-- The intensity of a clock with the rate `r` in one unit of time. -/
noncomputable def unitRate (r : ℝ) : Measure ℝ :=
  ENNReal.ofReal r • volume.restrict (Set.Ioc (0 : ℝ) 1)

instance isFiniteMeasure_unitRate (r : ℝ) : IsFiniteMeasure (unitRate r) := by
  constructor
  rw [unitRate, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The law of independent clocks with the rate `r`, in units of time. -/
noncomputable def rateLaw (r : ℝ) : Measure Blocks :=
  field fun _ : ℤ × ℕ ↦ unitRate r

instance isProbabilityMeasure_rateLaw (r : ℝ) : IsProbabilityMeasure (rateLaw r) := by
  unfold rateLaw
  infer_instance

theorem rateLaw_one : rateLaw 1 = blockLaw := by
  have h : unitRate 1 = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    unfold unitRate
    rw [ENNReal.ofReal_one, one_smul]
  unfold rateLaw blockLaw
  rw [h]

/-- Counted from the beginning of each unit of time, clocks with the rate `r` have the law
`rateLaw r`. -/
theorem map_blocks_rate (r : ℝ) : (field (rates fun _ : ℤ ↦ r)).map blocks = rateLaw r := by
  have h0 : ∀ e : ℤ × ℕ, (rates (fun _ : ℤ ↦ r) e).map (fun v ↦ v - (e.2 : ℝ)) = unitRate r := by
    intro e
    have h1 : rates (fun _ : ℤ ↦ r) e =
        ENNReal.ofReal r • volume.restrict (Set.Ioc (e.2 : ℝ) (e.2 + 1)) := by
      unfold rates
      rw [Nat.cast_add, Nat.cast_one]
    rw [h1, Measure.map_smul, map_unit]
    rfl
  have h1 : ∀ e : ℤ × ℕ, (poissonClock (rates (fun _ : ℤ ↦ r) e)).map
      (fun q : Reading ↦ (⟨q.1, fun j ↦ q.2 j - (e.2 : ℝ)⟩ : Reading)) =
        poissonClock (unitRate r) := fun e ↦
    (map_poissonClock _ (measurable_sub_nat e.2)).trans (congrArg poissonClock (h0 e))
  have h2 : field (rates fun _ : ℤ ↦ r) =
      Measure.infinitePi fun e : ℤ × ℕ ↦ poissonClock (rates (fun _ : ℤ ↦ r) e) := rfl
  rw [h2]
  refine (Measure.infinitePi_map_pi _ (f := fun (e : ℤ × ℕ) (q : Reading) ↦
    (⟨q.1, fun j ↦ q.2 j - (e.2 : ℝ)⟩ : Reading)) fun e ↦
      measurable_retime (measurable_sub_nat e.2)).trans ?_
  exact congrArg Measure.infinitePi (funext h1)

/-! ### Rings at another rate -/

/-- The rule for prices, with clocks that ring at the rate `r`. -/
noncomputable def pricesAt (a b r : ℝ) (s : Finset ℤ) : Rings (ℤ → ℝ) s where
  rate _ := r
  move i A := pay a b i A

/-- **Another rate is another time.** -/
theorem semi_pricesAt (a b r : ℝ) (s : Finset ℤ) (t : ℝ) (f : (ℤ → ℝ) → ℝ) (A : ℤ → ℝ) :
    (pricesAt a b r s).semi t f A = (prices a b s).semi (r * t) f A := by
  have hw : ∀ l : List s, (pricesAt a b r s).weight t l = (prices a b s).weight (r * t) l := by
    intro l
    have e1 : ∑ _i : s, r = r * ∑ _i : s, (1 : ℝ) := by
      rw [Finset.mul_sum]
      simp only [mul_one]
    have e2 : (l.map fun _ : s ↦ r).prod = r ^ l.length := by simp
    have e3 : (l.map fun _ : s ↦ (1 : ℝ)).prod = 1 := by simp
    have e4 : t * (r * ∑ _i : s, (1 : ℝ)) = r * t * ∑ _i : s, (1 : ℝ) := by ring
    change Real.exp (-(t * ∑ _i : s, r)) * (t ^ l.length / (l.length ! : ℝ)) *
      (l.map fun _ : s ↦ r).prod = Real.exp (-(r * t * ∑ _i : s, (1 : ℝ))) *
        ((r * t) ^ l.length / (l.length ! : ℝ)) * (l.map fun _ : s ↦ (1 : ℝ)).prod
    rw [e1, e2, e3, e4, mul_pow]
    ring
  unfold Rings.semi
  refine tsum_congr fun l ↦ ?_
  rw [hw l]
  rfl

/-- **The least prices at all places at the time `n`**, with the clocks in `s` and the rate `r`. -/
theorem integral_best_rate (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : Fair a b A)
    (hA0 : ∀ z, 0 ≤ A z) (s : Finset ℤ) (n : ℕ) {f : (ℤ → ℝ) → ℝ} (hfm : Measurable f)
    (hf : (prices a b s).Tame f) :
    ∫ ω, f (fun z ↦ best a b A (hush (columns s) ω) n z) ∂rateLaw r =
      (prices a b s).semi (r * n) f A := by
  have h1 : Measurable fun ω : Blocks ↦ f (fun z ↦ best a b A (hush (columns s) ω) n z) :=
    hfm.comp (measurable_pi_iff.2 fun z ↦
      (measurable_best a b A n z).comp (measurable_hush (columns s)))
  have hq : ∀ _ : ℤ, (0 : ℝ) ≤ r := fun _ ↦ hr
  obtain ⟨L, hL⟩ := Growth.Line.exists_record hq s n
  have h2 : ∀ᵐ ω ∂field (rates fun _ : ℤ ↦ r),
      f (fun z ↦ best a b A (hush (columns s) (blocks ω)) n z) =
        f ((pricesAt a b r s).run A (L ((n : ℝ), true) ω)) := by
    filter_upwards [Growth.Line.ae_simple_rates fun _ : ℤ ↦ r,
      Growth.Line.ae_rates_mem fun _ : ℤ ↦ r] with ω g3 g4
    refine congrArg f (funext fun z ↦ ?_)
    have g5 := ofReal_state ha hb (⟨hL, g3, g4⟩ : Recorded n L ω) hA hA0 n le_rfl z
    have g6 : best a b A (hush (columns s) (blocks ω)) n z = state a b A L ω ((n : ℝ), true) z := by
      unfold best
      rw [← g5]
      exact ENNReal.toReal_ofReal (state_nonneg hA hA0 L ω _ z)
    exact g6
  have h3 : ∫ ω, f (fun z ↦ best a b A (hush (columns s) ω) n z) ∂rateLaw r =
      ∫ ω, f (fun z ↦ best a b A (hush (columns s) (blocks ω)) n z)
        ∂field (rates fun _ : ℤ ↦ r) := by
    rw [← map_blocks_rate]
    exact integral_map measurable_blocks.aemeasurable h1.aestronglyMeasurable
  have h4 : ∫ ω, f ((pricesAt a b r s).run A (L ((n : ℝ), true) ω)) ∂field (rates fun _ : ℤ ↦ r) =
      (pricesAt a b r s).semi n f A :=
    hL.mean hq (Nat.cast_nonneg n) le_rfl (R := pricesAt a b r s) (fun _ ↦ rfl) hf A
  exact h3.trans ((integral_congr_ae h2).trans (h4.trans (semi_pricesAt a b r s n f A)))

/-- The same for clocks of rate one. -/
theorem integral_best_all (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : Fair a b A) (hA0 : ∀ z, 0 ≤ A z)
    (s : Finset ℤ) (n : ℕ) {f : (ℤ → ℝ) → ℝ} (hfm : Measurable f)
    (hf : (prices a b s).Tame f) :
    ∫ ω, f (fun z ↦ best a b A (hush (columns s) ω) n z) ∂blockLaw =
      (prices a b s).semi n f A := by
  have h1 := integral_best_rate zero_le_one ha hb hA hA0 s n hfm hf
  rwa [rateLaw_one, one_mul] at h1

/-! ### The price between two places -/

/-- In large boxes the price has nearly the right law. -/
theorem tendsto_semi_rate (hr : 0 ≤ r) (ha : 0 < a) (hb : 0 < b) (n : ℕ) (x y : ℤ) (G : ℝ →ᵇ ℝ) :
    Tendsto (fun R : ℕ ↦ (prices a b (wide R)).semi (r * n) (fun B ↦ G (B y)) (toll a b x)) atTop
      (𝓝 (∫ ω, G (price a b Set.univ ω 0 n x y) ∂rateLaw r)) := by
  have hG : ∀ v, |G v| ≤ ‖G‖ := fun v ↦ by
    rw [← Real.norm_eq_abs]
    exact G.norm_coe_le_norm v
  have h1 : ∀ R : ℕ, ∫ ω, G (price a b Set.univ (hush (columns (wide R)) ω) 0 n x y) ∂rateLaw r =
      (prices a b (wide R)).semi (r * n) (fun B ↦ G (B y)) (toll a b x) := by
    intro R
    have h2 := integral_best_rate hr ha.le hb.le (fair_toll ha.le hb.le x)
      (toll_nonneg ha.le hb.le x) (wide R) n (f := fun B ↦ G (B y))
      (G.continuous.measurable.comp (measurable_pi_apply y))
      (Rings.tame_of_bounded fun B ↦ hG (B y))
    simp only [best_toll ha.le hb.le] at h2
    exact h2
  have h3 : Tendsto (fun R : ℕ ↦
      ∫ ω, G (price a b Set.univ (hush (columns (wide R)) ω) 0 n x y) ∂rateLaw r) atTop
        (𝓝 (∫ ω, G (price a b Set.univ ω 0 n x y) ∂rateLaw r)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖G‖) (fun R ↦ ?_)
      (integrable_const _) (fun R ↦ ae_of_all _ fun ω ↦ G.norm_coe_le_norm _)
      (ae_of_all _ fun ω ↦ ?_)
    · have h4 : Measurable fun ω : Blocks ↦
          G (price a b Set.univ (hush (columns (wide R)) ω) 0 n x y) :=
        G.continuous.measurable.comp
          ((measurable_price a b Set.univ 0 n x y).comp (measurable_hush _))
      exact h4.aestronglyMeasurable
    · exact tendsto_const_nhds.congr' ((eventually_price_hush ha hb ω n x y).mono fun R hR ↦
        congrArg G hR.symm)
  simp only [h1] at h3
  exact h3

/-- **Clocks of the rate `r` for `n` units of time are like clocks of rate one for `r * n` units.**
-/
theorem map_price_rate (hr : 0 ≤ r) (ha : 0 < a) (hb : 0 < b) {n n' : ℕ}
    (h : r * (n : ℝ) = (n' : ℝ)) (x y : ℤ) :
    (rateLaw r).map (fun ω ↦ price a b Set.univ ω 0 n x y) =
      blockLaw.map fun ω ↦ price a b Set.univ ω 0 n' x y := by
  have m1 := measurable_price a b Set.univ 0 n x y
  have m2 := measurable_price a b Set.univ 0 n' x y
  haveI : IsProbabilityMeasure ((rateLaw r).map fun ω ↦ price a b Set.univ ω 0 n x y) :=
    Measure.isProbabilityMeasure_map m1.aemeasurable
  haveI : IsProbabilityMeasure (blockLaw.map fun ω ↦ price a b Set.univ ω 0 n' x y) :=
    Measure.isProbabilityMeasure_map m2.aemeasurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun G ↦ ?_
  rw [integral_map m1.aemeasurable G.continuous.measurable.aestronglyMeasurable,
    integral_map m2.aemeasurable G.continuous.measurable.aestronglyMeasurable]
  have h1 := tendsto_semi_rate hr ha hb n x y G
  have h2 := tendsto_semi_rate zero_le_one ha hb n' x y G
  rw [rateLaw_one, one_mul] at h2
  rw [h] at h1
  exact tendsto_nhds_unique h1 h2

end GroupApproximation.KExclusion.Price
