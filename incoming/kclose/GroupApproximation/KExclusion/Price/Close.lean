import GroupApproximation.KExclusion.Price.Cone
import GroupApproximation.KExclusion.Price.Moments
import GroupApproximation.KExclusion.Price.Resample
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Prices are close to their means

The price of the best way through `n` units of time differs from its mean by at least `s` with a
probability of at most `C * exp (-(c * s ^ 2 / n))`, for `0 ≤ s ≤ n` (`price_tail`).  The constants
`c > 0` and `C` depend neither on the prices `a`, `b` of the steps nor on the region in which the
way may listen, nor on the two ends.  The numbers `a` and `b` may have any sign.  If a step has a
negative price, though, `price` is not the least price of a way any more, since costs below zero
count as zero in each unit of time.

*Proof.*  The clocks of one unit of time together are one variable, and the `n` units are
independent.  Give one unit new clocks.  A nearly best way for the old clocks is a way for the new
ones, too, and there it pays at most for the rings that it hears in this unit
(`exists_way_price_le`).  It was chosen without the new clocks.  So the number of these rings has
the law of Poisson with the mean one, and a finite mean of its exponential
(`lintegral_eexp_heardOn_le`).  This is what is assumed in `Price/Resample.lean`.
-/

set_option autoImplicit false

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace GroupApproximation.KExclusion.Price

open Growth.Line (Reading lintegral_poissonClock poissonClock ringWeight)

theorem eexp_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    eexp (∑ i ∈ s, u i) = ∏ i ∈ s, eexp (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, eexp_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, eexp_add, ih]

/-! ### One clock -/

/-- The unit of time. -/
noncomputable abbrev unit : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

instance isProbabilityMeasure_unit : IsProbabilityMeasure unit :=
  ⟨unit_univ⟩

/-- The mean of a product over the rings of one clock. -/
theorem lintegral_prod_rings_le {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) {y : ℝ} (hy : 0 ≤ y)
    (h : ∫⁻ t, ψ t ∂unit ≤ ENNReal.ofReal (1 + y)) :
    ∫⁻ r : Reading, ∏ l : Fin r.1, ψ (r.2 l) ∂clock ≤ eexp y := by
  have hy1 : 0 ≤ 1 + y := by linarith
  have h1 : ∀ k : ℕ, ∫⁻ g : Fin k → ℝ, ∏ l : Fin k, ψ (g l) ∂(Measure.pi fun _ ↦ unit) =
      (∫⁻ t, ψ t ∂unit) ^ k := by
    intro k
    have h2 : iIndepFun (fun (l : Fin k) (g : Fin k → ℝ) ↦ ψ (g l)) (Measure.pi fun _ ↦ unit) :=
      iIndepFun_pi (X := fun _ : Fin k ↦ ψ) fun _ ↦ hψ.aemeasurable
    have h3 : ∀ l : Fin k, ∫⁻ g : Fin k → ℝ, ψ (g l) ∂(Measure.pi fun _ ↦ unit) =
        ∫⁻ t, ψ t ∂unit := fun l ↦
      (measurePreserving_eval (fun _ : Fin k ↦ unit) l).lintegral_comp hψ
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
      (fun (l : Fin k) (g : Fin k → ℝ) ↦ ψ (g l)) h2 fun l ↦ hψ.comp (measurable_pi_apply l),
      Finset.prod_congr rfl fun l _ ↦ h3 l, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : HasSum (fun k : ℕ ↦ Real.exp y * (Real.exp (-(1 + y)) * (1 + y) ^ k / (k ! : ℝ)))
      (Real.exp y * 1) := by
    have h3 := hasSum_one_poissonMeasure ⟨1 + y, hy1⟩
    exact h3.mul_left (Real.exp y)
  have h3 : ∀ k : ℕ, 0 ≤ Real.exp y * (Real.exp (-(1 + y)) * (1 + y) ^ k / (k ! : ℝ)) := by
    intro k
    positivity
  have h4 : ∀ k : ℕ, ringWeight unit k * (∫⁻ t, ψ t ∂unit) ^ k ≤
      ENNReal.ofReal (Real.exp y * (Real.exp (-(1 + y)) * (1 + y) ^ k / (k ! : ℝ))) := by
    intro k
    have h5 : unit.real Set.univ = 1 := probReal_univ
    have h6 : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h7 : Real.exp y * (Real.exp (-(1 + y)) * (1 + y) ^ k / (k ! : ℝ)) =
        Real.exp (-1) / (k ! : ℝ) * (1 + y) ^ k := by
      have h8 : Real.exp (-1) = Real.exp y * Real.exp (-(1 + y)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h8]
      ring
    have h8 : ringWeight unit k = ENNReal.ofReal (Real.exp (-1) / (k ! : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos h6, ENNReal.ofReal_natCast]
      unfold ringWeight
      rw [h5]
    rw [h7, ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le h6.le), ENNReal.ofReal_pow hy1, h8]
    exact mul_le_mul' le_rfl (pow_le_pow_left' h k)
  have h5 : ∫⁻ r : Reading, ∏ l : Fin r.1, ψ (r.2 l) ∂clock =
      ∑' k : ℕ, ringWeight unit k * (∫⁻ t, ψ t ∂unit) ^ k := by
    unfold clock
    rw [lintegral_poissonClock]
    exact tsum_congr fun k ↦ congrArg (fun v ↦ ringWeight unit k * v) (h1 k)
  rw [h5]
  refine (ENNReal.tsum_le_tsum h4).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg h3 h2.summable, h2.tsum_eq, mul_one]
  rfl

/-- The part number `j` of the unit of time, if it is cut into `k + 1` equal parts. -/
def part (k : ℕ) (j : Fin (k + 1)) : Set ℝ :=
  Set.Ioc ((j : ℝ) / (k + 1)) (((j : ℝ) + 1) / (k + 1))

theorem measurableSet_part (k : ℕ) (j : Fin (k + 1)) : MeasurableSet (part k j) :=
  measurableSet_Ioc

theorem ite_part (k : ℕ) (j : Fin (k + 1)) (t : ℝ) :
    (if (j : ℝ) / (k + 1) < t ∧ t ≤ ((j : ℝ) + 1) / (k + 1) then (1 : ℝ) else 0) =
      (part k j).indicator (fun _ ↦ 1) t := by
  by_cases h : t ∈ part k j
  · have h1 : (j : ℝ) / (k + 1) < t ∧ t ≤ ((j : ℝ) + 1) / (k + 1) := h
    rw [if_pos h1, Set.indicator_of_mem h]
  · have h1 : ¬((j : ℝ) / (k + 1) < t ∧ t ≤ ((j : ℝ) + 1) / (k + 1)) := h
    rw [if_neg h1, Set.indicator_of_notMem h]

/-- The parts are disjoint. -/
theorem part_unique {k : ℕ} {i j : Fin (k + 1)} {t : ℝ} (hi : t ∈ part k i) (hj : t ∈ part k j) :
    i = j := by
  have h0 : (0 : ℝ) < k + 1 := by positivity
  have h1 : ∀ i j : Fin (k + 1), t ∈ part k i → t ∈ part k j → (i : ℕ) ≤ j := by
    intro i j hi hj
    have h2 : ((i : ℝ)) / (k + 1) < ((j : ℝ) + 1) / (k + 1) := hi.1.trans_le hj.2
    have h3 : (i : ℝ) < (j : ℝ) + 1 := (div_lt_div_iff_of_pos_right h0).1 h2
    have h4 : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast h3
    exact Nat.lt_succ_iff.1 h4
  exact Fin.ext (le_antisymm (h1 i j hi hj) (h1 j i hj hi))

/-- The exponential of the number of rings of one clock in some parts of the unit of time. -/
theorem lintegral_eexp_rings_le (k : ℕ) (U : Finset (Fin (k + 1))) :
    ∫⁻ r : Reading, eexp (∑ j ∈ U, (rings r ((j : ℝ) / (k + 1)) (((j : ℝ) + 1) / (k + 1)) : ℝ))
      ∂clock ≤ eexp (∑ _j ∈ U, (Real.exp 1 - 1) / (k + 1)) := by
  have h0 : (0 : ℝ) < k + 1 := by positivity
  have he : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun t ↦ ∑ j ∈ U, (part k j).indicator (fun _ ↦ 1) t :=
    ⟨_, rfl⟩
  have hum : Measurable u := by
    rw [hu]
    exact Finset.measurable_fun_sum _ fun j _ ↦ measurable_const.indicator (measurableSet_part k j)
  -- the sum over the rings
  have h1 : ∀ r : Reading, eexp (∑ j ∈ U,
      (rings r ((j : ℝ) / (k + 1)) (((j : ℝ) + 1) / (k + 1)) : ℝ)) =
        ∏ l : Fin r.1, eexp (u (r.2 l)) := by
    intro r
    rw [← eexp_sum]
    refine congrArg eexp ?_
    have h2 : ∀ j ∈ U, (rings r ((j : ℝ) / (k + 1)) (((j : ℝ) + 1) / (k + 1)) : ℝ) =
        ∑ l : Fin r.1, (part k j).indicator (fun _ ↦ (1 : ℝ)) (r.2 l) := by
      intro j _
      unfold rings
      exact (Finset.natCast_card_filter _ _).trans
        (Finset.sum_congr rfl fun l _ ↦ ite_part k j (r.2 l))
    rw [Finset.sum_congr rfl h2, Finset.sum_comm, hu]
  -- one ring
  have h2 : ∀ t, eexp (u t) ≤
      1 + ∑ j ∈ U, (part k j).indicator (fun _ ↦ ENNReal.ofReal (Real.exp 1 - 1)) t := by
    intro t
    by_cases h : ∃ j ∈ U, t ∈ part k j
    · obtain ⟨j, hj, ht⟩ := h
      have h6 : ∀ i ∈ U, i ≠ j → (part k i).indicator (fun _ ↦ (1 : ℝ)) t = 0 := fun i _ hij ↦
        Set.indicator_of_notMem (fun hi : t ∈ part k i ↦ hij (part_unique hi ht)) _
      have h3 : u t = 1 := by
        rw [hu]
        exact (Finset.sum_eq_single_of_mem j hj h6).trans (Set.indicator_of_mem ht _)
      have h4 : eexp 1 = 1 + ENNReal.ofReal (Real.exp 1 - 1) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one he, add_sub_cancel]
        rfl
      have h5 : (part k j).indicator (fun _ ↦ ENNReal.ofReal (Real.exp 1 - 1)) t =
          ENNReal.ofReal (Real.exp 1 - 1) := Set.indicator_of_mem ht _
      rw [h3, h4]
      refine add_le_add le_rfl (h5.symm.le.trans ?_)
      exact Finset.single_le_sum
        (f := fun i ↦ (part k i).indicator (fun _ ↦ ENNReal.ofReal (Real.exp 1 - 1)) t)
        (fun i _ ↦ zero_le) hj
    · have h3 : u t = 0 := by
        rw [hu]
        exact Finset.sum_eq_zero fun i hi ↦
          Set.indicator_of_notMem (fun ht : t ∈ part k i ↦ h ⟨i, hi, ht⟩) _
      rw [h3, eexp_zero]
      exact le_self_add
  have h3 : ∫⁻ t, eexp (u t) ∂unit ≤
      ENNReal.ofReal (1 + ∑ _j ∈ U, (Real.exp 1 - 1) / (k + 1)) := by
    have h4 : ∀ j ∈ U, 0 ≤ (Real.exp 1 - 1) / ((k : ℝ) + 1) := fun _ _ ↦ div_nonneg he h0.le
    have h6 : ∀ j ∈ U, Measurable
        ((part k j).indicator fun _ : ℝ ↦ ENNReal.ofReal (Real.exp 1 - 1)) := fun j _ ↦
      measurable_const.indicator (measurableSet_part k j)
    refine (lintegral_mono h2).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum _ h6,
      ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg h4), ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg h4]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
    have h5 : unit (part k j) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      refine (Measure.restrict_apply_le _ _).trans (le_of_eq ?_)
      unfold part
      rw [Real.volume_Ioc]
      congr 1
      ring
    rw [lintegral_indicator_const (measurableSet_part k j)]
    refine (mul_le_mul' le_rfl h5).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul he, mul_one_div]
  rw [lintegral_congr h1]
  exact lintegral_prod_rings_le (ψ := fun t ↦ eexp (u t)) (measurable_eexp.comp hum)
    (Finset.sum_nonneg fun _ _ ↦ div_nonneg he h0.le) h3

/-! ### The clocks of one unit of time -/

/-- The law of the clocks of all places in one unit of time. -/
noncomputable def places : Measure (ℤ → Reading) :=
  Measure.infinitePi fun _ : ℤ ↦ clock

instance isProbabilityMeasure_places : IsProbabilityMeasure places := by
  unfold places
  infer_instance

/-- The number of rings that a way hears in one unit of time. -/
noncomputable def heardOn (r : ℤ → Reading) (w : Way) : ℝ :=
  ∑ j : Fin (w.1 + 1), (rings (r (w.2 j)) (j / (w.1 + 1)) ((j + 1) / (w.1 + 1)) : ℝ)

theorem heardOn_nonneg (r : ℤ → Reading) (w : Way) : 0 ≤ heardOn r w :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

theorem measurable_heardOn (w : Way) : Measurable fun r ↦ heardOn r w :=
  Finset.measurable_fun_sum _ fun j _ ↦ (measurable_rings _ _).comp (measurable_pi_apply (w.2 j))

/-- **The rings on a way that was chosen before:** the mean of the exponential of their number is at
most that for a Poisson variable with the mean one. -/
theorem lintegral_eexp_heardOn_le (w : Way) :
    ∫⁻ r, eexp (heardOn r w) ∂places ≤ eexp (Real.exp 1 - 1) := by
  obtain ⟨k, p⟩ := w
  obtain ⟨U, hU⟩ : ∃ U : ℤ → Finset (Fin (k + 1)), U = fun i ↦ Finset.univ.filter fun j ↦ p j = i :=
    ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ → Reading → ℝ, c = fun i q ↦
      ∑ j ∈ U i, (rings q ((j : ℝ) / (k + 1)) (((j : ℝ) + 1) / (k + 1)) : ℝ) := ⟨_, rfl⟩
  have hcm : ∀ i, Measurable fun q ↦ eexp (c i q) := by
    intro i
    rw [hc]
    exact measurable_eexp.comp (Finset.measurable_fun_sum _ fun j _ ↦ measurable_rings _ _)
  have hp : ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))), p j ∈ Finset.univ.image p := fun j hj ↦
    Finset.mem_image_of_mem p hj
  -- place by place
  have h1 : ∀ r : ℤ → Reading, eexp (heardOn r ⟨k, p⟩) =
      ∏ i ∈ Finset.univ.image p, eexp (c i (r i)) := by
    intro r
    rw [← eexp_sum]
    refine congrArg eexp ?_
    refine (Finset.sum_fiberwise_of_maps_to hp fun j ↦
      (rings (r (p j)) ((j : ℝ) / (k + 1)) (((j : ℝ) + 1) / (k + 1)) : ℝ)).symm.trans ?_
    rw [hc, hU]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(Finset.mem_filter.1 hj).2]
  have h2 : iIndepFun (fun (i : ℤ) (r : ℤ → Reading) ↦ eexp (c i (r i))) places :=
    iIndepFun_infinitePi (P := fun _ : ℤ ↦ clock) (X := fun i q ↦ eexp (c i q)) hcm
  have h3 : ∀ i, ∫⁻ r, eexp (c i (r i)) ∂places ≤
      eexp (∑ _j ∈ U i, (Real.exp 1 - 1) / (k + 1)) := by
    intro i
    have h4 : ∫⁻ r, eexp (c i (r i)) ∂places = ∫⁻ q, eexp (c i q) ∂clock :=
      (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ clock) i).lintegral_comp (hcm i)
    rw [h4, hc]
    exact lintegral_eexp_rings_le k (U i)
  rw [lintegral_congr h1, lintegral_prod_eq_prod_lintegral_of_indepFun _
    (fun (i : ℤ) (r : ℤ → Reading) ↦ eexp (c i (r i))) h2
    fun i ↦ (hcm i).comp (measurable_pi_apply i)]
  refine (Finset.prod_le_prod' fun i _ ↦ h3 i).trans (le_of_eq ?_)
  rw [← eexp_sum]
  refine congrArg eexp ?_
  rw [hU]
  refine (Finset.sum_fiberwise_of_maps_to hp fun _ ↦ (Real.exp 1 - 1) / ((k : ℝ) + 1)).trans ?_
  have h5 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, ← mul_div_assoc, mul_div_cancel_left₀ _ h5]

/-! ### New clocks in one unit of time -/

variable {a b : ℝ} {A : Set (ℤ × ℕ)}

/-- All clocks, with new readings in the unit of time number `k`. -/
def renew (k : ℕ) (r : ℤ → Reading) (ω : Blocks) : Blocks :=
  fun e ↦ if e.2 = k then r e.1 else ω e

theorem renew_renew (k : ℕ) (r r' : ℤ → Reading) (ω : Blocks) :
    renew k r (renew k r' ω) = renew k r ω := by
  funext e
  unfold renew
  by_cases h : e.2 = k
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h]

theorem measurable_renew (k : ℕ) (ω : Blocks) : Measurable fun r ↦ renew k r ω := by
  refine measurable_pi_iff.2 fun e ↦ ?_
  by_cases h : e.2 = k
  · have h1 : (fun r ↦ renew k r ω e) = fun r ↦ r e.1 := funext fun _ ↦ if_pos h
    rw [h1]
    exact measurable_pi_apply e.1
  · have h1 : (fun r ↦ renew k r ω e) = fun _ ↦ ω e := funext fun _ ↦ if_neg h
    rw [h1]
    exact measurable_const

/-- A price depends only on the clocks in its own units of time. -/
theorem cost_congr_units {ω ω' : Blocks} {m : ℕ} (x : ℤ) (n : ℕ) :
    (∀ i, ∀ k < n, ω (i, m + k) = ω' (i, m + k)) →
      ∀ y, cost a b A ω m n x y = cost a b A ω' m n x y := by
  induction n with
  | zero => exact fun _ _ ↦ rfl
  | succ n ih =>
    intro h y
    have h1 := ih fun i k hk ↦ h i k (Nat.lt_succ_of_lt hk)
    rw [cost_succ, cost_succ]
    exact iInf_congr fun z ↦ congrArg₂ (· + ·) (h1 z)
      (unitCost_congr (fun i _ ↦ h i n (Nat.lt_succ_self n)) z y)

theorem price_congr_units {ω ω' : Blocks} {m n : ℕ}
    (h : ∀ i, ∀ k < n, ω (i, m + k) = ω' (i, m + k)) (x y : ℤ) :
    price a b A ω m n x y = price a b A ω' m n x y :=
  congrArg ENNReal.toReal (cost_congr_units x n h y)

/-- On the same way one pays with new clocks at most the new rings in addition. -/
theorem wayPrice_le_add (a b : ℝ) (r r' : ℤ → Reading) (x y : ℤ) (w : Way) :
    wayPrice a b r x y w ≤ wayPrice a b r' x y w + heardOn r w := by
  have h1 : wayPrice a b r x y w =
      toll a b x (w.2 0) + (heardOn r w +
        ∑ j : Fin w.1, toll a b (w.2 j.castSucc) (w.2 j.succ)) +
          toll a b (w.2 (Fin.last w.1)) y := rfl
  have h2 : wayPrice a b r' x y w =
      toll a b x (w.2 0) + (heardOn r' w +
        ∑ j : Fin w.1, toll a b (w.2 j.castSucc) (w.2 j.succ)) +
          toll a b (w.2 (Fin.last w.1)) y := rfl
  rw [h1, h2]
  linarith [heardOn_nonneg r' w]

/-- **New clocks in one unit of time:** there is a way through this unit, chosen without the new
clocks, such that the price grows at most by the new rings on this way and `ε`. -/
theorem exists_way_cost_le (hA : ∀ k, ∃ i, (i, k) ∈ A) (ω : Blocks) (m k : ℕ) (x : ℤ) (n : ℕ) :
    ∀ (y : ℤ) {ε : ℝ}, 0 < ε → ∃ w : Way, ∀ r, cost a b A (renew k r ω) m n x y ≤
      cost a b A ω m n x y + ENNReal.ofReal ε + ENNReal.ofReal (heardOn r w) := by
  induction n with
  | zero =>
    intro y ε _
    refine ⟨⟨0, fun _ ↦ 0⟩, fun r ↦ ?_⟩
    rw [cost_zero, cost_zero, add_assoc]
    exact le_self_add
  | succ n ih =>
    intro y ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    -- a good place at the beginning of the last unit
    have h1 : ⨅ z, (cost a b A ω m n x z +
        unitCost a b {i | (i, m + n) ∈ A} (fun i ↦ ω (i, m + n)) z y) <
          cost a b A ω m (n + 1) x y + ENNReal.ofReal (ε / 2) := by
      rw [← cost_succ]
      exact ENNReal.lt_add_right (cost_ne_top hA ω m (n + 1) x y) (ENNReal.ofReal_pos.2 hε2).ne'
    obtain ⟨z, hz⟩ := iInf_lt_iff.1 h1
    have h2 : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]
    -- it is enough to pay `ε / 2` more after this choice
    have h3 : ∀ (w : Way) (r : ℤ → Reading), cost a b A (renew k r ω) m n x z +
        unitCost a b {i | (i, m + n) ∈ A} (fun i ↦ renew k r ω (i, m + n)) z y ≤
          cost a b A ω m n x z + unitCost a b {i | (i, m + n) ∈ A} (fun i ↦ ω (i, m + n)) z y +
            ENNReal.ofReal (ε / 2) + ENNReal.ofReal (heardOn r w) →
        cost a b A (renew k r ω) m (n + 1) x y ≤
          cost a b A ω m (n + 1) x y + ENNReal.ofReal ε + ENNReal.ofReal (heardOn r w) := by
      intro w r h
      rw [cost_succ a b A (renew k r ω)]
      refine iInf_le_of_le z (h.trans ?_)
      rw [← h2, ← add_assoc (cost a b A ω m (n + 1) x y)]
      exact add_le_add (add_le_add hz.le le_rfl) le_rfl
    by_cases hk : m + n = k
    · -- the last unit has the new clocks
      obtain ⟨i₀, hi₀⟩ := hA (m + n)
      have hi₁ : i₀ ∈ {i | (i, m + n) ∈ A} := hi₀
      have h4 : unitCost a b {i | (i, m + n) ∈ A} (fun i ↦ ω (i, m + n)) z y ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (unitCost_le_stay hi₁ _ z y)
      have h5 : ⨅ w : {w : Way // ∀ j, w.2 j ∈ {i | (i, m + n) ∈ A}},
          ENNReal.ofReal (wayPrice a b (fun i ↦ ω (i, m + n)) z y w) <
            unitCost a b {i | (i, m + n) ∈ A} (fun i ↦ ω (i, m + n)) z y +
              ENNReal.ofReal (ε / 2) :=
        ENNReal.lt_add_right h4 (ENNReal.ofReal_pos.2 hε2).ne'
      obtain ⟨w, hw⟩ := iInf_lt_iff.1 h5
      refine ⟨w.1, fun r ↦ h3 w.1 r ?_⟩
      have h6 : cost a b A (renew k r ω) m n x z = cost a b A ω m n x z := by
        refine cost_congr_units x n (fun i j hj ↦ if_neg ?_) z
        change m + j ≠ k
        omega
      have h7 : (fun i ↦ renew k r ω (i, m + n)) = r := funext fun i ↦ if_pos hk
      have h8 : unitCost a b {i | (i, m + n) ∈ A} r z y ≤
          ENNReal.ofReal (wayPrice a b r z y w.1) :=
        iInf_le (fun w : {w : Way // ∀ j, w.2 j ∈ {i | (i, m + n) ∈ A}} ↦
          ENNReal.ofReal (wayPrice a b r z y w)) w
      have h9 : ENNReal.ofReal (wayPrice a b r z y w.1) ≤
          ENNReal.ofReal (wayPrice a b (fun i ↦ ω (i, m + n)) z y w.1) +
            ENNReal.ofReal (heardOn r w.1) :=
        (ENNReal.ofReal_le_ofReal (wayPrice_le_add a b r _ z y w.1)).trans ENNReal.ofReal_add_le
      rw [h6, h7, add_assoc, add_assoc, ← add_assoc (unitCost a b _ _ z y)]
      exact add_le_add le_rfl (h8.trans (h9.trans (add_le_add hw.le le_rfl)))
    · -- the last unit is the old one
      obtain ⟨w, hw⟩ := ih z hε2
      refine ⟨w, fun r ↦ h3 w r ?_⟩
      have h4 : (fun i ↦ renew k r ω (i, m + n)) = fun i ↦ ω (i, m + n) :=
        funext fun i ↦ if_neg hk
      rw [h4]
      refine (add_le_add (hw r) le_rfl).trans (le_of_eq ?_)
      ring

theorem exists_way_price_le (hA : ∀ k, ∃ i, (i, k) ∈ A) (ω : Blocks) (m n k : ℕ) (x y : ℤ) :
    ∃ w : Way, ∀ r, price a b A (renew k r ω) m n x y - price a b A ω m n x y ≤
      1 + heardOn r w := by
  obtain ⟨w, hw⟩ := exists_way_cost_le (a := a) (b := b) hA ω m k x n y one_pos
  refine ⟨w, fun r ↦ ?_⟩
  have h1 := cost_ne_top (a := a) (b := b) hA ω m n x y
  have h2 : cost a b A ω m n x y + ENNReal.ofReal 1 ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨h1, ENNReal.ofReal_ne_top⟩
  have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h2, ENNReal.ofReal_ne_top⟩) (hw r)
  rw [ENNReal.toReal_add h2 ENNReal.ofReal_ne_top, ENNReal.toReal_add h1 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal (heardOn_nonneg r w)] at h3
  have h4 : price a b A (renew k r ω) m n x y ≤ price a b A ω m n x y + 1 + heardOn r w := h3
  linarith

/-- One unit of time is one variable: how much a price depends on it. -/
theorem spread_price_le (hA : ∀ k, ∃ i, (i, k) ∈ A) (ω : Blocks) (m n k : ℕ) (x y : ℤ) :
    spread places (fun r ↦ price a b A (renew k r ω) m n x y) ≤
      ENNReal.ofReal (Real.exp (Real.exp 1)) := by
  have h1 : ∀ r', ∫⁻ r, eexp (price a b A (renew k r ω) m n x y -
      price a b A (renew k r' ω) m n x y) ∂places ≤ eexp (Real.exp 1) := by
    intro r'
    obtain ⟨w, hw⟩ := exists_way_price_le (a := a) (b := b) hA (renew k r' ω) m n k x y
    simp only [renew_renew] at hw
    calc ∫⁻ r, eexp (price a b A (renew k r ω) m n x y -
          price a b A (renew k r' ω) m n x y) ∂places
        ≤ ∫⁻ r, eexp 1 * eexp (heardOn r w) ∂places := by
          exact lintegral_mono fun r ↦ (eexp_le_eexp (hw r)).trans (eexp_add _ _).le
      _ = eexp 1 * ∫⁻ r, eexp (heardOn r w) ∂places :=
          lintegral_const_mul _ (measurable_eexp.comp (measurable_heardOn w))
      _ ≤ eexp 1 * eexp (Real.exp 1 - 1) := mul_le_mul' le_rfl (lintegral_eexp_heardOn_le w)
      _ = eexp (Real.exp 1) := by rw [← eexp_add, add_sub_cancel]
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_const, measure_univ, mul_one]
  rfl

/-! ### All units of time -/

/-- The clocks in the `n` units of time from `m` on. -/
def units (m n : ℕ) (ω : Blocks) : Fin n → ℤ → Reading :=
  fun k i ↦ ω (i, m + k)

theorem measurable_units (m n : ℕ) : Measurable (units m n) :=
  measurable_pi_iff.2 fun k ↦ measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i, m + (k : ℕ))

/-- The units of time are independent and alike. -/
theorem map_units (m n : ℕ) : blockLaw.map (units m n) = copies places n := by
  have h1 : iIndepFun (fun (k : Fin n) (ω : Blocks) (i : ℤ) ↦ ω (i, m + (k : ℕ))) blockLaw := by
    refine iIndepFun_of_disjoint (A := fun k : Fin n ↦ {e : ℤ × ℕ | e.2 = m + (k : ℕ)})
      (fun k l hkl ↦ ?_) (fun k ↦ ?_) fun k ω ω' h ↦ ?_
    · refine Set.disjoint_left.2 fun e he he' ↦ hkl (Fin.ext ?_)
      have h2 : e.2 = m + (k : ℕ) := he
      have h3 : e.2 = m + (l : ℕ) := he'
      omega
    · exact measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i, m + (k : ℕ))
    · exact funext fun i ↦ h (i, m + (k : ℕ)) rfl
  have h2 : ∀ k : Fin n, blockLaw.map (fun (ω : Blocks) (i : ℤ) ↦ ω (i, m + (k : ℕ))) = places :=
    fun k ↦ Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ × ℕ ↦ clock)
      (f := fun i : ℤ ↦ (i, m + (k : ℕ))) fun i j h ↦ congrArg Prod.fst h
  have h3 : ∀ k : Fin n, AEMeasurable (fun (ω : Blocks) (i : ℤ) ↦ ω (i, m + (k : ℕ))) blockLaw :=
    fun k ↦ (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i, m + (k : ℕ))).aemeasurable
  have h4 := iIndepFun.map_fun_eq_pi_map h3 h1
  simp only [h2] at h4
  exact h4

/-- Clocks that show `v` in the units of time from `m` on. -/
def join (m n : ℕ) (v : Fin n → ℤ → Reading) : Blocks :=
  fun e ↦ if h : e.2 - m < n then v ⟨e.2 - m, h⟩ e.1 else ⟨0, fun i ↦ i.elim0⟩

theorem join_apply {m n k : ℕ} (hk : k < n) (v : Fin n → ℤ → Reading) (i : ℤ) :
    join m n v (i, m + k) = v ⟨k, hk⟩ i := by
  have h1 : m + k - m = k := Nat.add_sub_cancel_left m k
  have h2 : m + k - m < n := by rwa [h1]
  have h3 : (⟨m + k - m, h2⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext h1
  have h4 : join m n v (i, m + k) = v ⟨m + k - m, h2⟩ i := dif_pos h2
  rw [h4, h3]

theorem measurable_join (m n : ℕ) : Measurable (join m n) := by
  refine measurable_pi_iff.2 fun e ↦ ?_
  by_cases h : e.2 - m < n
  · have h1 : (fun v ↦ join m n v e) = fun v ↦ v ⟨e.2 - m, h⟩ e.1 := funext fun _ ↦ dif_pos h
    rw [h1]
    exact (measurable_pi_apply e.1).comp (measurable_pi_apply (⟨e.2 - m, h⟩ : Fin n))
  · have h1 : (fun v : Fin n → ℤ → Reading ↦ join m n v e) =
        fun _ ↦ (⟨0, fun i ↦ i.elim0⟩ : Reading) := funext fun _ ↦ dif_neg h
    rw [h1]
    exact measurable_const

/-- **The exponential moments of a price around its mean.** -/
theorem exp_moment_price_le (hA : ∀ k, ∃ i, (i, k) ∈ A) (m n : ℕ) (x y : ℤ) :
    Integrable (fun ω ↦ price a b A ω m n x y) blockLaw ∧ ∀ θ : ℝ, |θ| ≤ 1 →
      ∫⁻ ω, eexp (θ * (price a b A ω m n x y - ∫ ω', price a b A ω' m n x y ∂blockLaw)) ∂blockLaw ≤
        eexp (n * (Real.exp (Real.exp 1) * θ ^ 2)) := by
  obtain ⟨f, hf⟩ : ∃ f : (Fin n → ℤ → Reading) → ℝ,
      f = fun v ↦ price a b A (join m n v) m n x y := ⟨_, rfl⟩
  have hfm : Measurable f := by
    rw [hf]
    exact (measurable_price a b A m n x y).comp (measurable_join m n)
  have hfu : ∀ ω, f (units m n ω) = price a b A ω m n x y := by
    intro ω
    rw [hf]
    exact price_congr_units (fun i k hk ↦ join_apply hk (units m n ω) i) x y
  have hs : ∀ v k, spread places (fun r ↦ f (Function.update v k r)) ≤
      ENNReal.ofReal (Real.exp (Real.exp 1)) := by
    intro v k
    have h1 : (fun r ↦ f (Function.update v k r)) =
        fun r ↦ price a b A (renew (m + (k : ℕ)) r (join m n v)) m n x y := by
      funext r
      rw [hf]
      refine price_congr_units (fun i j hj ↦ ?_) x y
      rw [join_apply hj]
      by_cases h2 : j = (k : ℕ)
      · have h3 : (⟨j, hj⟩ : Fin n) = k := Fin.ext h2
        have h4 : renew (m + (k : ℕ)) r (join m n v) (i, m + j) = r i :=
          if_pos (congrArg (fun l ↦ m + l) h2)
        rw [h3, Function.update_self, h4]
      · have h3 : (⟨j, hj⟩ : Fin n) ≠ k := fun h ↦ h2 (congrArg Fin.val h)
        have h4 : renew (m + (k : ℕ)) r (join m n v) (i, m + j) = join m n v (i, m + j) :=
          if_neg fun h ↦ h2 (Nat.add_left_cancel h)
        rw [Function.update_of_ne h3, h4, join_apply hj]
    rw [h1]
    exact spread_price_le hA (join m n v) m n (m + (k : ℕ)) x y
  obtain ⟨h1, h2⟩ := exp_moment_le (Real.exp_pos (Real.exp 1)).le n f hfm hs
  have hu := measurable_units m n
  have h3 : ∫ v, f v ∂copies places n = ∫ ω, price a b A ω m n x y ∂blockLaw := by
    rw [← map_units m n, integral_map hu.aemeasurable hfm.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hfu)
  refine ⟨?_, fun θ hθ ↦ ?_⟩
  · rw [← map_units m n] at h1
    refine ((integrable_map_measure hfm.aestronglyMeasurable hu.aemeasurable).1 h1).congr
      (ae_of_all _ hfu)
  · have h4 := h2 θ hθ
    have h5 : Measurable fun v ↦ eexp (θ * (f v - ∫ ω, price a b A ω m n x y ∂blockLaw)) :=
      measurable_eexp.comp ((hfm.sub_const _).const_mul θ)
    rw [h3, ← map_units m n, lintegral_map h5 hu] at h4
    simp only [hfu] at h4
    exact h4

/-- **Prices are close to their means.** -/
theorem price_tail : ∃ c C : ℝ, 0 < c ∧ ∀ (a b : ℝ) (A : Set (ℤ × ℕ)), (∀ k, ∃ i, (i, k) ∈ A) →
    ∀ (m n : ℕ) (x y : ℤ) (s : ℝ), 1 ≤ n → 0 ≤ s → s ≤ n →
      blockLaw.real {ω | s ≤ |price a b A ω m n x y - ∫ ω', price a b A ω' m n x y ∂blockLaw|} ≤
        C * Real.exp (-(c * s ^ 2 / n)) := by
  obtain ⟨M, hM⟩ : ∃ M, M = Real.exp (Real.exp 1) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    rw [hM]
    exact Real.one_le_exp (Real.exp_pos 1).le
  have hM0 : 0 < M := by linarith
  refine ⟨1 / (4 * M), 2, by positivity, fun a b A hA m n x y s hn hs hsn ↦ ?_⟩
  obtain ⟨-, h2⟩ := exp_moment_price_le (a := a) (b := b) hA m n x y
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hT : 0 < n * M := mul_pos hn0 hM0
  have hsT : s ≤ 2 * (n * M) := by
    have h1 : (n : ℝ) ≤ n * M := le_mul_of_one_le_right hn0.le hM1
    linarith
  have hX : Measurable fun ω ↦ price a b A ω m n x y - ∫ ω', price a b A ω' m n x y ∂blockLaw :=
    (measurable_price a b A m n x y).sub_const _
  have h3 : ∀ θ : ℝ, |θ| ≤ 1 → ∫⁻ ω, eexp (θ * (price a b A ω m n x y -
      ∫ ω', price a b A ω' m n x y ∂blockLaw)) ∂blockLaw ≤ eexp (n * M * θ ^ 2) := by
    intro θ hθ
    rw [mul_assoc, hM]
    exact h2 θ hθ
  refine (measureReal_abs_ge_le_of_eexp hX hT h3 hs hsT).trans (le_of_eq ?_)
  have h4 : s ^ 2 / (4 * (n * M)) = 1 / (4 * M) * s ^ 2 / n := by
    rw [div_mul_eq_mul_div, one_mul, div_div]
    congr 1
    ring
  rw [h4]

/-- **The excess of a way is close to its mean.**  This is the field `tail` of `Cone`. -/
theorem excess_tail (a b w : ℝ) : ∃ c C : ℝ, 0 < c ∧ ∀ (n : ℕ) (y : ℤ) (s : ℝ),
    1 ≤ n → 0 ≤ s → s ≤ n →
      blockLaw.real {ω | s ≤ |excess a b w ω 0 n 0 y - ∫ ω', excess a b w ω' 0 n 0 y ∂blockLaw|} ≤
        C * Real.exp (-(c * s ^ 2 / n)) := by
  obtain ⟨c, C, hc, h⟩ := price_tail
  have hU : ∀ k : ℕ, ∃ i : ℤ, (i, k) ∈ (Set.univ : Set (ℤ × ℕ)) := fun _ ↦ ⟨0, Set.mem_univ _⟩
  refine ⟨c, C, hc, fun n y s hn hs hsn ↦ ?_⟩
  have h1 := (exp_moment_price_le (a := a) (b := b) hU 0 n 0 y).1
  have h2 : ∫ ω, excess a b w ω 0 n 0 y ∂blockLaw =
      ∫ ω, price a b Set.univ ω 0 n 0 y ∂blockLaw - w * n := by
    unfold excess
    rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul]
  have h3 : ∀ ω, excess a b w ω 0 n 0 y - ∫ ω', excess a b w ω' 0 n 0 y ∂blockLaw =
      price a b Set.univ ω 0 n 0 y - ∫ ω', price a b Set.univ ω' 0 n 0 y ∂blockLaw := by
    intro ω
    rw [h2]
    unfold excess
    ring
  simp only [h3]
  exact h a b Set.univ hU 0 n 0 y s hn hs hsn

end GroupApproximation.KExclusion.Price
