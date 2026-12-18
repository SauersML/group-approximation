/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Regions
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# The moments of a price

A way may go to the place `z` at once, stay there, and go to its end at last.  Then it pays for the
steps and for the rings of the clock at `z` (`price_le_stay`).  In each unit of time the number of
these rings has the mean one and all exponential moments.  So every price in a region that holds one
place all the time has all exponential moments (`integrable_exp_price`) and all moments
(`memLp_price`), and the mean price from `x` to `y` in the time `n`, with no restriction to a
region, is at most `toll a b x y + n` (`integral_price_le`).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace KExclusionFlux.KExclusion.Price

open Growth.Line (Reading lintegral_poissonClock lintegral_sum_rings measurableSet_rings
  poissonClock ringWeight)

/-! ### The number of rings of one clock -/

/-- The law of the reading of one clock in one unit of time. -/
noncomputable def clock : Measure Reading :=
  poissonClock (volume.restrict (Set.Ioc (0 : ℝ) 1))

instance isProbabilityMeasure_clock : IsProbabilityMeasure clock := by
  unfold clock
  infer_instance

theorem unit_univ : (volume.restrict (Set.Ioc (0 : ℝ) 1)) Set.univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]

theorem map_clock (e : ℤ × ℕ) : blockLaw.map (fun ω ↦ ω e) = clock :=
  Measure.infinitePi_map_eval (fun _ : ℤ × ℕ ↦ clock) e

theorem measurable_number : Measurable fun r : Reading ↦ (r.1 : ℝ) :=
  fun B _ ↦ measurableSet_rings.2 fun k ↦ MeasurableSet.const ((k : ℝ) ∈ B)

/-- The mean number of rings is one. -/
theorem integral_number : ∫ r, (r.1 : ℝ) ∂clock = 1 := by
  have h1 := lintegral_sum_rings (volume.restrict (Set.Ioc (0 : ℝ) 1)) (fun _ _ ↦ 1)
    measurable_const
  have h2 : ∀ r : Reading, ∑ _i : Fin r.1, (1 : ℝ≥0∞) = (r.1 : ℝ≥0∞) := fun r ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  simp only [h2, lintegral_const, measure_univ, unit_univ, mul_one] at h1
  have h3 : ∫⁻ r, (r.1 : ℝ≥0∞) ∂clock = 1 := h1
  have h4 : 0 ≤ᵐ[clock] fun r : Reading ↦ (r.1 : ℝ) := ae_of_all _ fun r ↦ Nat.cast_nonneg r.1
  rw [integral_eq_lintegral_of_nonneg_ae h4 measurable_number.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  rw [h3, ENNReal.toReal_one]

/-- The number of rings has all exponential moments. -/
theorem integrable_exp_number (c : ℝ) :
    Integrable (fun r : Reading ↦ Real.exp (c * (r.1 : ℝ))) clock := by
  have hm : Measurable fun r : Reading ↦ Real.exp (c * (r.1 : ℝ)) :=
    Real.measurable_exp.comp (measurable_number.const_mul c)
  have h0 : 0 ≤ᵐ[clock] fun r : Reading ↦ Real.exp (c * (r.1 : ℝ)) :=
    ae_of_all _ fun _ ↦ (Real.exp_pos _).le
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).2 ?_⟩
  have h1 : ∀ k : ℕ, ringWeight (volume.restrict (Set.Ioc (0 : ℝ) 1)) k *
      ∫⁻ _ : Fin k → ℝ, ENNReal.ofReal (Real.exp (c * (k : ℝ)))
        ∂Measure.pi (fun _ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) ≤
          ENNReal.ofReal (Real.exp c ^ k / (k ! : ℝ)) := by
    intro k
    have h2 : (Measure.pi fun _ : Fin k ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) Set.univ = 1 := by
      rw [Measure.pi_univ]
      exact Finset.prod_eq_one fun _ _ ↦ unit_univ
    have h3 : Real.exp (c * (k : ℝ)) = Real.exp c ^ k := by
      rw [mul_comm, Real.exp_nat_mul]
    have h4 : ringWeight (volume.restrict (Set.Ioc (0 : ℝ) 1)) k ≤ 1 / (k ! : ℝ≥0∞) := by
      unfold ringWeight
      refine ENNReal.div_le_div_right ?_ _
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (neg_nonpos.2 measureReal_nonneg))
    have h5 : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [lintegral_const, h2, mul_one, h3, ENNReal.ofReal_div_of_pos h5, ENNReal.ofReal_natCast]
    refine (mul_le_mul' h4 le_rfl).trans (le_of_eq ?_)
    rw [one_div, mul_comm, div_eq_mul_inv]
  have h2 : ∫⁻ r, ENNReal.ofReal (Real.exp (c * (r.1 : ℝ))) ∂clock ≤
      ∑' k : ℕ, ENNReal.ofReal (Real.exp c ^ k / (k ! : ℝ)) := by
    unfold clock
    rw [lintegral_poissonClock]
    exact ENNReal.tsum_le_tsum h1
  refine h2.trans_lt ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ div_nonneg (pow_nonneg (Real.exp_pos c).le k) (Nat.cast_nonneg _))
    (Real.summable_pow_div_factorial (Real.exp c))]
  exact ENNReal.ofReal_lt_top

/-! ### All rings at one place -/

/-- The number of all rings at the place `z` from the time `m` to the time `m + n`. -/
noncomputable def heard (ω : Blocks) (z : ℤ) (m n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ((ω (z, m + k)).1 : ℝ)

theorem heard_nonneg (ω : Blocks) (z : ℤ) (m n : ℕ) : 0 ≤ heard ω z m n :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

theorem measurable_number_at (e : ℤ × ℕ) : Measurable fun ω : Blocks ↦ ((ω e).1 : ℝ) :=
  measurable_number.comp (measurable_pi_apply e)

/-- **All rings at one place have all exponential moments.** -/
theorem integrable_exp_heard (z : ℤ) (m n : ℕ) (c : ℝ) :
    Integrable (fun ω ↦ Real.exp (c * heard ω z m n)) blockLaw := by
  have h1 : iIndepFun (fun (k : ℕ) (ω : Blocks) ↦ ((ω (z, m + k)).1 : ℝ)) blockLaw := by
    refine iIndepFun_of_disjoint (A := fun k ↦ {(z, m + k)}) (fun i j hij ↦ ?_)
      (fun k ↦ measurable_number_at (z, m + k)) fun k ω ω' h ↦ ?_
    · refine Set.disjoint_singleton.2 fun h ↦ hij ?_
      exact Nat.add_left_cancel (congrArg Prod.snd h)
    · exact congrArg (fun r : Reading ↦ (r.1 : ℝ)) (h (z, m + k) (Set.mem_singleton _))
  have h2 : ∀ k ∈ Finset.range n,
      Integrable (fun ω : Blocks ↦ Real.exp (c * ((ω (z, m + k)).1 : ℝ))) blockLaw := by
    intro k _
    have h3 := integrable_exp_number c
    rw [← map_clock (z, m + k)] at h3
    exact h3.comp_measurable (measurable_pi_apply (z, m + k))
  have h4 := h1.integrable_exp_mul_sum (fun k ↦ measurable_number_at (z, m + k)) h2
  refine h4.congr (ae_of_all _ fun ω ↦ ?_)
  have h5 : (∑ k ∈ Finset.range n, fun ω : Blocks ↦ ((ω (z, m + k)).1 : ℝ)) ω = heard ω z m n :=
    Finset.sum_apply ω _ _
  exact congrArg (fun v : ℝ ↦ Real.exp (c * v)) h5

theorem integrable_number_at (e : ℤ × ℕ) :
    Integrable (fun ω : Blocks ↦ ((ω e).1 : ℝ)) blockLaw := by
  have h1 : Integrable (fun r : Reading ↦ (r.1 : ℝ)) clock := by
    refine (integrable_exp_number 1).mono' measurable_number.aestronglyMeasurable
      (ae_of_all _ fun r ↦ ?_)
    have h2 : (0 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_nonneg r.1
    rw [Real.norm_eq_abs, abs_of_nonneg h2, one_mul]
    linarith [Real.add_one_le_exp (r.1 : ℝ)]
  rw [← map_clock e] at h1
  exact h1.comp_measurable (measurable_pi_apply e)

theorem integrable_heard (z : ℤ) (m n : ℕ) : Integrable (fun ω ↦ heard ω z m n) blockLaw :=
  integrable_finsetSum _ fun k _ ↦ integrable_number_at (z, m + k)

theorem integral_heard (z : ℤ) (m n : ℕ) : ∫ ω, heard ω z m n ∂blockLaw = n := by
  have h1 : ∀ e : ℤ × ℕ, ∫ ω, ((ω e).1 : ℝ) ∂blockLaw = 1 := by
    intro e
    have h2 : ∫ r, (r.1 : ℝ) ∂(blockLaw.map fun ω ↦ ω e) = ∫ ω, ((ω e).1 : ℝ) ∂blockLaw :=
      integral_map (measurable_pi_apply e).aemeasurable measurable_number.aestronglyMeasurable
    rw [map_clock e, integral_number] at h2
    exact h2.symm
  have h3 : ∑ k ∈ Finset.range n, ∫ ω, ((ω (z, m + k)).1 : ℝ) ∂blockLaw =
      ∑ _k ∈ Finset.range n, (1 : ℝ) := Finset.sum_congr rfl fun k _ ↦ h1 (z, m + k)
  unfold heard
  rw [integral_finsetSum _ fun k _ ↦ integrable_number_at (z, m + k), h3, Finset.sum_const,
    Finset.card_range, nsmul_one]

/-! ### To stay at one place -/

variable {a b : ℝ} {A : Set (ℤ × ℕ)} {m n : ℕ} {z : ℤ}

theorem rings_le (r : Reading) (s t : ℝ) : (rings r s t : ℝ) ≤ r.1 := by
  have h1 : rings r s t ≤ r.1 := by
    unfold rings
    exact (Finset.card_filter_le _ _).trans (le_of_eq (by rw [Finset.card_univ, Fintype.card_fin]))
  exact_mod_cast h1

theorem cost_le_stay (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Blocks) (x : ℤ) :
    (∀ k < n, (z, m + k) ∈ A) →
      cost a b A ω m n x z ≤ ENNReal.ofReal (toll a b x z + heard ω z m n) := by
  induction n with
  | zero =>
    intro _
    rw [cost_zero]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    unfold heard
    rw [Finset.sum_range_zero, add_zero]
  | succ n ih =>
    intro hA
    have h1 := ih fun k hk ↦ hA k (Nat.lt_succ_of_lt hk)
    have h2 := unitCost_le_stay (a := a) (b := b) (A := {i | (i, m + n) ∈ A}) (z := z)
      (hA n (Nat.lt_succ_self n)) (fun i ↦ ω (i, m + n)) z z
    have h3 : (0 : ℝ) ≤ rings (ω (z, m + n)) 0 1 := Nat.cast_nonneg _
    have h4 : heard ω z m (n + 1) = heard ω z m n + ((ω (z, m + n)).1 : ℝ) :=
      Finset.sum_range_succ _ _
    rw [toll_self, zero_add, add_zero] at h2
    rw [cost_succ]
    refine iInf_le_of_le z ((add_le_add h1 h2).trans ?_)
    rw [← ENNReal.ofReal_add (add_nonneg (toll_nonneg ha hb x z) (heard_nonneg ω z m n)) h3, h4]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [rings_le (ω (z, m + n)) 0 1]

/-- **A price is at most the price of staying at one place `z`.** -/
theorem price_le_stay (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ k < n, (z, m + k) ∈ A) (ω : Blocks)
    (x y : ℤ) : price a b A ω m n x y ≤ toll a b x z + heard ω z m n + toll a b z y := by
  have h1 : 0 ≤ toll a b x z + heard ω z m n :=
    add_nonneg (toll_nonneg ha hb x z) (heard_nonneg ω z m n)
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg h1 (toll_nonneg ha hb z y)) ?_
  rw [ENNReal.ofReal_add h1 (toll_nonneg ha hb z y)]
  exact (cost_le_add_toll ha hb A ω m n x z y).trans (add_le_add (cost_le_stay ha hb ω x hA) le_rfl)

/-! ### The moments -/

/-- The price of staying at one place has all exponential moments. -/
theorem integrable_exp_stay (z : ℤ) (m n : ℕ) (d c : ℝ) :
    Integrable (fun ω ↦ Real.exp (c * (d + heard ω z m n))) blockLaw := by
  refine ((integrable_exp_heard z m n c).const_mul (Real.exp (c * d))).congr
    (ae_of_all _ fun ω ↦ ?_)
  change Real.exp (c * d) * Real.exp (c * heard ω z m n) = Real.exp (c * (d + heard ω z m n))
  rw [← Real.exp_add, mul_add]

/-- **A price has all exponential moments.** -/
theorem integrable_exp_price (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ k < n, (z, m + k) ∈ A) (x y : ℤ)
    (c : ℝ) : Integrable (fun ω ↦ Real.exp (c * price a b A ω m n x y)) blockLaw := by
  refine (integrable_exp_stay z m n (toll a b x z + toll a b z y) |c|).mono'
    (Real.measurable_exp.comp ((measurable_price a b A m n x y).const_mul c)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  refine Real.exp_le_exp.2 ?_
  have h1 := price_nonneg a b A ω m n x y
  have h2 := price_le_stay ha hb hA ω x y
  have h3 : c * price a b A ω m n x y ≤ |c| * price a b A ω m n x y :=
    mul_le_mul_of_nonneg_right (le_abs_self c) h1
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg c))
  linarith

/-- **A price has all moments.** -/
theorem memLp_price (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ k < n, (z, m + k) ∈ A) (x y : ℤ)
    {q : ℝ≥0∞} (hq : q ≠ ∞) : MemLp (fun ω ↦ price a b A ω m n x y) q blockLaw := by
  lift q to ℝ≥0 using hq
  refine memLp_of_mem_interior_integrableExpSet ?_ q
  have h1 : integrableExpSet (fun ω ↦ price a b A ω m n x y) blockLaw = Set.univ :=
    Set.eq_univ_of_forall fun c ↦ integrable_exp_price ha hb hA x y c
  rw [h1, interior_univ]
  exact Set.mem_univ 0

theorem integrable_price (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ k < n, (z, m + k) ∈ A) (x y : ℤ) :
    Integrable (fun ω ↦ price a b A ω m n x y) blockLaw :=
  memLp_one_iff_integrable.1 (memLp_price ha hb hA x y ENNReal.one_ne_top)

/-- The mean price is at most the mean price of staying at the place `z`. -/
theorem integral_price_le_stay (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ k < n, (z, m + k) ∈ A)
    (x y : ℤ) : ∫ ω, price a b A ω m n x y ∂blockLaw ≤ toll a b x z + n + toll a b z y := by
  have h1 : Integrable (fun ω ↦ toll a b x z + heard ω z m n) blockLaw :=
    (integrable_const _).add (integrable_heard z m n)
  refine (integral_mono (integrable_price ha hb hA x y) (h1.add (integrable_const (toll a b z y)))
    fun ω ↦ price_le_stay ha hb hA ω x y).trans (le_of_eq ?_)
  have h2 : ∫ ω, (toll a b x z + heard ω z m n + toll a b z y) ∂blockLaw =
      ∫ ω, (toll a b x z + heard ω z m n) ∂blockLaw + ∫ _, toll a b z y ∂blockLaw :=
    integral_add h1 (integrable_const _)
  have h3 : ∫ ω, (toll a b x z + heard ω z m n) ∂blockLaw =
      ∫ _, toll a b x z ∂blockLaw + ∫ ω, heard ω z m n ∂blockLaw :=
    integral_add (integrable_const _) (integrable_heard z m n)
  rw [integral_const, probReal_univ, one_smul] at h2 h3
  rw [integral_heard] at h3
  exact h2.trans (by rw [h3])

/-- **The mean price** from `x` to `y` in the time `n` is at most `toll a b x y + n`. -/
theorem integral_price_le (ha : 0 ≤ a) (hb : 0 ≤ b) (m n : ℕ) (x y : ℤ) :
    ∫ ω, price a b Set.univ ω m n x y ∂blockLaw ≤ toll a b x y + n := by
  have h1 := integral_price_le_stay (m := m) (n := n) (z := x) (A := Set.univ) ha hb
    (fun _ _ ↦ Set.mem_univ _) x y
  rw [toll_self] at h1
  linarith

end KExclusionFlux.KExclusion.Price
