/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Growth.Line.Clock

set_option autoImplicit false

/-!
# The rings of one Poisson clock in disjoint sets of times

The times are divided into finitely many classes by a measurable map `c : ℝ → S`, and `counts c r s`
is the number of rings in the class `s`. For a Poisson clock these numbers are independent, and each
has a Poisson law (`map_counts`).

The proof uses Mecke's formula for one ring (`lintegral_sum_rings`). Let `p n` be the probability
that the numbers are `n`. If one ring of the class `s` is taken away from a reading with the numbers
`n + 1_s`, then the numbers `n` are left, and there are `n s + 1` such rings. So
`(n s + 1) * p (n + 1_s) = ν {c = s} * p n` (`succ_mul_measure_counts`). The product of the Poisson
laws satisfies the same equations, and only one probability measure does (`eq_of_succ_mul`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal Nat

namespace KExclusionFlux.KExclusion

open Growth.Line (Reading poissonClock dropRing measurableSet_rings lintegral_sum_rings)

variable {S : Type*} [DecidableEq S]

/-! ### One more ring -/

/-- The numbers `n` with one more ring in the class `s`. -/
def more (n : S → ℕ) (s : S) : S → ℕ :=
  fun s' ↦ n s' + if s = s' then 1 else 0

theorem more_self (n : S → ℕ) (s : S) : more n s s = n s + 1 := by
  unfold more
  rw [if_pos rfl]

theorem more_of_ne (n : S → ℕ) {s s' : S} (h : s' ≠ s) : more n s s' = n s' := by
  unfold more
  rw [if_neg (Ne.symm h), add_zero]

/-- All numbers of rings come from no rings by adding one ring after the other. -/
theorem more_induction [Fintype S] {p : (S → ℕ) → Prop} (zero : p 0)
    (add : ∀ n s, p n → p (more n s)) (n : S → ℕ) : p n := by
  obtain ⟨k, hk⟩ : ∃ k, ∑ s, n s = k := ⟨_, rfl⟩
  induction k generalizing n with
  | zero =>
    have h1 : n = 0 := funext fun s ↦ Finset.sum_eq_zero_iff.1 hk s (Finset.mem_univ s)
    rw [h1]
    exact zero
  | succ k ih =>
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hk.trans_ne (Nat.succ_ne_zero k))
    have h1 : more (Function.update n s (n s - 1)) s = n := by
      funext s'
      by_cases e : s' = s
      · rw [e, more_self, Function.update_self]
        exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hs)
      · rw [more_of_ne _ e, Function.update_of_ne e]
    have h2 : ∀ m : S → ℕ, ∑ s', more m s s' = ∑ s', m s' + 1 := fun m ↦ by
      unfold more
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ s)]
    have h3 : ∑ s', more (Function.update n s (n s - 1)) s s' = k + 1 := by
      rw [h1]
      exact hk
    have h4 := add _ s (ih _ (Nat.add_right_cancel ((h2 _).symm.trans h3)))
    rwa [h1] at h4

/-! ### The equations have one solution -/

/-- The equations determine a probability measure. -/
theorem eq_of_succ_mul [Fintype S] {μ μ' : Measure (S → ℕ)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (r : S → ℝ≥0∞)
    (h : ∀ n s, ((n s + 1 : ℕ) : ℝ≥0∞) * μ {more n s} = r s * μ {n})
    (h' : ∀ n s, ((n s + 1 : ℕ) : ℝ≥0∞) * μ' {more n s} = r s * μ' {n}) : μ = μ' := by
  have hcross : ∀ n : S → ℕ, μ {n} * μ' {0} = μ' {n} * μ {0} := by
    intro n
    induction n using more_induction with
    | zero => exact mul_comm _ _
    | add n s ih =>
      have hc0 : ((n s + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      have hct : ((n s + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
      refine (ENNReal.mul_right_inj hc0 hct).1 ?_
      rw [← mul_assoc, ← mul_assoc, h n s, h' n s, mul_assoc, mul_assoc, ih]
  have htotal : ∀ (ρ : Measure (S → ℕ)) [IsProbabilityMeasure ρ], ∑' n, ρ {n} = 1 := fun ρ _ ↦ by
    have h1 := lintegral_countable' (μ := ρ) (fun _ : S → ℕ ↦ (1 : ℝ≥0∞))
    simp only [lintegral_one, measure_univ, one_mul] at h1
    exact h1.symm
  have h0 : μ' {0} = μ {0} := by
    have h1 : ∑' n, μ {n} * μ' {0} = ∑' n, μ' {n} * μ {0} := tsum_congr hcross
    rwa [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, htotal μ, htotal μ', one_mul,
      one_mul] at h1
  have hne : μ {0} ≠ 0 := by
    intro hz
    have hall : ∀ n : S → ℕ, μ {n} = 0 := by
      intro n
      induction n using more_induction with
      | zero => exact hz
      | add n s ih =>
        have h2 := h n s
        rw [ih, mul_zero] at h2
        exact (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
    have h1 := htotal μ
    rw [tsum_congr hall, tsum_zero] at h1
    exact zero_ne_one h1
  refine Measure.ext_of_singleton fun n ↦ ?_
  have h1 := hcross n
  rw [h0] at h1
  exact (ENNReal.mul_left_inj hne (measure_ne_top μ _)).1 h1

theorem succ_mul_poissonMeasure (r : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ≥0∞) * ProbabilityTheory.poissonMeasure r {n + 1} =
      r * ProbabilityTheory.poissonMeasure r {n} := by
  have key : ∀ A E Q R F : ℝ, A ≠ 0 → A * (E * (Q * R) / (A * F)) = R * (E * Q / F) :=
    fun A E Q R F hA ↦ by
      rw [← mul_div_assoc, mul_div_mul_left _ _ hA]
      ring
  rw [ProbabilityTheory.poissonMeasure_singleton, ProbabilityTheory.poissonMeasure_singleton,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul r.coe_nonneg,
    Nat.factorial_succ, Nat.cast_mul, pow_succ]
  exact congrArg ENNReal.ofReal (key _ _ _ _ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)))

theorem succ_mul_pi_poissonMeasure [Fintype S] (r : S → ℝ≥0) (n : S → ℕ) (s : S) :
    ((n s + 1 : ℕ) : ℝ≥0∞) *
        Measure.pi (fun s ↦ ProbabilityTheory.poissonMeasure (r s)) {more n s} =
      r s * Measure.pi (fun s ↦ ProbabilityTheory.poissonMeasure (r s)) {n} := by
  rw [Measure.pi_singleton, Measure.pi_singleton,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), more_self, ← mul_assoc,
    ← mul_assoc, succ_mul_poissonMeasure]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun s' hs' ↦ ?_)
  rw [more_of_ne n (Finset.ne_of_mem_erase hs')]

/-! ### The numbers of rings of a clock -/

/-- The number of rings in each class of times. -/
def counts (c : ℝ → S) (r : Reading) (s : S) : ℕ :=
  (Finset.univ.filter fun j : Fin r.1 ↦ c (r.2 j) = s).card

theorem counts_eq_sum (c : ℝ → S) (r : Reading) (s : S) :
    counts c r s = ∑ j : Fin r.1, if c (r.2 j) = s then 1 else 0 :=
  Finset.card_filter _ _

/-- One ring is taken away. -/
theorem counts_dropRing (c : ℝ → S) (r : Reading) (i : Fin r.1) (s : S) :
    counts c r s = counts c (dropRing r i) s + if c (r.2 i) = s then 1 else 0 := by
  obtain ⟨k, g⟩ := r
  cases k with
  | zero => exact i.elim0
  | succ k =>
    have h1 : ∑ j : Fin (k + 1), (if c (g j) = s then 1 else 0) =
        (if c (g i) = s then 1 else 0) + ∑ j : Fin k, if c (g (i.succAbove j)) = s then 1 else 0 :=
      Fin.sum_univ_succAbove _ i
    exact ((counts_eq_sum c ⟨k + 1, g⟩ s).trans h1).trans ((Nat.add_comm _ _).trans
      (congrArg (· + _) (counts_eq_sum c ⟨k, fun j ↦ g (i.succAbove j)⟩ s).symm))

/-- Without a ring of the class `s` the numbers are `n` exactly if they were `more n s`. -/
theorem counts_dropRing_eq_iff (c : ℝ → S) (r : Reading) (i : Fin r.1) (n : S → ℕ) {s : S}
    (hi : c (r.2 i) = s) : counts c (dropRing r i) = n ↔ counts c r = more n s := by
  have h : ∀ s', counts c r s' = counts c (dropRing r i) s' + if s = s' then 1 else 0 :=
    fun s' ↦ by rw [counts_dropRing c r i s', hi]
  constructor
  · intro e
    funext s'
    rw [h s', e]
    rfl
  · intro e
    funext s'
    have h1 : n s' + (if s = s' then 1 else 0) =
        counts c (dropRing r i) s' + if s = s' then 1 else 0 := (congrFun e s').symm.trans (h s')
    exact (Nat.add_right_cancel h1).symm

variable [MeasurableSpace S] [MeasurableSingletonClass S]

theorem measurable_counts {c : ℝ → S} (hc : Measurable c) : Measurable (counts c) := by
  refine measurable_pi_iff.2 fun s B hB ↦ measurableSet_rings.2 fun k ↦ ?_
  have h : Measurable fun g : Fin k → ℝ ↦ ∑ j : Fin k, if c (g j) = s then 1 else 0 :=
    Finset.measurable_fun_sum _ fun j _ ↦ Measurable.ite
      ((hc.comp (measurable_pi_apply j)) (measurableSet_singleton s)) measurable_const
      measurable_const
  have e : (fun g : Fin k → ℝ ↦ counts c ⟨k, g⟩ s) =
      fun g ↦ ∑ j : Fin k, if c (g j) = s then 1 else 0 :=
    funext fun g ↦ counts_eq_sum c ⟨k, g⟩ s
  have h' : Measurable fun g : Fin k → ℝ ↦ counts c ⟨k, g⟩ s := by
    rw [e]
    exact h
  exact h' hB

variable [Fintype S]

/-- **Mecke's formula for the numbers of rings.** -/
theorem succ_mul_measure_counts (ν : Measure ℝ) [IsFiniteMeasure ν] {c : ℝ → S}
    (hc : Measurable c) (n : S → ℕ) (s : S) :
    ((n s + 1 : ℕ) : ℝ≥0∞) * poissonClock ν (counts c ⁻¹' {more n s}) =
      ν (c ⁻¹' {s}) * poissonClock ν (counts c ⁻¹' {n}) := by
  have hN : ∀ m : S → ℕ, MeasurableSet (counts c ⁻¹' {m}) := fun m ↦
    measurable_counts hc (measurableSet_singleton m)
  have hs : MeasurableSet (c ⁻¹' {s}) := hc (measurableSet_singleton s)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → Reading → ℝ≥0∞, ∀ t r, Φ t r =
      (c ⁻¹' {s}).indicator 1 t * (counts c ⁻¹' {n}).indicator 1 r := ⟨_, fun _ _ ↦ rfl⟩
  have hm : Measurable (Function.uncurry Φ) := by
    have e : Function.uncurry Φ = fun p : ℝ × Reading ↦
        (c ⁻¹' {s}).indicator 1 p.1 * (counts c ⁻¹' {n}).indicator 1 p.2 :=
      funext fun p ↦ hΦ p.1 p.2
    rw [e]
    exact ((measurable_one.indicator hs).comp measurable_fst).mul
      ((measurable_one.indicator (hN n)).comp measurable_snd)
  have hleft : ∀ r : Reading, ∑ i : Fin r.1, Φ (r.2 i) (dropRing r i) =
      ((n s + 1 : ℕ) : ℝ≥0∞) * (counts c ⁻¹' {more n s}).indicator 1 r := fun r ↦ by
    by_cases hr : counts c r = more n s
    · have h1 : ∀ i : Fin r.1, Φ (r.2 i) (dropRing r i) = if c (r.2 i) = s then 1 else 0 :=
        fun i ↦ by
          rw [hΦ]
          by_cases hi : c (r.2 i) = s
          · rw [if_pos hi, Set.indicator_of_mem (show r.2 i ∈ c ⁻¹' {s} from hi),
              Set.indicator_of_mem (show dropRing r i ∈ counts c ⁻¹' {n} from
                (counts_dropRing_eq_iff c r i n hi).2 hr), Pi.one_apply, Pi.one_apply, mul_one]
          · rw [if_neg hi, Set.indicator_of_notMem (show r.2 i ∉ c ⁻¹' {s} from hi), zero_mul]
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, ← Finset.natCast_card_filter,
        Set.indicator_of_mem (show r ∈ counts c ⁻¹' {more n s} from hr), Pi.one_apply, mul_one]
      have h2 : counts c r s = n s + 1 := by rw [hr, more_self]
      exact congrArg Nat.cast h2
    · rw [Set.indicator_of_notMem (show r ∉ counts c ⁻¹' {more n s} from hr), mul_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hΦ]
      by_cases hi : c (r.2 i) = s
      · rw [Set.indicator_of_notMem (show dropRing r i ∉ counts c ⁻¹' {n} from
          fun h ↦ hr ((counts_dropRing_eq_iff c r i n hi).1 h)), mul_zero]
      · rw [Set.indicator_of_notMem (show r.2 i ∉ c ⁻¹' {s} from hi), zero_mul]
  have hright : ∀ t : ℝ, ∫⁻ r, Φ t r ∂poissonClock ν =
      (c ⁻¹' {s}).indicator 1 t * poissonClock ν (counts c ⁻¹' {n}) := fun t ↦ by
    simp only [hΦ]
    rw [lintegral_const_mul _ (measurable_one.indicator (hN n)), lintegral_indicator_one (hN n)]
  have key := lintegral_sum_rings ν Φ hm
  rw [lintegral_congr hleft, lintegral_congr hright,
    lintegral_const_mul _ (measurable_one.indicator (hN _)), lintegral_indicator_one (hN _),
    lintegral_mul_const _ (measurable_one.indicator hs), lintegral_indicator_one hs] at key
  exact key

/-- **The numbers of rings in disjoint sets of times are independent**, each with a Poisson law. -/
theorem map_counts (ν : Measure ℝ) [IsFiniteMeasure ν] {c : ℝ → S} (hc : Measurable c) :
    (poissonClock ν).map (counts c) =
      Measure.pi fun s ↦ ProbabilityTheory.poissonMeasure (ν (c ⁻¹' {s})).toNNReal := by
  have hm := measurable_counts hc
  have : IsProbabilityMeasure ((poissonClock ν).map (counts c)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h1 : ∀ n s, ((n s + 1 : ℕ) : ℝ≥0∞) * (poissonClock ν).map (counts c) {more n s} =
      ((ν (c ⁻¹' {s})).toNNReal : ℝ≥0∞) * (poissonClock ν).map (counts c) {n} := fun n s ↦ by
    rw [Measure.map_apply hm (measurableSet_singleton _),
      Measure.map_apply hm (measurableSet_singleton _), ENNReal.coe_toNNReal (measure_ne_top ν _)]
    exact succ_mul_measure_counts ν hc n s
  exact eq_of_succ_mul (fun s ↦ ((ν (c ⁻¹' {s})).toNNReal : ℝ≥0∞)) h1
    fun n s ↦ succ_mul_pi_poissonMeasure (fun s ↦ (ν (c ⁻¹' {s})).toNNReal) n s

end KExclusionFlux.KExclusion
