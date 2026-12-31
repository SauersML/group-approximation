/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Cells

/-!
# The irregularity at a cell (section 5 of chapter 1)

The scales are `a j = 400 * sc j ^ 10 = a 0 * 2 ^ j`. The cell `q` is regular from the scale `j`
on if the points near it are not too many and do not leave large holes, and all rings around it from
this scale on are good. This fails with probability stretched exponentially small in the scale.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Linear ProximityRoutesKPZ.Good
open ProximityRoutesKPZ.Fence ProximityRoutesKPZ.Cells
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Irregular

universe u

/-- The small side at the scale `j`. -/
noncomputable def sc (j : ℕ) : ℝ := 4 * (2 : ℝ) ^ ((j : ℝ) / 10)

/-- The radius at the scale `j`. -/
noncomputable def sa (j : ℕ) : ℝ := Fence.rad (sc j)

lemma four_le_sc (j : ℕ) : 4 ≤ sc j := by
  unfold sc
  have : (1 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / 10) := Real.one_le_rpow one_le_two (by positivity)
  linarith

lemma sa_eq (j : ℕ) : sa j = 400 * 4 ^ 10 * 2 ^ j := by
  have e : ((2 : ℝ) ^ ((j : ℝ) / 10)) ^ 10 = 2 ^ j := by
    rw [← Real.rpow_mul_natCast zero_le_two]
    have : (j : ℝ) / 10 * (10 : ℕ) = j := by
      push_cast
      ring
    rw [this, Real.rpow_natCast]
  unfold sa Fence.rad sc
  rw [mul_pow, e]
  ring

lemma tendsto_sc : Tendsto sc atTop atTop := by
  refine Tendsto.const_mul_atTop four_pos ?_
  have : (fun j : ℕ => (2 : ℝ) ^ ((j : ℝ) / 10)) = fun j : ℕ => ((2 : ℝ) ^ (1 / 10 : ℝ)) ^ j := by
    funext j
    rw [← Real.rpow_mul_natCast zero_le_two]
    congr 1
    ring
  rw [this]
  exact tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow one_lt_two (by norm_num))

/-- The ring at the scale `j` around `p` is good and does not hold too many points. -/
def Ring (V : Set ℂ) (j : ℕ) (p : ℂ) : Prop :=
  AllGood V (sc j) p ∧
    (V ∩ (ball p (4 * sa j) \ closedBall p (sa j))).ncard ≤ ⌊sa j ^ 3⌋₊

/-- The points near the cell leave no large holes and are not too many. -/
def In (V : Set ℂ) (j : ℕ) (q : ℤ × ℤ) : Prop :=
  (∃ s : ℕ, 10 ≤ s ∧ 22 * (s : ℝ) ≤ sa j ∧ Occ V q s) ∧
    (V ∩ ball (xc q) (sa j)).ncard ≤ ⌊sa j ^ 3⌋₊

/-- All rings around the cell from the scale `j` on are good. -/
def Out (V : Set ℂ) (j : ℕ) (q : ℤ × ℤ) : Prop := ∀ i, j ≤ i → Ring V i (xc q)

/-- The irregularity of the cell is at most `j`. -/
def Reg (V : Set ℂ) (j : ℕ) (q : ℤ × ℤ) : Prop := In V j q ∧ Out V j q

lemma sa_mono {i j : ℕ} (h : i ≤ j) : sa i ≤ sa j := by
  rw [sa_eq, sa_eq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two h) (by norm_num)

lemma one_le_sa (j : ℕ) : 1 ≤ sa j := by
  rw [sa_eq]
  have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  linarith

lemma In.mono {V : Set ℂ} {q : ℤ × ℤ} {i j : ℕ} (hfin : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite)
    (hij : i ≤ j) (h : In V i q) (hj : (V ∩ ball (xc q) (sa j)).ncard ≤ ⌊sa j ^ 3⌋₊) :
    In V j q := by
  obtain ⟨⟨s, h1, h2, h3⟩, -⟩ := h
  exact ⟨⟨s, h1, h2.trans (sa_mono hij), h3⟩, hj⟩

/-! ### Measurability -/

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}

lemma measurableSet_occ (h : IsPoissonProcess P ω) (q : ℤ × ℤ) {s : ℝ} (hs : 0 < s) :
    MeasurableSet {a | Occ (ω a) q s} := by
  set I : Set (ℤ × ℤ) := (fun w => idx s (w - xc q)) '' ball (xc q) (20 * s) with hI
  have e : {a | Occ (ω a) q s} = ⋂ i ∈ I, {a | ∃ v ∈ ω a, v ∈ {v | idx s (v - xc q) = i}} := by
    ext a
    simp only [mem_iInter]
    constructor
    · rintro g i ⟨w, hw, rfl⟩
      exact g w hw
    · intro g w hw
      exact g _ ⟨w, hw, rfl⟩
  rw [e]
  refine MeasurableSet.biInter (to_countable I) fun i _ => ?_
  have hr : Meas.RandomPoints ω := ⟨h.locallyFinite, h.measurable_count⟩
  have hm : MeasurableSet {v : ℂ | idx s (v - xc q) = i} :=
    (measurableSet_square hs i).preimage (measurable_id.sub_const _)
  exact hr.meas_exists (f := id) measurable_id (G := Prod.snd ⁻¹' _) (hm.preimage measurable_snd)

lemma measurableSet_allGood (h : IsPoissonProcess P ω) (j : ℕ) (p : ℂ) :
    MeasurableSet {a | AllGood (ω a) (sc j) p} := by
  have e : {a | AllGood (ω a) (sc j) p} = ⋂ i : ℤ × ℤ,
      ⋂ _ : ∃ w ∈ Fence.ring (sc j) p (11 / 10) (39 / 10), w ∈ Good.sq (Fence.ctr (sc j) p i) (sc j ^ 10 / 2),
        {a | IsGood (ω a) (sc j) (Fence.ctr (sc j) p i)} := by
    ext a
    simp only [mem_iInter]
    constructor
    · rintro g i ⟨w, hw, hwi⟩
      exact g i w hw hwi
    · intro g i w hw hwi
      exact g i ⟨w, hw, hwi⟩
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
  have m := seen_good h (four_le_sc j) (Fence.ctr (sc j) p i)
  have le : seen ω (Good.sq (Fence.ctr (sc j) p i) (5 * sc j ^ 10)) ≤ ‹MeasurableSpace Ω› := by
    have : Measurable fun a (A : Inside (Good.sq (Fence.ctr (sc j) p i) (5 * sc j ^ 10))) =>
        (ω a ∩ A.1).ncard :=
      Measurable.of_eval fun A => h.measurable_count _ A.2.1 A.2.2.1
    exact this.comap_le
  exact le _ m

lemma measurableSet_ncard_le (h : IsPoissonProcess P ω) {A : Set ℂ} (hA : MeasurableSet A)
    (hAb : Bornology.IsBounded A) (n : ℕ) : MeasurableSet {a | (ω a ∩ A).ncard ≤ n} :=
  h.measurable_count A hA hAb (measurableSet_Iic : MeasurableSet (Iic n))

lemma measurableSet_ring (h : IsPoissonProcess P ω) (j : ℕ) (p : ℂ) :
    MeasurableSet {a | Ring (ω a) j p} :=
  (measurableSet_allGood h j p).inter (measurableSet_ncard_le h
    (measurableSet_ball.diff measurableSet_closedBall) (isBounded_ball.subset sdiff_subset) _)

lemma measurableSet_in (h : IsPoissonProcess P ω) (j : ℕ) (q : ℤ × ℤ) :
    MeasurableSet {a | In (ω a) j q} := by
  have e : {a | In (ω a) j q} =
      (⋃ s : ℕ, ⋃ _ : 10 ≤ s ∧ 22 * (s : ℝ) ≤ sa j, {a | Occ (ω a) q s}) ∩
        {a | (ω a ∩ ball (xc q) (sa j)).ncard ≤ ⌊sa j ^ 3⌋₊} := by
    ext a
    simp only [mem_inter_iff, mem_iUnion]
    exact and_congr ⟨fun ⟨s, h1, h2, h3⟩ => ⟨s, ⟨h1, h2⟩, h3⟩,
      fun ⟨s, ⟨h1, h2⟩, h3⟩ => ⟨s, h1, h2, h3⟩⟩ Iff.rfl
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun hs => ?_)
    (measurableSet_ncard_le h measurableSet_ball isBounded_ball _)
  have : (0 : ℝ) < s := by
    have : 0 < s := by omega
    exact_mod_cast this
  exact measurableSet_occ h q this

lemma measurableSet_out (h : IsPoissonProcess P ω) (j : ℕ) (q : ℤ × ℤ) :
    MeasurableSet {a | Out (ω a) j q} := by
  have e : {a | Out (ω a) j q} = ⋂ i : ℕ, ⋂ _ : j ≤ i, {a | Ring (ω a) i (xc q)} := by
    ext a
    simp only [mem_iInter]
    rfl
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_ring h i _

/-! ### The probabilities -/

/-- Too many points in a disc are very unlikely. -/
lemma measure_many [IsProbabilityMeasure P] (h : IsPoissonProcess P ω) {A : Set ℂ}
    (hA : MeasurableSet A) {z : ℂ} {r : ℝ} (hr : 1 ≤ r) (hAr : A ⊆ closedBall z (4 * r))
    (hbig : 500 ≤ r) :
    P {a | ⌊r ^ 3⌋₊ < (ω a ∩ A).ncard} ≤ ENNReal.ofReal (Real.exp (-r ^ 3)) := by
  set n := ⌊r ^ 3⌋₊ + 1 with hn
  have hAb : Bornology.IsBounded A := isBounded_closedBall.subset hAr
  have hm := measure_many_le h hA hAb n
  have hr0 : 0 < r := by linarith
  have vA : volume A ≤ ENNReal.ofReal (64 * r ^ 2) := by
    refine (measure_mono hAr).trans ?_
    have hpie : ((NNReal.pi : ℝ≥0∞)) = ENNReal.ofReal Real.pi := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [Complex.volume_closedBall, hpie, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left Real.pi_le_four (show 0 ≤ (4 * r) ^ 2 by positivity)
    linarith
  have hf0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  have h1 : P {a | n ≤ (ω a ∩ A).ncard} ≤ ENNReal.ofReal ((64 * r ^ 2) ^ n / n.factorial) := by
    have hf : (0 : ℝ) < n.factorial := by positivity
    rw [ENNReal.ofReal_div_of_pos hf, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast, ENNReal.le_div_iff_mul_le (Or.inl hf0)
        (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
    exact hm.trans (pow_le_pow_left₀ zero_le vA n)
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  refine (pow_div_factorial_le (by positivity) n).trans ?_
  have hn1 : r ^ 3 ≤ n := by
    rw [hn]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  have base : Real.exp 1 * (64 * r ^ 2) / n ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ hn0 (Real.exp_pos 1), one_mul]
    refine le_trans ?_ hn1
    have e3 : Real.exp 1 * 64 * Real.exp 1 ≤ r := by
      have h1 := Real.exp_one_lt_d9
      have := mul_le_mul h1.le h1.le (Real.exp_pos 1).le (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_right e3 (sq_nonneg r)
    have e : r * r ^ 2 = r ^ 3 := by ring
    linarith
  refine (pow_le_pow_left₀ (by positivity) base n).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by linarith)

/-- The squares which can meet a ring are not many. -/
lemma exists_squares : ∃ T : Finset (ℤ × ℤ), T.card = 3201 ^ 2 ∧
    ∀ (s : ℝ), 4 ≤ s → ∀ (p w : ℂ) (i : ℤ × ℤ), w ∈ Fence.ring s p (11 / 10) (39 / 10) →
      w ∈ Good.sq (Fence.ctr s p i) (s ^ 10 / 2) → i ∈ T := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 1600 := ⟨_, rfl⟩
  refine ⟨Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N, ?_,
    fun s hs p w i hw hwi => ?_⟩
  · have c : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
      rw [Int.card_Icc]
      omega
    rw [Finset.card_product, c, pow_two, show 2 * N + 1 = 3201 by omega]
  have s10 : 0 < s ^ 10 := pow_pos (by linarith) _
  have key : ∀ (x : ℝ) (k : ℤ), |x| ≤ 39 / 10 * (400 * s ^ 10) →
      |x - s ^ 10 * (k + 1 / 2)| ≤ s ^ 10 / 2 → k ∈ Finset.Icc (-(N : ℤ)) N := by
    intro x k h1 h2
    rw [abs_le] at h1 h2
    have hNr : (N : ℝ) = 1600 := by exact_mod_cast hN
    have u : (k : ℝ) * s ^ 10 ≤ (N : ℝ) * s ^ 10 := by rw [hNr]; linarith [h1.2, h2.1]
    have l : -(N : ℝ) * s ^ 10 ≤ k * s ^ 10 := by rw [hNr]; linarith [h1.1, h2.2]
    have u' := le_of_mul_le_mul_right u s10
    have l' := le_of_mul_le_mul_right l s10
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast l', by exact_mod_cast u'⟩
  have d : ‖w - p‖ ≤ 39 / 10 * (400 * s ^ 10) := by
    rw [← dist_eq_norm]
    exact hw.2
  have h1 := hwi.1
  have h2 := hwi.2
  simp only [Fence.ctr, Complex.add_re, Complex.add_im] at h1 h2
  refine Finset.mem_product.2 ⟨key (w - p).re i.1 ((Complex.abs_re_le_norm _).trans d) ?_,
    key (w - p).im i.2 ((Complex.abs_im_le_norm _).trans d) ?_⟩
  · rwa [Complex.sub_re, sub_sub]
  · rwa [Complex.sub_im, sub_sub]

/-- **The probability that a ring is not good.** -/
lemma eventually_ring [IsProbabilityMeasure P] : ∀ᶠ j : ℕ in atTop,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ p : ℂ,
      P {a | ¬ Ring (ω a) j p}
        ≤ ENNReal.ofReal ((3201 ^ 2 + 1) * Real.exp (-(sc j ^ 2 / 2))) := by
  have e1 := tendsto_sc.eventually eventually_badBound_le
  filter_upwards [e1, tendsto_sc.eventually (eventually_ge_atTop 4)] with j hj h4 Ω _ P _ ω h p
  set s := sc j with hs
  have hsm := small h4
  have big : 500 ≤ sa j := by
    rw [sa_eq]
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    linarith
  obtain ⟨squares, cardS, mem_squares⟩ := exists_squares
  have split : {a | ¬ Ring (ω a) j p} ⊆
      (⋃ i ∈ squares, {a | ¬ IsGood (ω a) s (Fence.ctr s p i)}) ∪
        {a | ⌊sa j ^ 3⌋₊ < (ω a ∩ (ball p (4 * sa j) \ closedBall p (sa j))).ncard} := by
    intro a ha
    by_contra hcon
    simp only [mem_union, mem_iUnion, mem_setOf_eq, not_or, not_exists, not_not, not_lt] at hcon
    exact ha ⟨fun i w hw hwi => hcon.1 i (mem_squares s h4 p w i hw hwi), hcon.2⟩
  refine (measure_mono split).trans ((measure_union_le _ _).trans ?_)
  have t1 : P (⋃ i ∈ squares, {a | ¬ IsGood (ω a) s (Fence.ctr s p i)})
      ≤ ENNReal.ofReal (3201 ^ 2 * Real.exp (-(s ^ 2 / 2))) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      (measure_not_good_le h h4 (Fence.ctr s p i)).trans (ENNReal.ofReal_le_ofReal hj)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, cardS, ENNReal.ofReal_mul (by positivity)]
    norm_num
  have t2 : P {a | ⌊sa j ^ 3⌋₊ < (ω a ∩ (ball p (4 * sa j) \ closedBall p (sa j))).ncard}
      ≤ ENNReal.ofReal (Real.exp (-(s ^ 2 / 2))) := by
    refine (measure_many h (measurableSet_ball.diff measurableSet_closedBall) (one_le_sa j)
      (sdiff_subset.trans ball_subset_closedBall) big).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
    have h1 : s ≤ sa j := by
      unfold sa
      rw [← hs]
      linarith
    have h2 : s ^ 2 ≤ sa j ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    have h3 : sa j ^ 2 ≤ sa j ^ 3 := pow_le_pow_right₀ (one_le_sa j) (by norm_num)
    linarith [sq_nonneg s]
  refine (add_le_add t1 t2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Irregular
end ProximityRoutesKPZ
