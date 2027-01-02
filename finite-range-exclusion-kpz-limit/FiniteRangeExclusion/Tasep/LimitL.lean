/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Match
public import FiniteRangeExclusion.Tasep.DetLimit
public import FiniteRangeExclusion.Fredholm.Product

/-!
# The front of the data goes to infinity

The one sided kernels of data cut at distance `L` are bounded uniformly in `L`, and their
Fredholm determinants converge to the determinant of the extended kernel of `Challenge`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal NNReal Topology Nat

namespace FiniteRangeExclusion.Tasep

-- unfolding these integrals in a unification never ends

open Airy Donsker Fredholm

attribute [local irreducible] S scatterBM scatterInf hitValue hitValueInf

theorem exists_le_cubic (k a b : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ y : ℝ, 0 ≤ y → -(2 * k) * y ^ 3 + a * y ^ 2 + b * y ≤ -(k * y ^ 3) + C := by
  set Y : ℝ := max 1 ((|a| + |b|) / k) with hY
  have hY1 : 1 ≤ Y := le_max_left _ _
  refine ⟨(|a| + |b|) * Y ^ 2, fun y hy => ?_⟩
  have hab : 0 ≤ |a| + |b| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h1 : a * y ^ 2 ≤ |a| * y ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  have h2 : b * y ≤ |b| * y := mul_le_mul_of_nonneg_right (le_abs_self _) hy
  rcases le_or_gt Y y with h | h
  · have hy1 : 1 ≤ y := hY1.trans h
    have h3 : |b| * y ≤ |b| * y ^ 2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hy1 two_ne_zero) (abs_nonneg _)
    have h4 : |a| + |b| ≤ k * y := by
      have := (le_max_right 1 ((|a| + |b|) / k)).trans h
      rw [div_le_iff₀ hk] at this
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg y)
    have h6 : 0 ≤ (|a| + |b|) * Y ^ 2 := mul_nonneg hab (sq_nonneg _)
    nlinarith
  · have h3 : y ≤ Y ^ 2 := h.le.trans (le_self_pow₀ hY1 two_ne_zero)
    have h4 : y ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hy h.le 2
    have h5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg a)
    have h6 := mul_le_mul_of_nonneg_left h3 (abs_nonneg b)
    have h7 : 0 ≤ k * y ^ 3 := mul_nonneg hk.le (pow_nonneg hy 3)
    nlinarith

/-- Cubic decay along the barrier together with exponential decay in the level. -/
theorem exists_abs_S_shift_le {t : ℝ} (ht : 0 < t) (x A M lam : ℝ) (hA : 0 ≤ A)
    (hlam : 0 ≤ lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y p u : ℝ, 0 ≤ y → p ≤ A * (1 + y) → -M ≤ u →
      |S t (x - y) (u - p)|
        ≤ C * Real.exp (-(y ^ 3 / (3 * t ^ 2))) * Real.exp (-(lam * u)) := by
  set l : ℝ := lam + |x| / t + 1 with hl
  have hxt : 0 ≤ |x| / t := div_nonneg (abs_nonneg _) ht.le
  have hl0 : 0 < l := by linarith
  set e0 : ℝ := l - x / t with he0
  have he : lam ≤ e0 := by
    have : x / t ≤ |x| / t := div_le_div_of_nonneg_right (le_abs_self _) ht.le
    simp only [he0, hl]
    linarith
  set k : ℝ := 1 / (3 * t ^ 2) with hk
  have hk0 : 0 < k := by positivity
  set a : ℝ := 6 * k * x + A / t with ha
  set b : ℝ := -(6 * k * x ^ 2) + A * e0 + A / t + M / t with hb
  set c : ℝ := 2 * k * x ^ 3 + A * e0 + M * (e0 - lam) with hc
  obtain ⟨C0, h0⟩ := exists_le_cubic k a b hk0
  set E : ℝ := Real.sqrt (Real.pi / (t * l)) / (2 * Real.pi) with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨E * Real.exp (t * l ^ 3 / 3 + c + C0), by positivity, fun y p u hy hp hu => ?_⟩
  set η : ℝ := l + (y - x) / t with hη
  have eη : η = e0 + y / t := by
    rw [hη, he0]
    ring
  have hηlam : lam ≤ η := by
    rw [eη]
    have : 0 ≤ y / t := div_nonneg hy ht.le
    linarith
  have hη0 : 0 ≤ η := hlam.trans hηlam
  have etη : t * η + (x - y) = t * l := by
    rw [hη]
    field_simp
    ring
  have hpos : 0 < t * η + (x - y) := by
    rw [etη]
    positivity
  refine (abs_S_le ht.le (Or.inl ht) hpos).trans ?_
  rw [etη, mul_div_assoc, ← hE]
  have key : t * η ^ 3 / 3 + (x - y) * η ^ 2 - (u - p) * η
      ≤ t * l ^ 3 / 3 + c + C0 + -(y ^ 3 / (3 * t ^ 2)) + -(lam * u) := by
    have i1 : t * η ^ 3 / 3 + (x - y) * η ^ 2
        = t * l ^ 3 / 3 - l * (y - x) ^ 2 / t - 2 * k * (y - x) ^ 3 := by
      rw [hη, hk]
      field_simp
      ring
    have i2 : p * η ≤ A * (1 + y) * η := mul_le_mul_of_nonneg_right hp hη0
    have i3 : -(u * η) ≤ -(lam * u) + M * (η - lam) := by
      have := mul_le_mul_of_nonneg_right (show -u ≤ M by linarith) (sub_nonneg.2 hηlam)
      nlinarith
    have i4 : -(2 * k) * (y - x) ^ 3 + A * (1 + y) * η + M * (η - lam)
        = -(2 * k) * y ^ 3 + a * y ^ 2 + b * y + c := by
      rw [eη, ha, hb, hc]
      ring
    have i5 := h0 y hy
    have i6 : 0 ≤ l * (y - x) ^ 2 / t := div_nonneg (mul_nonneg hl0.le (sq_nonneg _)) ht.le
    have i7 : k * y ^ 3 = y ^ 3 / (3 * t ^ 2) := by
      rw [hk]
      ring
    rw [i1]
    linarith
  have e : E * Real.exp (t * l ^ 3 / 3 + c + C0) * Real.exp (-(y ^ 3 / (3 * t ^ 2)))
        * Real.exp (-(lam * u))
      = E * Real.exp (t * l ^ 3 / 3 + c + C0 + -(y ^ 3 / (3 * t ^ 2)) + -(lam * u)) := by
    rw [Real.exp_add _ (-(lam * u)), Real.exp_add _ (-(y ^ 3 / (3 * t ^ 2)))]
    ring
  rw [e, mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 key) hE0

/-- The kernel values seen from a fixed point `x`, as functions of the level. -/
theorem abs_S_level_le {t : ℝ} (ht : 0 < t) {x η : ℝ} (hη : 0 < t * η + x) (u w : ℝ) :
    |S t x (u - w)| ≤ Real.exp (t * η ^ 3 / 3 + x * η ^ 2) * Real.sqrt (Real.pi / (t * η + x))
      / (2 * Real.pi) * Real.exp (-(η * u)) * Real.exp (η * w) := by
  refine (abs_S_le ht.le (Or.inl ht) hη).trans_eq ?_
  have e : Real.exp (t * η ^ 3 / 3 + x * η ^ 2 - (u - w) * η)
      = Real.exp (t * η ^ 3 / 3 + x * η ^ 2) * Real.exp (-(η * u)) * Real.exp (η * w) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [e]
  ring

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

theorem scatterBM_const_mul (β : ℝ≥0 → ℝ) (V : ℝ≥0 → ℝ → ℝ) (c : ℝ) (T : ℝ≥0) (v : ℝ) :
    scatterBM P B β (fun y p => c * V y p) T v = c * scatterBM P B β V T v := by
  unfold scatterBM
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  unfold hitValue
  dsimp only
  split_ifs
  · rfl
  · rw [mul_zero]

set_option maxHeartbeats 1600000 in
/-- The two sided kernel at a finite horizon is bounded, uniformly in the shift. -/
theorem abs_twoSided_le [IsProbabilityMeasure P] (hW : StandardBM P B) {t : ℝ} (ht : 0 < t)
    {x x' lam : ℝ} (hlam : 0 < lam) (hx : |x| < t * lam) (hx' : |x'| < t * lam)
    {h : ℝ → ℝ} (hh : Continuous h) {A : ℝ} (hA : ∀ y, |h y| ≤ A * (1 + |y|)) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L R : ℝ≥0, 0 < L → 0 < R → ∀ u u' : ℝ, -M ≤ u → -M ≤ u' →
      |∫ v, S t (-x - L) (u - v)
          * scatterBM P B (fun y => h ((y : ℝ) - L))
              (fun y p => S t (x' - ((y : ℝ) - L)) (u' - p)) (L + R) v|
        ≤ C * Real.exp (-(lam * u)) * Real.exp (-(lam * u')) := by
  have hA0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (hA 0)
    simpa using this
  obtain ⟨C1, hC1, b1⟩ := exists_abs_S_shift_le ht (-x) A M lam hA0 hlam.le
  obtain ⟨C2, hC2, b2⟩ := exists_abs_S_shift_le ht x' A M lam hA0 hlam.le
  obtain ⟨K1, hK1, k1⟩ := exists_uniform_scatterBM_bound (P := P) (W := B) hW ht hA0 hC1
    (show 0 ≤ 2 * lam by positivity)
  obtain ⟨K2, hK2, k2⟩ := exists_uniform_scatterBM_bound (P := P) (W := B) hW ht hA0 hC2
    (show 0 ≤ 2 * lam by positivity)
  have p1 : 0 < t * lam + -x := by linarith [le_abs_self x]
  have p2 : 0 < t * lam + x' := by linarith [neg_abs_le x']
  set E1 : ℝ := Real.exp (t * lam ^ 3 / 3 + -x * lam ^ 2)
    * Real.sqrt (Real.pi / (t * lam + -x)) / (2 * Real.pi) with hE1
  set E2 : ℝ := Real.exp (t * lam ^ 3 / 3 + x' * lam ^ 2)
    * Real.sqrt (Real.pi / (t * lam + x')) / (2 * Real.pi) with hE2
  have hE10 : 0 ≤ E1 := by positivity
  have hE20 : 0 ≤ E2 := by positivity
  set D1 : ℝ → ℝ := (Iic (h 0)).indicator fun w => E1 * E2 * Real.exp (2 * lam * w) with hD1
  set D2 : ℝ → ℝ := (Ioi (h 0)).indicator fun w =>
    (K1 * E2 + E1 * K2) * Real.exp (-lam * w) + K1 * K2 * Real.exp (-(4 * lam) * w) with hD2
  have hD1i : Integrable D1 :=
    (integrable_indicator_iff measurableSet_Iic).2
      ((integrableOn_exp_mul_Iic (by positivity : 0 < 2 * lam) (h 0)).const_mul (E1 * E2))
  have hD2i : Integrable D2 :=
    (integrable_indicator_iff measurableSet_Ioi).2
      (Integrable.add
        ((exp_neg_integrableOn_Ioi (h 0) hlam).const_mul (K1 * E2 + E1 * K2))
        ((exp_neg_integrableOn_Ioi (h 0) (by positivity : 0 < 4 * lam)).const_mul (K1 * K2)))
  have hD10 : ∀ w, 0 ≤ D1 w := fun w =>
    indicator_nonneg (fun _ _ => by positivity) _
  have hD20 : ∀ w, 0 ≤ D2 w := fun w =>
    indicator_nonneg (fun _ _ => by positivity) _
  refine ⟨∫ w, (D1 w + D2 w), integral_nonneg fun w => add_nonneg (hD10 w) (hD20 w),
    fun L R hL hR u u' hu hu' => ?_⟩
  rw [integral_mul_scatterBM hW ht x x' u u' hh hA hL hR]
  set F : ℝ := Real.exp (-(lam * u)) * Real.exp (-(lam * u')) with hF
  have hF0 : 0 ≤ F := by positivity
  set βm : ℝ≥0 → ℝ := fun y => h (-(y : ℝ)) with hβm
  set βp : ℝ≥0 → ℝ := fun y => h y with hβp
  set Vm : ℝ≥0 → ℝ → ℝ := fun y p => S t (-x - y) (u - p) with hVm
  set Vp : ℝ≥0 → ℝ → ℝ := fun y p => S t (x' - y) (u' - p) with hVp
  have dm : FarDecay t βm (fun y p => Real.exp (lam * u) * Vm y p) A C1 := by
    have le : ∀ y : ℝ≥0, βm y ≤ A * (1 + y) := by
      intro y
      have := hA (-(y : ℝ))
      rw [abs_neg, NNReal.abs_eq] at this
      exact (le_abs_self _).trans this
    refine ⟨hh.comp NNReal.continuous_coe.neg, ?_, hA0, hC1, le, fun y p hp => ?_⟩
    · have := continuous_airyValue ht (-x) u 0
      simp only [sub_zero] at this
      exact continuous_const.mul this
    have b := b1 y p u y.coe_nonneg (hp.trans (le y)) hu
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le).trans_eq ?_
    rw [Real.exp_neg (lam * u)]
    field_simp
  have dp : FarDecay t βp (fun y p => Real.exp (lam * u') * Vp y p) A C2 := by
    have le : ∀ y : ℝ≥0, βp y ≤ A * (1 + y) := by
      intro y
      have := hA (y : ℝ)
      rw [NNReal.abs_eq] at this
      exact (le_abs_self _).trans this
    refine ⟨hh.comp NNReal.continuous_coe, ?_, hA0, hC2, le, fun y p hp => ?_⟩
    · have := continuous_airyValue ht x' u' 0
      simp only [sub_zero] at this
      exact continuous_const.mul this
    have b := b2 y p u' y.coe_nonneg (hp.trans (le y)) hu'
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le).trans_eq ?_
    rw [Real.exp_neg (lam * u')]
    field_simp
  have hm : ∀ᵐ w : ℝ, |scatterBM P B βm Vm L w|
      ≤ Real.exp (-(lam * u)) * (K1 * Real.exp (-(2 * lam * w))) := by
    filter_upwards [k1 _ _ dm L hL] with w hw
    rw [scatterBM_const_mul, abs_mul, abs_of_pos (Real.exp_pos _)] at hw
    rw [Real.exp_neg (lam * u), ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hw
  have hp : ∀ᵐ w : ℝ, |scatterBM P B βp Vp R w|
      ≤ Real.exp (-(lam * u')) * (K2 * Real.exp (-(2 * lam * w))) := by
    filter_upwards [k2 _ _ dp R hR] with w hw
    rw [scatterBM_const_mul, abs_mul, abs_of_pos (Real.exp_pos _)] at hw
    rw [Real.exp_neg (lam * u'), ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hw
  have hbound : ∀ᵐ w : ℝ, ‖scatterBM P B βm Vm L w * S t x' (u' - w)
        + S t (-x) (u - w) * scatterBM P B βp Vp R w
        - scatterBM P B βm Vm L w * scatterBM P B βp Vp R w‖ ≤ (D1 w + D2 w) * F := by
    filter_upwards [hm, hp] with w am ap
    have aA : |S t (-x) (u - w)| ≤ E1 * Real.exp (-(lam * u)) * Real.exp (lam * w) :=
      abs_S_level_le ht p1 u w
    have aB : |S t x' (u' - w)| ≤ E2 * Real.exp (-(lam * u')) * Real.exp (lam * w) :=
      abs_S_level_le ht p2 u' w
    rw [Real.norm_eq_abs]
    rcases le_or_gt w (h 0) with hw | hw
    · have e1 : scatterBM P B βm Vm L w = S t (-x) (u - w) := by
        have h0 : βm 0 = h 0 := by simp [hβm]
        rw [scatterBM_of_le hW dm.cont_barrier hL (by rw [h0]; exact hw)]
        simp [hVm]
      have e2 : scatterBM P B βp Vp R w = S t x' (u' - w) := by
        have h0 : βp 0 = h 0 := by simp [hβp]
        rw [scatterBM_of_le hW dp.cont_barrier hR (by rw [h0]; exact hw)]
        simp [hVp]
      rw [e1, e2, add_sub_cancel_right, abs_mul]
      refine (mul_le_mul aA aB (abs_nonneg _) (by positivity)).trans ?_
      have e3 : D2 w = 0 := indicator_of_notMem (Set.notMem_Ioi.2 hw) _
      have e4 : D1 w = E1 * E2 * Real.exp (2 * lam * w) := indicator_of_mem (Set.mem_Iic.2 hw) _
      have e5 : Real.exp (2 * lam * w) = Real.exp (lam * w) * Real.exp (lam * w) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [e3, e4, e5, add_zero, hF]
      exact le_of_eq (by ring)
    · have e3 : D1 w = 0 := indicator_of_notMem (Set.notMem_Iic.2 hw) _
      have e4 : D2 w = (K1 * E2 + E1 * K2) * Real.exp (-lam * w)
          + K1 * K2 * Real.exp (-(4 * lam) * w) := indicator_of_mem (Set.mem_Ioi.2 hw) _
      have x1 : Real.exp (-(2 * lam * w)) * Real.exp (lam * w) = Real.exp (-lam * w) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have x2 : Real.exp (-(2 * lam * w)) * Real.exp (-(2 * lam * w))
          = Real.exp (-(4 * lam) * w) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have q1 : |scatterBM P B βm Vm L w * S t x' (u' - w)|
          ≤ K1 * E2 * Real.exp (-lam * w) * F := by
        rw [abs_mul]
        refine (mul_le_mul am aB (abs_nonneg _) (by positivity)).trans_eq ?_
        rw [← x1, hF]
        ring
      have q2 : |S t (-x) (u - w) * scatterBM P B βp Vp R w|
          ≤ E1 * K2 * Real.exp (-lam * w) * F := by
        rw [abs_mul]
        refine (mul_le_mul aA ap (abs_nonneg _) (by positivity)).trans_eq ?_
        rw [← x1, hF]
        ring
      have q3 : |scatterBM P B βm Vm L w * scatterBM P B βp Vp R w|
          ≤ K1 * K2 * Real.exp (-(4 * lam) * w) * F := by
        rw [abs_mul]
        refine (mul_le_mul am ap (abs_nonneg _) (by positivity)).trans_eq ?_
        rw [← x2, hF]
        ring
      rw [e3, e4, zero_add]
      refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      refine (add_le_add (add_le_add q1 q2) q3).trans_eq ?_
      ring
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hD1i.add hD2i).mul_const F) hbound).trans_eq ?_
  rw [integral_mul_const, hF]
  simp only [Pi.add_apply, mul_assoc]

/-- The one sided kernel of the data cut at distance `L`, without its heat part. -/
noncomputable def frontMain (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (h : ℝ → ℝ) (t x x' : ℝ)
    (L : ℝ≥0) (u u' : ℝ) : ℝ :=
  ∫ v, S t (-x - L) (u - v)
    * scatterInf P B (fun y => h ((y : ℝ) - L))
        (fun y p => S t (x' - ((y : ℝ) - L)) (u' - p)) v

theorem abs_hitValueInf_le {t A C : ℝ} {β : ℝ≥0 → ℝ} {V : ℝ≥0 → ℝ → ℝ} (h : FarDecay t β V A C)
    {w : ℝ≥0 → ℝ} (hw : Continuous w) (v : ℝ) : |hitValueInf β V w v| ≤ C := by
  unfold hitValueInf
  split_ifs with hl
  swap
  · rw [abs_zero]
    exact h.nonneg_const
  have hg : Continuous fun y => β y - √2 * w y :=
    h.cont_barrier.sub (continuous_const.mul hw)
  have e := (ENNReal.coe_toNNReal hl.ne).symm
  have := le_of_hit_eq hg e
  exact h.bounded _ _ (by linarith)

theorem tendsto_hitValue_hitValueInf (β : ℝ≥0 → ℝ) (V : ℝ≥0 → ℝ → ℝ) (w : ℝ≥0 → ℝ) (v : ℝ)
    {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop) :
    Tendsto (fun i => hitValue β V (T i) w v) atTop (𝓝 (hitValueInf β V w v)) := by
  unfold hitValue hitValueInf
  set τ := hit (fun y => β y - √2 * w y) v with hτ
  by_cases hf : τ < ⊤
  · rw [if_pos hf]
    have e := (ENNReal.coe_toNNReal hf.ne).symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hT.eventually_gt_atTop τ.toNNReal] with i hi
    rw [if_pos]
    rw [e]
    exact ENNReal.coe_lt_coe.2 hi
  · rw [if_neg hf]
    refine tendsto_const_nhds.congr fun i => ?_
    rw [if_neg]
    exact fun hc => hf (hc.trans ENNReal.coe_lt_top)

theorem ae_measurable_hitValueInf [IsProbabilityMeasure P] (hW : StandardBM P B)
    {t A C : ℝ} {β : ℝ≥0 → ℝ} {V : ℝ≥0 → ℝ → ℝ} (h : FarDecay t β V A C) :
    ∀ᵐ v : ℝ, AEStronglyMeasurable (fun ω => hitValueInf β V (fun y => B y ω) v) P := by
  have hT : Tendsto (fun i : ℕ => (i : ℝ≥0) + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hm : ∀ᵐ v : ℝ, ∀ i : ℕ,
      AEStronglyMeasurable (fun ω => hitValue β V ((i : ℝ≥0) + 1) (fun y => B y ω) v) P :=
    ae_all_iff.2 fun i => ae_aestronglyMeasurable_hitValue hW h (by positivity)
  filter_upwards [hm] with v hv
  exact aestronglyMeasurable_of_tendsto_ae atTop hv
    (ae_of_all _ fun ω => tendsto_hitValue_hitValueInf β V _ v hT)

/-- The facts on the data shifted by `L`, uniformly in the level `u' ≥ -M`. -/
theorem exists_front_data [IsProbabilityMeasure P] (hW : StandardBM P B) {t : ℝ} (ht : 0 < t)
    (x' : ℝ) {h : ℝ → ℝ} (hh : Continuous h) {A : ℝ} (hA : ∀ y, |h y| ≤ A * (1 + |y|))
    (L : ℝ≥0) (M : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ A' C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      (∀ u' : ℝ, -M ≤ u' → FarDecay t (fun y => h ((y : ℝ) - L))
        (fun y p => S t (x' - ((y : ℝ) - L)) (u' - p)) A' C) ∧
      ∀ u' : ℝ, -M ≤ u' → ∀ R : ℝ≥0, 0 < R → ∀ᵐ v : ℝ,
        |scatterBM P B (fun y => h ((y : ℝ) - L))
            (fun y p => S t (x' - ((y : ℝ) - L)) (u' - p)) R v|
          ≤ K * Real.exp (-(lam * v)) := by
  have hA0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (hA 0)
    simpa using this
  set A' : ℝ := A * (1 + L) with hA'
  have hA'0 : 0 ≤ A' := mul_nonneg hA0 (by positivity)
  obtain ⟨C, hC, b⟩ := exists_abs_S_shift_le ht (x' + L) A' M 0 hA'0 le_rfl
  have dec : ∀ u' : ℝ, -M ≤ u' → FarDecay t (fun y => h ((y : ℝ) - L))
      (fun y p => S t (x' - ((y : ℝ) - L)) (u' - p)) A' C := by
    intro u' hu'
    have le : ∀ y : ℝ≥0, h ((y : ℝ) - L) ≤ A' * (1 + y) := by
      intro y
      refine (le_abs_self _).trans ((hA _).trans ?_)
      rw [hA', mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hA0
      have h1 : |(y : ℝ) - L| ≤ y + L := by
        refine (abs_sub _ _).trans_eq ?_
        rw [NNReal.abs_eq, NNReal.abs_eq]
      have h2 : (0 : ℝ) ≤ L * y := by positivity
      nlinarith [y.coe_nonneg, L.coe_nonneg]
    have e : ∀ (y : ℝ≥0), x' - ((y : ℝ) - L) = x' + L - y := fun y => by ring
    refine ⟨hh.comp (NNReal.continuous_coe.sub continuous_const), ?_, hA'0, hC, le,
      fun y p hp => ?_⟩
    · have := continuous_airyValue ht (x' + L) u' 0
      simp only [sub_zero] at this
      simp only [e]
      exact this
    have := b y p u' y.coe_nonneg (hp.trans (le y)) hu'
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one] at this
    rw [e]
    exact this
  obtain ⟨K, hK, k⟩ := exists_uniform_scatterBM_bound (P := P) (W := B) hW ht hA'0 hC hlam
  exact ⟨A', C, K, hC, hK, dec, fun u' hu' R hR => k _ _ (dec u' hu') R hR⟩

/-- The integrable majorant at a fixed shift. -/
theorem exists_front_majorant [IsProbabilityMeasure P] (hW : StandardBM P B) {t : ℝ} (ht : 0 < t)
    (x x' : ℝ) {h : ℝ → ℝ} (hh : Continuous h) {A : ℝ} (hA : ∀ y, |h y| ≤ A * (1 + |y|))
    (L : ℝ≥0) (M : ℝ) :
    ∃ A' C : ℝ, ∃ D : ℝ → ℝ, Integrable D ∧
      (∀ u' : ℝ, -M ≤ u' → FarDecay t (fun y => h ((y : ℝ) - L))
        (fun y p => S t (x' - ((y : ℝ) - L)) (u' - p)) A' C) ∧
      ∀ u u' : ℝ, -M ≤ u → -M ≤ u' → ∀ R : ℝ≥0, 0 < R → ∀ᵐ v : ℝ,
        |S t (-x - L) (u - v) * scatterBM P B (fun y => h ((y : ℝ) - L))
            (fun y p => S t (x' - ((y : ℝ) - L)) (u' - p)) R v| ≤ D v := by
  set η : ℝ := (|-x - (L : ℝ)| + 1) / t with hη
  have hη0 : 0 < η := div_pos (by positivity) ht
  have hpos : 0 < t * η + (-x - L) := by
    have e : t * η = |-x - (L : ℝ)| + 1 := by
      rw [hη]
      field_simp
    have := neg_abs_le (-x - (L : ℝ))
    linarith
  obtain ⟨_, C0, K0, _, hK0, _, k0⟩ := exists_front_data hW ht x' hh hA L M le_rfl
  obtain ⟨A', C, K, hC, hK, dec, k⟩ :=
    exists_front_data hW ht x' hh hA L M (show 0 ≤ 2 * η by positivity)
  set E : ℝ := Real.exp (t * η ^ 3 / 3 + (-x - L) * η ^ 2)
    * Real.sqrt (Real.pi / (t * η + (-x - L))) / (2 * Real.pi) with hE
  have hE0 : 0 ≤ E := by positivity
  set F : ℝ := E * Real.exp (η * M) with hF
  have hF0 : 0 ≤ F := by positivity
  set D : ℝ → ℝ := fun v => (Iic (0 : ℝ)).indicator (fun v => F * K0 * Real.exp (η * v)) v
    + (Ioi (0 : ℝ)).indicator (fun v => F * K * Real.exp (-η * v)) v with hD
  have hDi : Integrable D :=
    Integrable.add
      ((integrable_indicator_iff measurableSet_Iic).2
        ((integrableOn_exp_mul_Iic hη0 0).const_mul (F * K0)))
      ((integrable_indicator_iff measurableSet_Ioi).2
        ((exp_neg_integrableOn_Ioi 0 hη0).const_mul (F * K)))
  refine ⟨A', C, D, hDi, dec, fun u u' hu hu' R hR => ?_⟩
  filter_upwards [k0 u' hu' R hR, k u' hu' R hR] with v a0 a1
  have aS : |S t (-x - L) (u - v)| ≤ F * Real.exp (η * v) := by
    refine (abs_S_level_le ht hpos u v).trans ?_
    rw [← hE, hF]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hE0)
      (Real.exp_nonneg _)
    have := mul_le_mul_of_nonneg_left (show -u ≤ M by linarith) hη0.le
    linarith
  rw [abs_mul]
  rcases le_or_gt v 0 with hv | hv
  · have e1 : D v = F * K0 * Real.exp (η * v) := by
      simp only [hD]
      rw [indicator_of_mem (Set.mem_Iic.2 hv), indicator_of_notMem (Set.notMem_Ioi.2 hv), add_zero]
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one] at a0
    rw [e1]
    refine (mul_le_mul aS a0 (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  · have e1 : D v = F * K * Real.exp (-η * v) := by
      simp only [hD]
      rw [indicator_of_notMem (Set.notMem_Iic.2 hv), indicator_of_mem (Set.mem_Ioi.2 hv), zero_add]
    have e2 : Real.exp (η * v) * Real.exp (-(2 * η * v)) = Real.exp (-η * v) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e1, ← e2]
    refine (mul_le_mul aS a1 (abs_nonneg _) (by positivity)).trans_eq ?_
    ring

set_option maxHeartbeats 1600000 in
/-- The horizon can be taken to infinity in the one sided kernel. -/
theorem tendsto_frontMain [IsProbabilityMeasure P] (hW : StandardBM P B) {t : ℝ} (ht : 0 < t)
    (x x' u u' : ℝ) {h : ℝ → ℝ} (hh : Continuous h) {A : ℝ} (hA : ∀ y, |h y| ≤ A * (1 + |y|))
    {L : ℝ≥0} (hL : 0 < L) {R : ℕ → ℝ≥0} (hR0 : ∀ i, 0 < R i) (hR : Tendsto R atTop atTop) :
    Tendsto (fun i => ∫ v, S t (-x - L) (u - v) * scatterBM P B (fun y => h ((y : ℝ) - L))
        (fun y p => S t (x' - ((y : ℝ) - L)) (u' - p)) (L + R i) v) atTop
      (𝓝 (frontMain P B h t x x' L u u')) := by
  set M : ℝ := max (-u) (-u') with hM
  have hu : -M ≤ u := by linarith [le_max_left (-u) (-u')]
  have hu' : -M ≤ u' := by linarith [le_max_right (-u) (-u')]
  obtain ⟨A', C, D, hDi, dec, dom⟩ := exists_front_majorant hW ht x x' hh hA L M
  have hLR : ∀ i, 0 < L + R i := fun i => add_pos hL (hR0 i)
  have hT : Tendsto (fun i => L + R i) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_self) hR
  have hS : Continuous fun v => S t (-x - L) (u - v) :=
    (continuous_S ht).comp (continuous_const.prodMk (continuous_const.sub continuous_id))
  refine tendsto_integral_of_dominated_convergence D (fun i => ?_) hDi
    (fun i => dom u u' hu hu' _ (hLR i)) ?_
  · exact hS.aestronglyMeasurable.mul ((dec u' hu').aestronglyMeasurable_scatterBM hW (hLR i))
  · filter_upwards [ae_tendsto_scatterBM hW (dec u' hu') hLR hT] with v hv
    exact hv.const_mul _

set_option maxHeartbeats 1600000 in
/-- The one sided kernel depends continuously on the two levels. -/
theorem continuous_frontMain [IsProbabilityMeasure P] (hW : StandardBM P B) {t : ℝ}
    (ht : 0 < t) (x x' : ℝ) {h : ℝ → ℝ} (hh : Continuous h) {A : ℝ}
    (hA : ∀ y, |h y| ≤ A * (1 + |y|)) {L : ℝ≥0} (hL : 0 < L) :
    Continuous fun q : ℝ × ℝ => frontMain P B h t x x' L q.1 q.2 := by
  refine continuous_iff_seqContinuous.2 fun q q₀ hq => ?_
  have h1 : Tendsto (fun n => (q n).1) atTop (𝓝 q₀.1) := (continuous_fst.tendsto q₀).comp hq
  have h2 : Tendsto (fun n => (q n).2) atTop (𝓝 q₀.2) := (continuous_snd.tendsto q₀).comp hq
  obtain ⟨M1, hM1⟩ := h1.bddBelow_range
  obtain ⟨M2, hM2⟩ := h2.bddBelow_range
  set M : ℝ := max (max (-M1) (-M2)) (max (-q₀.1) (-q₀.2)) with hM
  have a1 : ∀ n, -M ≤ (q n).1 := fun n => by
    have := hM1 (mem_range_self n)
    have := (le_max_left (-M1) (-M2)).trans (le_max_left _ (max (-q₀.1) (-q₀.2)))
    linarith
  have a2 : ∀ n, -M ≤ (q n).2 := fun n => by
    have := hM2 (mem_range_self n)
    have := (le_max_right (-M1) (-M2)).trans (le_max_left _ (max (-q₀.1) (-q₀.2)))
    linarith
  have b1 : -M ≤ q₀.1 := by
    have := (le_max_left (-q₀.1) (-q₀.2)).trans (le_max_right (max (-M1) (-M2)) _)
    linarith
  have b2 : -M ≤ q₀.2 := by
    have := (le_max_right (-q₀.1) (-q₀.2)).trans (le_max_right (max (-M1) (-M2)) _)
    linarith
  obtain ⟨A', C, D, hDi, dec, dom⟩ := exists_front_majorant hW ht x x' hh hA L M
  have hT : Tendsto (fun i : ℕ => (i : ℝ≥0) + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hT0 : ∀ i : ℕ, (0 : ℝ≥0) < i + 1 := fun i => by positivity
  set V : ℝ → ℝ≥0 → ℝ → ℝ := fun u' y p => S t (x' - ((y : ℝ) - L)) (u' - p) with hV
  set β : ℝ≥0 → ℝ := fun y => h ((y : ℝ) - L) with hβ
  set G : ℝ → ℝ → ℝ → ℝ := fun u u' v => S t (-x - L) (u - v) * scatterInf P B β (V u') v with hG
  have lim : ∀ u', -M ≤ u' → ∀ᵐ v : ℝ,
      Tendsto (fun i : ℕ => scatterBM P B β (V u') (i + 1) v) atTop
        (𝓝 (scatterInf P B β (V u') v)) := fun u' hu' =>
    ae_tendsto_scatterBM hW (dec u' hu') hT0 hT
  have hSc : ∀ u, Continuous fun v => S t (-x - L) (u - v) := fun u =>
    (continuous_S ht).comp (continuous_const.prodMk (continuous_const.sub continuous_id))
  have meas : ∀ u u', -M ≤ u' → AEStronglyMeasurable (G u u') volume := by
    intro u u' hu'
    refine (hSc u).aestronglyMeasurable.mul ?_
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun i => (dec u' hu').aestronglyMeasurable_scatterBM hW (hT0 i)) (lim u' hu')
  have bound : ∀ u u', -M ≤ u → -M ≤ u' → ∀ᵐ v : ℝ, ‖G u u' v‖ ≤ D v := by
    intro u u' hu hu'
    have all : ∀ᵐ v : ℝ, ∀ i : ℕ,
        |S t (-x - L) (u - v) * scatterBM P B β (V u') (i + 1) v| ≤ D v :=
      ae_all_iff.2 fun i => dom u u' hu hu' _ (hT0 i)
    filter_upwards [all, lim u' hu'] with v hv hl
    exact le_of_tendsto' (hl.const_mul _).abs hv
  change Tendsto (fun n => ∫ v, G (q n).1 (q n).2 v) atTop (𝓝 (∫ v, G q₀.1 q₀.2 v))
  refine tendsto_integral_of_dominated_convergence D (fun n => meas _ _ (a2 n)) hDi
    (fun n => bound _ _ (a1 n) (a2 n)) ?_
  have m1 : ∀ᵐ v : ℝ, ∀ n,
      AEStronglyMeasurable (fun ω => hitValueInf β (V (q n).2) (fun y => B y ω) v) P :=
    ae_all_iff.2 fun n => ae_measurable_hitValueInf hW (dec _ (a2 n))
  filter_upwards [m1] with v hv
  refine Tendsto.mul ?_ ?_
  · have := ((continuous_S ht).comp (continuous_const.prodMk
      (continuous_id.sub continuous_const) : Continuous fun u => (-x - (L : ℝ), u - v))).tendsto
      q₀.1
    exact this.comp h1
  unfold scatterInf
  refine tendsto_integral_of_dominated_convergence (fun _ => C) hv (integrable_const C)
    (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · rw [Real.norm_eq_abs]
    exact abs_hitValueInf_le (dec _ (a2 n)) (hW.continuous ω) v
  unfold hitValueInf
  split_ifs
  swap
  · exact tendsto_const_nhds
  simp only [hV]
  exact ((continuous_S ht).comp (continuous_const.prodMk
    (continuous_id.sub continuous_const))).tendsto q₀.2 |>.comp h2

/-- The one sided kernels converge to the integral part of the extended kernel. -/
theorem tendsto_frontMain_atTop [IsProbabilityMeasure P] (hW : StandardBM P B) {t : ℝ}
    (ht : 0 < t) (x x' u u' : ℝ) {h : ℝ → ℝ} (hh : Continuous h) {A : ℝ}
    (hA : ∀ y, |h y| ≤ A * (1 + |y|)) {L : ℕ → ℝ≥0} (hL0 : ∀ i, 0 < L i)
    (hL : Tendsto L atTop atTop) :
    Tendsto (fun i => frontMain P B h t x x' (L i) u u') atTop
      (𝓝 (∫ w, (scatterInf P B (fun y => h (-(y : ℝ))) (fun y p => S t (-x - y) (u - p)) w
              * S t x' (u' - w)
          + S t (-x) (u - w)
              * scatterInf P B (fun y => h y) (fun y p => S t (x' - y) (u' - p)) w
          - scatterInf P B (fun y => h (-(y : ℝ))) (fun y p => S t (-x - y) (u - p)) w
            * scatterInf P B (fun y => h y) (fun y p => S t (x' - y) (u' - p)) w))) := by
  set F : ℕ → ℝ≥0 → ℝ := fun i R => ∫ v, S t (-x - L i) (u - v)
    * scatterBM P B (fun y => h ((y : ℝ) - L i))
        (fun y p => S t (x' - ((y : ℝ) - L i)) (u' - p)) (L i + R) v with hF
  have hT : Tendsto (fun n : ℕ => (n : ℝ≥0) + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have pick : ∀ i : ℕ, ∃ R : ℝ≥0, (i : ℝ≥0) + 1 ≤ R ∧
      dist (F i R) (frontMain P B h t x x' (L i) u u') < 1 / ((i : ℝ) + 1) := by
    intro i
    have h1 := tendsto_frontMain hW ht x x' u u' hh hA (hL0 i)
      (R := fun n => (n : ℝ≥0) + 1) (fun n => by positivity) hT
    have h2 := Metric.tendsto_nhds.1 h1 (1 / ((i : ℝ) + 1)) (by positivity)
    obtain ⟨n, hn, hn'⟩ := (h2.and (hT.eventually_ge_atTop ((i : ℝ≥0) + 1))).exists
    exact ⟨(n : ℝ≥0) + 1, hn', hn⟩
  choose R hR1 hR2 using pick
  have hR : Tendsto R atTop atTop := tendsto_atTop_mono hR1 hT
  have hR0 : ∀ i, 0 < R i := fun i => lt_of_lt_of_le (by positivity) (hR1 i)
  have key := tendsto_integral_twoSided hW ht x x' u u' hh hA hL0 hR0 hL hR
  refine key.congr_dist ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => (hR2 i).le) ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The extended kernel of `Challenge` through the scattering of a version of the motion. -/
theorem extKernel_eq_integral {W : ℝ≥0 → Ω → ℝ} (eq : ∀ᵐ ω ∂P, ∀ s, B s ω = W s ω) {t : ℝ}
    (ht : 0 < t) (h : ℝ → ℝ) (x u x' u' : ℝ) :
    extKernel P W h t x u x' u'
      = (if x < x' then -heatKernel (x' - x) u u' else 0)
        + ∫ w, (scatterInf P B (fun y => h (-(y : ℝ))) (fun y p => S t (-x - y) (u - p)) w
              * S t x' (u' - w)
          + S t (-x) (u - w)
              * scatterInf P B (fun y => h y) (fun y p => S t (x' - y) (u' - p)) w
          - scatterInf P B (fun y => h (-(y : ℝ))) (fun y p => S t (-x - y) (u - p)) w
            * scatterInf P B (fun y => h y) (fun y p => S t (x' - y) (u' - p)) w) := by
  unfold extKernel
  congr 1
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [hitKernel_eq_scatterInf eq ht, sKernel_eq_S ht]

theorem det_minor_conj {α : Type*} [MeasurableSpace α] (K : α → α → ℝ) (w : α → ℝ)
    (hw : ∀ x, w x ≠ 0) {n : ℕ} (z : Fin n → α) :
    (minor (fun x y => w x * K x y / w y) z).det = (minor K z).det := by
  have e : minor (fun x y => w x * K x y / w y) z
      = Matrix.diagonal (fun i => w (z i)) * minor K z * Matrix.diagonal (fun i => (w (z i))⁻¹) := by
    ext i j
    simp only [minor, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv]
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Finset.prod_inv_distrib, mul_right_comm, mul_inv_cancel₀, one_mul]
  exact Finset.prod_ne_zero_iff.2 fun i _ => hw _

theorem cut_conj {α : Type*} (V : Set α) (w : α → ℝ) (J : α → α → ℝ) :
    (Fredholm.cut V fun z z' => w z * J z z' / w z')
      = fun z z' => w z * Fredholm.cut V J z z' / w z' := by
  funext z z'
  unfold Fredholm.cut
  split_ifs
  · rfl
  · rw [mul_zero, zero_div]

/-- The series of `Challenge` is the Fredholm determinant on `Fin m × ℝ`, after any
conjugation that makes the kernel dominated. -/
theorem fredholm_of_dominated {m : ℕ} (E' : Fin m → ℝ → Fin m → ℝ → ℝ) (a : Fin m → ℝ)
    (w : Fin m × ℝ → ℝ) (hw0 : ∀ z, w z ≠ 0) {f g : Fin m × ℝ → ℝ}
    (hLd : Dominated ((Measure.count : Measure (Fin m)).prod volume)
      (Fredholm.cut {z : Fin m × ℝ | a z.1 < z.2} fun z z' =>
        w z * E' z.1 z.2 z'.1 z'.2 / w z') f g) :
    fredholmDet ((Measure.count : Measure (Fin m)).prod volume)
        (Fredholm.cut {z : Fin m × ℝ | a z.1 < z.2} fun z z' =>
          w z * E' z.1 z.2 z'.1 z'.2 / w z')
      = fredholm m E' a := by
  set μ := (Measure.count : Measure (Fin m)).prod (volume : Measure ℝ) with hμ
  set V : Set (Fin m × ℝ) := {z | a z.1 < z.2} with hV
  set E : Fin m × ℝ → Fin m × ℝ → ℝ := fun z z' => E' z.1 z.2 z'.1 z'.2 with hE
  unfold fredholmDet fredholm
  refine tsum_congr fun n => ?_
  unfold fredholmTerm
  congr 1
  have det : ∀ z : Fin n → Fin m × ℝ,
      (minor (Fredholm.cut V fun z z' => w z * E z z' / w z') z).det
        = (minor (Fredholm.cut V E) z).det := by
    intro z
    rw [cut_conj, det_minor_conj _ w hw0]
  have int : Integrable (fun z : Fin n → Fin m × ℝ => (minor (Fredholm.cut V E) z).det)
      (Measure.pi fun _ => μ) := by
    simp only [← det]
    exact hLd.integrable_det n
  change ∫ z : Fin n → Fin m × ℝ, (minor (Fredholm.cut V fun z z' => w z * E z z' / w z') z).det
    ∂(Measure.pi fun _ => μ) = _
  simp only [det]
  rw [fredholmTerm_count_prod _ n int]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [det_minor_cut V E]
  by_cases hu : u ∈ univ.pi fun p => Ioi (a (i p))
  · rw [indicator_of_mem hu, indicator_of_mem]
    · rfl
    · exact fun p _ => hu p (mem_univ p)
  · rw [indicator_of_notMem hu, indicator_of_notMem]
    exact fun hc => hu fun p _ => hc p (mem_univ p)

/-- The series is continuous from the right in the thresholds. -/
theorem tendsto_fredholm_right {m : ℕ} (E' : Fin m → ℝ → Fin m → ℝ → ℝ) (a : Fin m → ℝ)
    (w : Fin m × ℝ → ℝ) (hw0 : ∀ z, w z ≠ 0) {f g : Fin m × ℝ → ℝ}
    (hLd : Dominated ((Measure.count : Measure (Fin m)).prod volume)
      (Fredholm.cut {z : Fin m × ℝ | a z.1 < z.2} fun z z' =>
        w z * E' z.1 z.2 z'.1 z'.2 / w z') f g) :
    Tendsto (fun k : ℕ => fredholm m E' (fun p => a p + 1 / ((k : ℝ) + 1))) atTop
      (𝓝 (fredholm m E' a)) := by
  set K : Fin m × ℝ → Fin m × ℝ → ℝ := fun z z' => w z * E' z.1 z.2 z'.1 z'.2 / w z' with hK
  set V : ℕ → Set (Fin m × ℝ) := fun k => {z | a z.1 + 1 / ((k : ℝ) + 1) < z.2} with hV
  set V0 : Set (Fin m × ℝ) := {z | a z.1 < z.2} with hV0
  have sub : ∀ k, V k ⊆ V0 := by
    intro k z hz
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    simp only [hV, hV0, mem_ofPred_eq] at hz ⊢
    linarith
  have dom : ∀ k, Dominated ((Measure.count : Measure (Fin m)).prod volume)
      (Fredholm.cut (V k) K) f g := by
    intro k
    have e : Fredholm.cut (V k) K = Fredholm.cut (V k) (Fredholm.cut V0 K) := by
      funext z z'
      unfold Fredholm.cut
      split_ifs with h1 h2
      · rfl
      · exact absurd ⟨sub k h1.1, sub k h1.2⟩ h2
      · rfl
    have hVm : MeasurableSet (V k) :=
      measurableSet_lt (((measurable_of_countable a).comp measurable_fst).add_const _)
        measurable_snd
    refine ⟨?_, hLd.left_nonneg, hLd.right_nonneg, hLd.integrable, fun z z' => ?_⟩
    · rw [e]
      exact measurable_cut hVm hLd.measurable
    rw [e]
    unfold Fredholm.cut
    split_ifs with h1 h2
    · have := hLd.bound z z'
      unfold Fredholm.cut at this
      rwa [if_pos h2] at this
    · rw [abs_zero]
      exact mul_nonneg (hLd.left_nonneg z) (hLd.right_nonneg z')
    · rw [abs_zero]
      exact mul_nonneg (hLd.left_nonneg z) (hLd.right_nonneg z')
  have lim : ∀ z z', Tendsto (fun k => Fredholm.cut (V k) K z z') atTop
      (𝓝 (Fredholm.cut V0 K z z')) := by
    intro z z'
    refine tendsto_const_nhds.congr' ?_
    have ev : ∀ y : Fin m × ℝ, ∀ᶠ k : ℕ in atTop, (y ∈ V k ↔ y ∈ V0) := by
      intro y
      by_cases hy : y ∈ V0
      · have h0 : Tendsto (fun k : ℕ => a y.1 + 1 / ((k : ℝ) + 1)) atTop (𝓝 (a y.1)) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (a y.1)
        filter_upwards [h0.eventually_lt_const (show a y.1 < y.2 from hy)] with k hk
        exact ⟨fun _ => hy, fun _ => hk⟩
      · exact .of_forall fun k => ⟨fun h => sub k h, fun h => absurd h hy⟩
    filter_upwards [ev z, ev z'] with k h1 h2
    unfold Fredholm.cut
    simp only [h1, h2]
  have main := tendsto_fredholmDet (.of_forall dom) hLd lim
  have e1 : ∀ k, fredholmDet ((Measure.count : Measure (Fin m)).prod volume)
      (Fredholm.cut (V k) K) = fredholm m E' (fun p => a p + 1 / ((k : ℝ) + 1)) := by
    intro k
    exact fredholm_of_dominated E' (fun p => a p + 1 / ((k : ℝ) + 1)) w hw0 (dom k)
  rw [fredholm_of_dominated E' a w hw0 hLd] at main
  exact main.congr e1

set_option maxHeartbeats 6000000 in
/-- **The front goes to infinity.** The Fredholm determinants of the one sided kernels converge
to Fredholm's series of the extended kernel in `Challenge`. -/
theorem front_fredholm_aux [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : StandardBM P B) (eq : ∀ᵐ ω ∂P, ∀ s, B s ω = W s ω) {t : ℝ} (ht : 0 < t) {m : ℕ}
    {x : Fin m → ℝ} (hx : StrictMono x) (a : Fin m → ℝ) {h : ℝ → ℝ} (hh : Continuous h) {A : ℝ}
    (hA : ∀ y, |h y| ≤ A * (1 + |y|)) {L : ℕ → ℝ≥0} (hL0 : ∀ i, 0 < L i)
    (hL : Tendsto L atTop atTop) :
    (∃ w : Fin m × ℝ → ℝ, (∀ z, w z ≠ 0) ∧ ∃ f g : Fin m × ℝ → ℝ,
      Dominated ((Measure.count : Measure (Fin m)).prod volume)
        (Fredholm.cut {z : Fin m × ℝ | a z.1 < z.2} fun z z' =>
          w z * extKernel P W h t (x z.1) z.2 (x z'.1) z'.2 / w z') f g) ∧
    Tendsto (fun i => fredholmDet ((Measure.count : Measure (Fin m)).prod volume)
        (Fredholm.cut {z : Fin m × ℝ | a z.1 < z.2} (fun z z' =>
          (if x z.1 < x z'.1 then -heatKernel (x z'.1 - x z.1) z.2 z'.2 else 0)
            + frontMain P B h t (x z.1) (x z'.1) (L i) z.2 z'.2))) atTop
      (𝓝 (fredholm m (fun i u j u' => extKernel P W h t (x i) u (x j) u') a)) := by
  set μ := (Measure.count : Measure (Fin m)).prod (volume : Measure ℝ) with hμ
  set V : Set (Fin m × ℝ) := {z | a z.1 < z.2} with hV
  have hVm : MeasurableSet V :=
    measurableSet_lt ((measurable_of_countable a).comp measurable_fst) measurable_snd
  set H : Fin m × ℝ → Fin m × ℝ → ℝ := fun z z' =>
    if x z.1 < x z'.1 then -heatKernel (x z'.1 - x z.1) z.2 z'.2 else 0 with hH
  set K : ℕ → Fin m × ℝ → Fin m × ℝ → ℝ := fun i z z' =>
    H z z' + frontMain P B h t (x z.1) (x z'.1) (L i) z.2 z'.2 with hK
  set E : Fin m × ℝ → Fin m × ℝ → ℝ := fun z z' =>
    extKernel P W h t (x z.1) z.2 (x z'.1) z'.2 with hE
  set lam : ℝ := 1 + (∑ p, |x p|) / t with hlam
  have hsum0 : 0 ≤ ∑ p, |x p| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlam1 : 1 ≤ lam := le_add_of_nonneg_right (div_nonneg hsum0 ht.le)
  have hxlam : ∀ p, |x p| < t * lam := by
    intro p
    have h1 := Finset.single_le_sum (f := fun p => |x p|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ p)
    have e : t * lam = t + ∑ p, |x p| := by
      rw [hlam]
      field_simp
    linarith
  set M : ℝ := ∑ p, |a p| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have haM : ∀ z : Fin m × ℝ, z ∈ V → -M ≤ z.2 := by
    intro z hz
    have h1 := Finset.single_le_sum (f := fun p => |a p|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ z.1)
    have h2 := neg_abs_le (a z.1)
    have h3 : a z.1 < z.2 := hz
    linarith
  choose C hC0 hCb using fun p q => abs_twoSided_le hW ht (lt_of_lt_of_le one_pos hlam1)
    (hxlam p) (hxlam q) hh hA M
  -- the conjugation
  set θ : Fin m → ℝ := fun p => (p : ℕ) / (8 * (m + 1)) with hθ
  set γ : ℝ := 1 / (16 * (m + 1)) with hγ
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hγ1 : γ ≤ 1 / 16 := by
    rw [hγ]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  have hθ0 : ∀ p, 0 ≤ θ p := fun p => by rw [hθ]; positivity
  have hθ1 : ∀ p, θ p ≤ 1 / 8 := by
    intro p
    have : ((p : ℕ) : ℝ) ≤ m + 1 := by
      have : (p : ℕ) ≤ m + 1 := by have := p.isLt; omega
      exact_mod_cast this
    simp only [hθ]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hθγ : ∀ p q : Fin m, p < q → 2 * γ ≤ θ q - θ p := by
    intro p q hpq
    have : ((p : ℕ) : ℝ) + 1 ≤ (q : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hpq
    have e : θ q - θ p = ((q : ℕ) - (p : ℕ) : ℝ) * (2 * γ) := by
      simp only [hθ, hγ]
      field_simp
      ring
    rw [e]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  set w : Fin m × ℝ → ℝ := fun z => Real.exp (θ z.1 * z.2) with hw
  have hw0 : ∀ z, w z ≠ 0 := fun z => (Real.exp_pos _).ne'
  have hwm : Measurable w := by
    refine Real.measurable_exp.comp (Measurable.mul ?_ measurable_snd)
    exact (measurable_of_countable θ).comp measurable_fst
  set Hc : Fin m → Fin m → ℝ := fun p q =>
    Real.exp (M + |x q - x p|) / Real.sqrt (4 * Real.pi * |x q - x p|) with hHc
  have hHc0 : ∀ p q, 0 ≤ Hc p q := fun p q => by positivity
  set Bd : ℝ := (∑ p, ∑ q, C p q * Real.exp ((2 * lam + 1) * M)) + ∑ p, ∑ q, Hc p q with hBd
  have hsum2 : ∀ (F : Fin m → Fin m → ℝ), (∀ p q, 0 ≤ F p q) → ∀ p q, F p q ≤ ∑ p, ∑ q, F p q := by
    intro F hF p q
    refine (Finset.single_le_sum (f := F p) (fun q _ => hF p q) (Finset.mem_univ q)).trans ?_
    exact Finset.single_le_sum (f := fun p => ∑ q, F p q)
      (fun p _ => Finset.sum_nonneg fun q _ => hF p q) (Finset.mem_univ p)
  have hBd0 : 0 ≤ Bd :=
    add_nonneg (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
      mul_nonneg (hC0 p q) (Real.exp_nonneg _))
      (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => hHc0 p q)
  set g : Fin m × ℝ → ℝ := fun z => if a z.1 < z.2 then Real.exp (-(γ * z.2)) else 0 with hg
  set f : Fin m × ℝ → ℝ := fun z => Bd * g z with hf
  have hg0 : ∀ z, 0 ≤ g z := fun z => by
    simp only [hg]
    split_ifs
    · exact Real.exp_nonneg _
    · exact le_rfl
  have hfg : Integrable (fun z => f z * g z) μ := by
    set F : Fin m → ℝ → ℝ := fun q =>
      (Ioi (a q)).indicator fun u => Bd * Real.exp (-(2 * γ) * u) with hF
    have hFi : ∀ q, Integrable (F q) := fun q =>
      (integrable_indicator_iff measurableSet_Ioi).2
        ((exp_neg_integrableOn_Ioi (a q) (by linarith : 0 < 2 * γ)).const_mul Bd)
    have h1 : Integrable (fun z : Fin m × ℝ => ∑ q, (if z.1 = q then (1 : ℝ) else 0) * F q z.2) μ :=
      integrable_finsetSum _ fun q _ =>
        Integrable.mul_prod (f := fun p : Fin m => if p = q then (1 : ℝ) else 0) (g := F q)
          Integrable.of_finite (hFi q)
    refine h1.congr (ae_of_all _ fun z => ?_)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hF, hf, hg,
      indicator_apply, Set.mem_Ioi]
    split_ifs
    · rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · rw [mul_zero]
  -- the domination
  have hmain : ∀ i z z', z ∈ V → z' ∈ V →
      |frontMain P B h t (x z.1) (x z'.1) (L i) z.2 z'.2|
        ≤ C z.1 z'.1 * Real.exp (-(lam * z.2)) * Real.exp (-(lam * z'.2)) := by
    intro i z z' hz hz'
    have hT : Tendsto (fun n : ℕ => (n : ℝ≥0) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have h1 := tendsto_frontMain hW ht (x z.1) (x z'.1) z.2 z'.2 hh hA (hL0 i)
      (R := fun n => (n : ℝ≥0) + 1) (fun n => by positivity) hT
    exact le_of_tendsto' h1.abs fun n =>
      hCb z.1 z'.1 (L i) _ (hL0 i) (by positivity) z.2 z'.2 (haM z hz) (haM z' hz')
  have hdom : ∀ i, Dominated μ (Fredholm.cut V fun z z' => w z * K i z z' / w z') f g := by
    intro i
    have hKm : Measurable (Function.uncurry (K i)) := by
      set G : (Fin m × Fin m) × (ℝ × ℝ) → ℝ := fun q =>
        (if x q.1.1 < x q.1.2 then -heatKernel (x q.1.2 - x q.1.1) q.2.1 q.2.2 else 0)
          + frontMain P B h t (x q.1.1) (x q.1.2) (L i) q.2.1 q.2.2 with hG
      have hGm : Measurable G := by
        refine measurable_from_prod_countable_right fun p => ?_
        change Measurable fun y : ℝ × ℝ =>
          (if x p.1 < x p.2 then -heatKernel (x p.2 - x p.1) y.1 y.2 else 0)
            + frontMain P B h t (x p.1) (x p.2) (L i) y.1 y.2
        refine Measurable.add ?_ (continuous_frontMain hW ht _ _ hh hA (hL0 i)).measurable
        split_ifs
        swap
        · exact measurable_const
        unfold heatKernel
        fun_prop
      exact hGm.comp (((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
    have hJm : Measurable (Function.uncurry fun z z' => w z * K i z z' / w z') :=
      ((hwm.comp measurable_fst).mul hKm).div (hwm.comp measurable_snd)
    refine ⟨measurable_cut hVm hJm, fun z => mul_nonneg hBd0 (hg0 z), hg0, hfg, fun z z' => ?_⟩
    unfold Fredholm.cut
    split_ifs with hz
    swap
    · rw [abs_zero]
      exact mul_nonneg (mul_nonneg hBd0 (hg0 z)) (hg0 z')
    obtain ⟨hz, hz'⟩ := hz
    dsimp only
    have g1 : g z = Real.exp (-(γ * z.2)) := if_pos hz
    have g2 : g z' = Real.exp (-(γ * z'.2)) := if_pos hz'
    have u1 := haM z hz
    have u2 := haM z' hz'
    set p := z.1 with hp
    set q := z'.1 with hq
    set u := z.2 with hu
    set u' := z'.2 with hu'
    set G : ℝ := Real.exp (-(γ * u)) * Real.exp (-(γ * u')) with hG
    have hG0 : 0 ≤ G := by positivity
    have ew : ∀ k : ℝ, w z * k / w z' = Real.exp (θ p * u - θ q * u') * k := by
      intro k
      simp only [hw]
      rw [Real.exp_sub]
      ring
    have t1 : |w z * frontMain P B h t (x p) (x q) (L i) u u' / w z'|
        ≤ C p q * Real.exp ((2 * lam + 1) * M) * G := by
      rw [ew, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_left (hmain i z z' hz hz') (Real.exp_pos _).le).trans ?_
      have e : Real.exp (θ p * u - θ q * u')
            * (C p q * Real.exp (-(lam * u)) * Real.exp (-(lam * u')))
          = C p q * Real.exp (θ p * u - θ q * u' + -(lam * u) + -(lam * u')) := by
        rw [Real.exp_add, Real.exp_add]
        ring
      have e' : C p q * Real.exp ((2 * lam + 1) * M) * G
          = C p q * Real.exp ((2 * lam + 1) * M + -(γ * u) + -(γ * u')) := by
        rw [hG, Real.exp_add, Real.exp_add]
        ring
      rw [e, e']
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hC0 p q)
      have := hθ0 p
      have := hθ0 q
      have := hθ1 p
      have := hθ1 q
      have c1 : 0 ≤ lam - θ p - γ := by linarith
      have c2 : 0 ≤ lam + θ q - γ := by linarith
      have d1 := mul_le_mul_of_nonneg_left (show -u ≤ M by linarith) c1
      have d2 := mul_le_mul_of_nonneg_left (show -u' ≤ M by linarith) c2
      have d3 : (lam - θ p - γ) * M ≤ lam * M :=
        mul_le_mul_of_nonneg_right (by linarith) hM0
      have d4 : (lam + θ q - γ) * M ≤ (lam + 1) * M :=
        mul_le_mul_of_nonneg_right (by linarith) hM0
      nlinarith
    have t2 : |w z * H z z' / w z'| ≤ Hc p q * G := by
      simp only [hH, ← hp, ← hq, ← hu, ← hu']
      split_ifs with hlt
      swap
      · rw [mul_zero, zero_div, abs_zero]
        exact mul_nonneg (hHc0 p q) hG0
      have hpq : p < q := hx.lt_iff_lt.1 hlt
      set d := x q - x p with hd
      have hd0 : 0 < d := sub_pos.2 hlt
      have hdabs : |d| = d := abs_of_pos hd0
      rw [ew, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg]
      unfold heatKernel
      rw [abs_of_nonneg (div_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))]
      simp only [hHc, ← hd, hdabs]
      simp only [hG, ← mul_div_assoc, div_mul_eq_mul_div, ← Real.exp_add]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _)
      have h1 := hθγ p q hpq
      have h2 := mul_le_mul_of_nonneg_left (show -u' ≤ M by linarith)
        (show 0 ≤ θ q - θ p - 2 * γ by linarith)
      have h3 : (θ q - θ p - 2 * γ) * M ≤ 1 * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM0
        have := hθ0 p
        have := hθ1 q
        linarith
      have h4 : (θ p + γ) * (u - u') - (u - u') ^ 2 / (4 * d) ≤ (θ p + γ) ^ 2 * d := by
        have e : (θ p + γ) ^ 2 * d - ((θ p + γ) * (u - u') - (u - u') ^ 2 / (4 * d))
            = ((u - u') - 2 * d * (θ p + γ)) ^ 2 / (4 * d) := by
          field_simp
          ring
        have : 0 ≤ ((u - u') - 2 * d * (θ p + γ)) ^ 2 / (4 * d) :=
          div_nonneg (sq_nonneg _) (by positivity)
        linarith
      have h5 : (θ p + γ) ^ 2 * d ≤ d := by
        refine mul_le_of_le_one_left hd0.le (pow_le_one₀ ?_ ?_)
        · have := hθ0 p
          linarith
        · have := hθ1 p
          linarith
      have e1 : θ p * u - θ q * u' + -(u - u') ^ 2 / (4 * d)
          = -(γ * u) + -(γ * u') + ((θ q - θ p - 2 * γ) * -u'
            + ((θ p + γ) * (u - u') - (u - u') ^ 2 / (4 * d))) := by ring
      rw [e1]
      linarith
    have e : w z * K i z z' / w z'
        = w z * H z z' / w z' + w z * frontMain P B h t (x p) (x q) (L i) u u' / w z' := by
      simp only [hK, ← hp, ← hq, ← hu, ← hu']
      ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add t2 t1).trans ?_)
    have s1 := hsum2 _ (fun p q => mul_nonneg (hC0 p q) (Real.exp_nonneg ((2 * lam + 1) * M))) p q
    have s2 := hsum2 _ hHc0 p q
    simp only [hf]
    rw [g1, g2, mul_assoc Bd, ← hG, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hG0
    rw [hBd]
    linarith
  have hlim : ∀ z z', Tendsto (fun i => Fredholm.cut V (fun z z' => w z * K i z z' / w z') z z')
      atTop (𝓝 (Fredholm.cut V (fun z z' => w z * E z z' / w z') z z')) := by
    intro z z'
    unfold Fredholm.cut
    split_ifs
    swap
    · exact tendsto_const_nhds
    refine ((Tendsto.const_mul _ ?_).div_const _)
    simp only [hK, hE]
    rw [extKernel_eq_integral eq ht]
    exact tendsto_const_nhds.add
      (tendsto_frontMain_atTop hW ht _ _ _ _ hh hA hL0 hL)
  have hLm : Measurable (Function.uncurry
      (Fredholm.cut V fun z z' => w z * E z z' / w z')) :=
    measurable_of_tendsto_metrizable
      (f := fun i => Function.uncurry (Fredholm.cut V fun z z' => w z * K i z z' / w z'))
      (fun i => (hdom i).measurable) (tendsto_pi_nhds.2 fun q => hlim q.1 q.2)
  have hLd : Dominated μ (Fredholm.cut V fun z z' => w z * E z z' / w z') f g :=
    ⟨hLm, fun z => mul_nonneg hBd0 (hg0 z), hg0, hfg, fun z z' =>
      le_of_tendsto' (hlim z z').abs fun i => (hdom i).bound z z'⟩
  have conj : ∀ J : Fin m × ℝ → Fin m × ℝ → ℝ,
      (Fredholm.cut V fun z z' => w z * J z z' / w z')
        = fun z z' => w z * Fredholm.cut V J z z' / w z' := by
    intro J
    funext z z'
    unfold Fredholm.cut
    split_ifs
    · rfl
    · rw [mul_zero, zero_div]
  have main := tendsto_fredholmDet (.of_forall hdom) hLd hlim
  have e1 : ∀ i, fredholmDet μ (Fredholm.cut V fun z z' => w z * K i z z' / w z')
      = fredholmDet μ (Fredholm.cut V (K i)) := by
    intro i
    rw [conj, fredholmDet_conj μ _ w hw0]
  have e2 : fredholmDet μ (Fredholm.cut V fun z z' => w z * E z z' / w z')
      = fredholm m (fun i u j u' => extKernel P W h t (x i) u (x j) u') a :=
    fredholm_of_dominated (fun i u j u' => extKernel P W h t (x i) u (x j) u') a w hw0 hLd
  refine ⟨⟨w, hw0, f, g, hLd⟩, ?_⟩
  rw [← e2]
  exact main.congr e1

theorem tendsto_front_fredholm [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : StandardBM P B) (eq : ∀ᵐ ω ∂P, ∀ s, B s ω = W s ω) {t : ℝ} (ht : 0 < t) {m : ℕ}
    {x : Fin m → ℝ} (hx : StrictMono x) (a : Fin m → ℝ) {h : ℝ → ℝ} (hh : Continuous h) {A : ℝ}
    (hA : ∀ y, |h y| ≤ A * (1 + |y|)) {L : ℕ → ℝ≥0} (hL0 : ∀ i, 0 < L i)
    (hL : Tendsto L atTop atTop) :
    Tendsto (fun i => fredholmDet ((Measure.count : Measure (Fin m)).prod volume)
        (Fredholm.cut {z : Fin m × ℝ | a z.1 < z.2} (fun z z' =>
          (if x z.1 < x z'.1 then -heatKernel (x z'.1 - x z.1) z.2 z'.2 else 0)
            + frontMain P B h t (x z.1) (x z'.1) (L i) z.2 z'.2))) atTop
      (𝓝 (fredholm m (fun i u j u' => extKernel P W h t (x i) u (x j) u') a)) :=
  (front_fredholm_aux hW eq ht hx a hh hA hL0 hL).2

end FiniteRangeExclusion.Tasep
