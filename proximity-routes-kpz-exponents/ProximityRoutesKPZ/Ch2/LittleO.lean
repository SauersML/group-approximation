/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Blocked
public import ProximityRoutesKPZ.Ch2.Deviation

/-!
# Chapter 2, §2: `q(s) = o(s)`

No ergodic theorem is used. The route length of length `k s` is at most the sum of `k` segment
costs; these agree with localized costs outside a rare event, and the localized costs are
independent when far apart, so their sum has variance of order `k s²`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real ProbabilityTheory
open ProximityRoutesKPZ.Cells
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop}

/-! ### Two general facts -/

/-- The sum of variables which are independent when their indices are more than `m` apart. -/
lemma integral_sq_sum_le [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {M : ℝ} {m : ℕ}
    (hm : ∀ i, Measurable (Y i)) (h0 : ∀ i a, 0 ≤ Y i a) (hM : ∀ i a, Y i a ≤ M)
    (hind : ∀ i j, i + m < j → IndepFun (Y i) (Y j) P) (k : ℕ) :
    ∫ a, (∑ i ∈ Finset.range k, (Y i a - ∫ b, Y i b ∂P)) ^ 2 ∂P
      ≤ k * (2 * m + 1) * M ^ 2 := by
  have hi : ∀ i, Integrable (Y i) P := fun i =>
    Integrable.of_bound (hm i).aestronglyMeasurable M (ae_of_all _ fun a => by
      rw [norm_eq_abs, abs_of_nonneg (h0 i a)]
      exact hM i a)
  set c : ℕ → ℝ := fun i => ∫ b, Y i b ∂P with hc
  have c0 : ∀ i, 0 ≤ c i := fun i => integral_nonneg (h0 i)
  have cM : ∀ i, c i ≤ M := fun i => by
    have := integral_mono (hi i) (integrable_const M) (hM i)
    simpa using this
  have hb : ∀ i a, |Y i a - c i| ≤ M := fun i a => by
    rw [abs_le]
    constructor <;> linarith [h0 i a, hM i a, c0 i, cM i]
  set Z : ℕ → Ω → ℝ := fun i a => Y i a - c i with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i => (hm i).sub_const _
  have prodi : ∀ i j, Integrable (fun a => Z i a * Z j a) P := fun i j =>
    Integrable.of_bound ((hZm i).mul (hZm j)).aestronglyMeasurable (M ^ 2)
      (ae_of_all _ fun a => by
        rw [norm_eq_abs, abs_mul, pow_two]
        exact mul_le_mul (hb i a) (hb j a) (abs_nonneg _) ((abs_nonneg _).trans (hb i a)))
  have Z0 : ∀ i, ∫ a, Z i a ∂P = 0 := fun i => by
    rw [integral_sub (hi i) (integrable_const _)]
    simp [hc]
  have far : ∀ i j, i + m < j → ∫ a, Z i a * Z j a ∂P = 0 := fun i j hij => by
    have h1 : IndepFun (Z i) (Z j) P :=
      (hind i j hij).comp (measurable_id.sub_const (c i)) (measurable_id.sub_const (c j))
    rw [h1.integral_fun_mul_eq_mul_integral (hZm i).aestronglyMeasurable
      (hZm j).aestronglyMeasurable, Z0 i, zero_mul]
  have term : ∀ i j, ∫ a, Z i a * Z j a ∂P
      ≤ if j ∈ Finset.Icc (i - m) (i + m) then M ^ 2 else 0 := by
    intro i j
    split_ifs with h
    · have := integral_mono (prodi i j) (integrable_const (M ^ 2)) fun a => by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, pow_two]
        exact mul_le_mul (hb i a) (hb j a) (abs_nonneg _) ((abs_nonneg _).trans (hb i a))
      simpa using this
    · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · have := far j i (by omega)
        simp only [mul_comm] at this ⊢
        exact this.le
      · exact (far i j h).le
  have e : (fun a => (∑ i ∈ Finset.range k, (Y i a - ∫ b, Y i b ∂P)) ^ 2)
      = fun a => ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, Z i a * Z j a := by
    funext a
    rw [pow_two, Finset.sum_mul_sum]
  rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => prodi i j]
  have inner : ∀ i ∈ Finset.range k, ∫ a, ∑ j ∈ Finset.range k, Z i a * Z j a ∂P
      ≤ (2 * m + 1) * M ^ 2 := by
    intro i _
    rw [integral_finsetSum _ fun j _ => prodi i j]
    refine (Finset.sum_le_sum fun j _ => term i j).trans ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg M)
    have : ((Finset.range k).filter fun j => j ∈ Finset.Icc (i - m) (i + m)).card ≤ 2 * m + 1 := by
      refine (Finset.card_le_card fun j hj => (Finset.mem_filter.1 hj).2).trans ?_
      rw [Nat.card_Icc]
      omega
    exact_mod_cast this
  refine (Finset.sum_le_sum inner).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

/-- The second moment from the exponential norm. -/
lemma ExpBound.integral_sq_le [IsProbabilityMeasure P] {X : Ω → ℝ} {a : ℝ}
    (h : ExpBound P X a) : Integrable (fun w => X w ^ 2) P ∧ ∫ w, X w ^ 2 ∂P ≤ 4 * a ^ 2 := by
  have ha := h.pos
  have le : ∀ w, X w ^ 2 ≤ 2 * a ^ 2 * exp (|X w| / a) := by
    intro w
    have h1 := quadratic_le_exp_of_nonneg (show 0 ≤ |X w| / a by positivity)
    have h2 : (|X w| / a) ^ 2 ≤ 2 * exp (|X w| / a) := by
      have : 0 ≤ |X w| / a := by positivity
      linarith
    rw [div_pow, sq_abs, div_le_iff₀ (by positivity)] at h2
    linarith
  have hi : Integrable (fun w => X w ^ 2) P := by
    refine (h.integrable.const_mul (2 * a ^ 2)).mono' (h.meas.pow 2) (ae_of_all _ fun w => ?_)
    rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact le w
  refine ⟨hi, (integral_mono hi (h.integrable.const_mul _) le).trans ?_⟩
  rw [integral_const_mul]
  have := mul_le_mul_of_nonneg_left h.le_two (show 0 ≤ 2 * a ^ 2 by positivity)
  linarith

/-! ### The segments -/

/-- The cost of the segment from `y` to `z`. -/
local notation "Tc" => Rate.T

variable [IsProbabilityMeasure P]

/-- The place of the `j`-th point of division. -/
noncomputable abbrev pt (s j : ℕ) : ℂ := (((j : ℝ) * s : ℝ) : ℂ)

lemma dist_pt (s i j : ℕ) : dist (pt s i) (pt s j) = |(i : ℝ) - j| * s := by
  rw [pt, pt, Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq,
    ← sub_mul, abs_mul, Nat.abs_cast]

/-- A route of length `k s` is at most the sum of the `k` segments. -/
lemma ae_le_sum (h : IsPoissonProcess P ω) (hE : IsNetworkRule E) (s k : ℕ) (hk : 1 ≤ k) :
    ∀ᵐ a ∂P, Tc E (ω a) 0 (pt s k)
      ≤ ∑ j ∈ Finset.range k, Tc E (ω a) (pt s j) (pt s (j + 1)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ae_of_all _ fun a => ?_
    simp [pt]
  | succ k _ ih =>
    filter_upwards [ih, Rate.ae_triangle h hE 0 (pt s k) (pt s (k + 1))] with a h1 h2
    rw [Finset.sum_range_succ]
    linarith

/-- The cost of a segment has the law of the cost of the first one, as far as means go. -/
lemma integral_segment (h : IsPoissonProcess P ω) (hE : IsNetworkRule E) (s j : ℕ) :
    ∫ a, Tc E (ω a) (pt s j) (pt s (j + 1)) ∂P = ∫ a, Tc E (ω a) 0 ((s : ℝ) : ℂ) ∂P := by
  have := Rate.integral_T_translate h hE (pt s j) 0 ((s : ℝ) : ℂ)
  rw [zero_add] at this
  have e : ((s : ℝ) : ℂ) + pt s j = pt s (j + 1) := by
    simp only [pt]
    push_cast
    ring
  rw [e] at this
  exact this

/-- **The one sided bound.** For long segments the route of length `k s` hardly exceeds `k` times
the mean of one segment. -/
theorem exists_excess_bound (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) :
    ∀ ε > (0 : ℝ), ∃ s0 : ℕ, 1 ≤ s0 ∧ ∀ s : ℕ, s0 ≤ s → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ k : ℕ, 1 ≤ k →
          ∫ a, max (Tc E (ω a) 0 (pt s k) - k * ∫ b, Tc E (ω b) 0 ((s : ℝ) : ℂ) ∂P) 0 ∂P
            ≤ ε * (k * s) + C * s * √k := by
  intro ε hε
  obtain ⟨K, B, c, hK, hB, hc, hb⟩ := Linear.exists_linear_bound
  obtain ⟨C1, hC1, htail⟩ := exists_expBound_of_tail.{u} hK hB.le hc
  -- the size of the square, and the bad probability
  set A : ℝ := 2 * K + 24 with hA
  have hA0 : 0 < A := by positivity
  set pbar : ℕ → ℝ := fun s => (2 * A + 1) ^ 2 * 41 ^ 2 * ((s : ℝ) ^ 2 * exp (-(s : ℝ)))
    + B * exp (-c * s) with hpbar
  have hpbar0 : ∀ s : ℕ, 0 < pbar s := fun s => by
    have : (0 : ℝ) ≤ (2 * A + 1) ^ 2 * 41 ^ 2 * ((s : ℝ) ^ 2 * exp (-(s : ℝ))) := by positivity
    have : 0 < B * exp (-c * s) := by positivity
    simp only [hpbar]
    linarith
  have hlim : Tendsto pbar atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℕ => (s : ℝ) ^ 2 * exp (-(s : ℝ))) atTop (𝓝 0) :=
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun s : ℕ => exp (-c * s)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hc)
        tendsto_natCast_atTop_atTop)
    have := (h1.const_mul ((2 * A + 1) ^ 2 * 41 ^ 2)).add (h2.const_mul B)
    simpa only [mul_zero, add_zero] using this
  set D : ℝ := 16 * C1 ^ 2 + 1 / 4 with hD
  have hD0 : 0 < D := by positivity
  have small : Tendsto (fun s : ℕ => D * √(pbar s) + 2 * K * pbar s) atTop (𝓝 0) := by
    have h1 := (hlim.sqrt.const_mul D).add (hlim.const_mul (2 * K))
    simpa only [sqrt_zero, mul_zero, add_zero] using h1
  obtain ⟨s1, hs1⟩ := eventually_atTop.1 (small.eventually_le_const hε)
  refine ⟨max s1 1, le_max_right _ _, fun s hs => ?_⟩
  have hs1' : 1 ≤ s := (le_max_right _ _).trans hs
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1'
  have hs0 : (0 : ℝ) < s := one_pos.trans_le hsR
  -- the parameters of the localized cost
  set σ : ℝ := (⌈√(s : ℝ)⌉₊ : ℝ) + 10 with hσ
  set M : ℝ := K * (s + s) with hM
  set n : ℕ := ⌈M + 20 * s⌉₊ + 3 with hn
  set ρ : ℝ := 2 * n + 4 + 22 * σ with hρ
  have hM0 : 0 ≤ M := by positivity
  have hσ10 : 10 ≤ σ := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hsq : √(s : ℝ) ≤ s := by
    rw [sqrt_le_left hs0.le]
    exact le_self_pow₀ hsR two_ne_zero
  have hσs : σ ≤ s + 11 := by
    have := Nat.ceil_lt_add_one (sqrt_nonneg (s : ℝ))
    linarith
  have hnl : M + 20 * s + 3 ≤ n := by
    have := Nat.le_ceil (M + 20 * s)
    rw [hn]
    push_cast
    linarith
  have hnu : (n : ℝ) ≤ (2 * K + 24) * s := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ M + 20 * s by positivity)
    have e : (n : ℝ) = ⌈M + 20 * s⌉₊ + 3 := by rw [hn]; push_cast; ring
    have e2 : (2 * K + 24) * (s : ℝ) = M + 24 * s := by rw [hM]; ring
    linarith
  set m : ℕ := ⌈2 * ((4 * K + 322) : ℝ)⌉₊ with hm
  have hρm : 2 * ρ ≤ m * s := by
    have h1 : ρ ≤ (4 * K + 322) * s := by
      have e : (4 * K + 322) * (s : ℝ) = 2 * ((2 * K + 24) * s) + 274 * s := by ring
      rw [hρ, e]
      linarith
    have h2 : 2 * (4 * K + 322) ≤ (m : ℝ) := Nat.le_ceil _
    have h3 := mul_le_mul_of_nonneg_right h2 hs0.le
    linarith
  set C : ℝ := (2 * m + 1) * (2 * K) ^ 2 + 1 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun Ω _ P _ ω hω k hk => ?_⟩
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hrp : Meas.RandomPoints ω := ⟨hω.locallyFinite, hω.measurable_count⟩
  set T : ℕ → Ω → ℝ := fun j a => Tc E (ω a) (pt s j) (pt s (j + 1)) with hT
  set Y : ℕ → Ω → ℝ := fun j a => locCost E (ω a) (pt s j) (pt s (j + 1)) M n σ with hY
  set mT : ℝ := ∫ b, Tc E (ω b) 0 ((s : ℝ) : ℂ) ∂P with hmT
  have hdist : ∀ j : ℕ, dist (pt s j) (pt s (j + 1)) = s := fun j => by
    rw [dist_pt]
    push_cast
    rw [show (j : ℝ) - (j + 1) = -1 by ring, abs_neg, abs_one, one_mul]
  have hfit : ∀ j : ℕ, M + 2 * σ + dist (pt s j) (pt s (j + 1)) + 3 ≤ n := fun j => by
    rw [hdist]
    have : 2 * σ + s + 3 ≤ 20 * s + 3 + 22 := by linarith
    have h2 : 2 * σ + (s : ℝ) ≤ 20 * s := by
      have h3 : σ ≤ (⌈√(s : ℝ)⌉₊ : ℝ) + 10 := le_of_eq hσ
      have h4 : σ ≤ 12 * s := by
        have := Nat.ceil_lt_add_one (sqrt_nonneg (s : ℝ))
        linarith
      linarith
    linarith
  have hTm : ∀ j, Measurable (T j) := fun j => Rate.measurable_T hω hE _ _
  have hTi : ∀ j, Integrable (T j) P := fun j => Rate.integrable_T hω hE _ _
  have hYm : ∀ j, Measurable (Y j) := fun j =>
    measurable_locCost hrp hE _ _ hM0 n (by linarith)
  have hY0 : ∀ j a, 0 ≤ Y j a := fun j a => locCost_nonneg hM0 _ _ _ _
  have hYM : ∀ j a, Y j a ≤ M := fun j a => locCost_le hM0 _ _ _ _
  have hYi : ∀ j, Integrable (Y j) P := fun j =>
    Integrable.of_bound (hYm j).aestronglyMeasurable M (ae_of_all _ fun a => by
      rw [norm_eq_abs, abs_of_nonneg (hY0 j a)]
      exact hYM j a)
  have hind : ∀ i j, i + m < j → IndepFun (Y i) (Y j) P := by
    intro i j hij
    refine indepFun_locCost hω hE hσ10 le_rfl hM0 (hfit i) (hfit j) ?_
    rw [dist_pt]
    have h1 : (m : ℝ) + 1 ≤ |(i : ℝ) - j| := by
      have : ((i + m + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast (show i + m + 1 ≤ j by omega)
      push_cast at this
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hs0.le
    rw [add_mul, one_mul] at h2
    linarith
  -- the bad events
  set F : ℕ → Set Ω := fun j => {a | ¬ AllOcc (ω a) (pt s j) n σ} with hF
  set G : ℕ → Set Ω := fun j => {a | M < T j a} with hG
  have hFm : ∀ j, MeasurableSet (F j) := fun j =>
    (measurableSet_allOcc hrp _ n (by linarith)).compl
  have hGm : ∀ j, MeasurableSet (G j) := fun j => measurableSet_lt measurable_const (hTm j)
  have hFP : ∀ j, P.real (F j) ≤ (2 * A + 1) ^ 2 * 41 ^ 2 * ((s : ℝ) ^ 2 * exp (-(s : ℝ))) := by
    intro j
    have h1 : P (F j) ≤ ENNReal.ofReal ((2 * n + 1) ^ 2 * (41 ^ 2 * exp (-(s : ℝ)))) := by
      have sub : F j ⊆ ⋃ i ∈ box n, {a | ¬ Occ (ω a) (cellAt (pt s j) i) σ} := by
        intro a ha
        by_contra hcon
        refine ha fun i hi => by_contra fun ho => hcon (mem_iUnion₂.2 ⟨i, hi, ho⟩)
      refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
      refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (41 ^ 2 * exp (-(s : ℝ))))
        fun i _ => ?_).trans (le_of_eq ?_)
      · refine (Irregular.measure_not_occ hω _ (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
        have h1 : √(s : ℝ) ≤ σ := by
          have := Nat.le_ceil √(s : ℝ)
          linarith
        have h2 := pow_le_pow_left₀ (sqrt_nonneg _) h1 2
        rwa [sq_sqrt hs0.le] at h2
      · rw [card_box, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        push_cast
        ring_nf
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h1).trans ?_
    have h2 : (2 * (n : ℝ) + 1) ≤ (2 * A + 1) * s := by
      have e : (2 * A + 1) * (s : ℝ) = 2 * ((2 * K + 24) * s) + s := by rw [hA]; ring
      linarith
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow] at h3
    have h4 := mul_le_mul_of_nonneg_right h3
      (show (0 : ℝ) ≤ 41 ^ 2 * exp (-(s : ℝ)) by positivity)
    refine h4.trans (le_of_eq (by ring))
  have hGP : ∀ j, P.real (G j) ≤ B * exp (-c * s) := by
    intro j
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (measure_mono (show G j ⊆ {a | K * (dist (pt s j) (pt s (j + 1)) + s) < T j a}
      from fun a (ha : M < T j a) => ?_)).trans (hb Ω P ω hω E hE (pt s j) (pt s (j + 1)) s hsR)
    change K * (dist (pt s j) (pt s (j + 1)) + s) < T j a
    rwa [hdist, ← hM]
  have hbadP : ∀ j, P.real (F j ∪ G j) ≤ pbar s := fun j =>
    (measureReal_union_le _ _).trans (add_le_add (hFP j) (hGP j))
  -- the second moment of a segment
  have hsq2 : ∀ j, Integrable (fun a => T j a ^ 2) P ∧ ∫ a, T j a ^ 2 ∂P ≤ 16 * C1 ^ 2 * s ^ 2 := by
    intro j
    have h1 : ExpBound P (T j) (C1 * (s + 1)) := by
      refine htail Ω P _ s (hTm j) (fun a => Rate.T_nonneg _ _) hs0.le fun t ht => ?_
      refine (measure_mono fun a ha => ?_).trans (hb Ω P ω hω E hE (pt s j) (pt s (j + 1)) t ht)
      change K * (dist (pt s j) (pt s (j + 1)) + t) < T j a
      rw [hdist]
      exact ha
    refine ⟨h1.integral_sq_le.1, h1.integral_sq_le.2.trans ?_⟩
    have h2 : C1 * (s + 1) ≤ C1 * (2 * s) := mul_le_mul_of_nonneg_left (by linarith) hC1.le
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    have e : 4 * (C1 * (2 * (s : ℝ))) ^ 2 = 16 * C1 ^ 2 * s ^ 2 := by ring
    linarith
  set δ : ℝ := √(pbar s) with hδ
  have hδ0 : 0 < δ := sqrt_pos.2 (hpbar0 s)
  have hδ2 : δ ^ 2 = pbar s := sq_sqrt (hpbar0 s).le
  -- the cost of the bad segments
  have hbadI : ∀ j, ∫ a, (F j ∪ G j).indicator (T j) a ∂P ≤ D * δ * s := by
    intro j
    have hm : MeasurableSet (F j ∪ G j) := (hFm j).union (hGm j)
    have le : ∀ a, (F j ∪ G j).indicator (T j) a
        ≤ δ / s * T j a ^ 2 + s / (4 * δ) * (F j ∪ G j).indicator (fun _ => (1 : ℝ)) a := by
      intro a
      by_cases ha : a ∈ F j ∪ G j
      · rw [indicator_of_mem ha, indicator_of_mem ha, mul_one]
        have e : δ / s * T j a ^ 2 + s / (4 * δ) - T j a
            = (2 * δ * T j a - s) ^ 2 / (4 * δ * s) := by
          field_simp
          ring
        have : 0 ≤ (2 * δ * T j a - s) ^ 2 / (4 * δ * s) := by positivity
        linarith
      · rw [indicator_of_notMem ha, indicator_of_notMem ha, mul_zero, add_zero]
        positivity
    have i1 : Integrable (fun a => δ / s * T j a ^ 2) P := (hsq2 j).1.const_mul _
    have i2 : Integrable (fun a => s / (4 * δ) * (F j ∪ G j).indicator (fun _ => (1 : ℝ)) a) P :=
      ((integrable_const (1 : ℝ)).indicator hm).const_mul _
    refine (integral_mono ((hTi j).indicator hm) (i1.add i2) le).trans ?_
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
    rw [show (fun a => (F j ∪ G j).indicator (fun _ => (1 : ℝ)) a)
      = (F j ∪ G j).indicator 1 from rfl, integral_indicator_one hm]
    have h1 := mul_le_mul_of_nonneg_left (hsq2 j).2 (show 0 ≤ δ / s by positivity)
    have h2 := mul_le_mul_of_nonneg_left (hbadP j) (show (0 : ℝ) ≤ s / (4 * δ) by positivity)
    have e1 : δ / s * (16 * C1 ^ 2 * (s : ℝ) ^ 2) = 16 * C1 ^ 2 * δ * s := by field_simp
    have e2 : (s : ℝ) / (4 * δ) * pbar s = δ * s / 4 := by
      rw [← hδ2]
      field_simp
    have e3 : D * δ * (s : ℝ) = 16 * C1 ^ 2 * δ * s + δ * s / 4 := by rw [hD]; ring
    linarith
  -- the localized cost against the true one
  have hcmp : ∀ j, ∀ᵐ a ∂P, T j a ≤ Y j a + (F j ∪ G j).indicator (T j) a
      ∧ Y j a ≤ T j a + (F j).indicator (fun _ => M) a := by
    intro j
    filter_upwards [hω.ae_exists_shortest hE, hω.ae_nearest] with a ha hne
    have ex : ∃ l, Connects E (ω a) (nearest (ω a) (pt s j)) (nearest (ω a) (pt s (j + 1))) l
        ∧ pathLength l = T j a := by
      have := ha ∅ finite_empty (nearest (ω a) (pt s j)) (nearest (ω a) (pt s (j + 1)))
        (hne _).2 (fun w hw => Or.inl hw.1) (fun w hw => Or.inl hw.1) (hne _).1 (hne _).1
      rwa [union_empty] at this
    obtain ⟨l, hl, hlen⟩ := ex
    have hT0 : 0 ≤ T j a := Rate.T_nonneg _ _
    have cutle : cut E (ω a) (pt s j) (pt s (j + 1)) M ≤ T j a :=
      hlen ▸ csInf_le (cut_bdd hM0 _ _) (mem_insert_of_mem _ ⟨l, hl, rfl⟩)
    have cutge : T j a ≤ M → T j a ≤ cut E (ω a) (pt s j) (pt s (j + 1)) M := by
      intro hle
      refine le_csInf ⟨M, mem_insert _ _⟩ ?_
      rintro b (rfl | ⟨k', hk', rfl⟩)
      · exact hle
      · exact routeDist_le hk'
    constructor
    · by_cases hbad : a ∈ F j ∪ G j
      · rw [indicator_of_mem hbad]
        linarith [hY0 j a]
      · rw [indicator_of_notMem hbad, add_zero]
        rw [mem_union, not_or] at hbad
        have h1 : AllOcc (ω a) (pt s j) n σ := not_not.1 hbad.1
        have h2 : T j a ≤ M := not_lt.1 hbad.2
        simp only [hY, locCost, if_pos h1]
        exact cutge h2
    · by_cases hf : a ∈ F j
      · rw [indicator_of_mem hf]
        linarith [hYM j a]
      · rw [indicator_of_notMem hf, add_zero]
        have h1 : AllOcc (ω a) (pt s j) n σ := not_not.1 hf
        simp only [hY, locCost, if_pos h1]
        exact cutle
  have hEY : ∀ j, ∫ a, Y j a ∂P ≤ mT + M * pbar s := by
    intro j
    have i2 : Integrable ((F j).indicator fun _ : Ω => M) P :=
      (integrable_const M).indicator (hFm j)
    have h1 := integral_mono_ae (hYi j) ((hTi j).add i2) ((hcmp j).mono fun a h => h.2)
    rw [integral_add' (hTi j) i2, integral_indicator_const _ (hFm j), smul_eq_mul,
      integral_segment hω hE s j] at h1
    have h2 : P.real (F j) * M ≤ pbar s * M := by
      refine mul_le_mul_of_nonneg_right ((hFP j).trans ?_) hM0
      exact le_add_of_nonneg_right (by positivity)
    rw [mul_comm (pbar s)] at h2
    linarith
  -- the sum of the localized costs
  set S : Ω → ℝ := fun a => ∑ j ∈ Finset.range k, (Y j a - ∫ b, Y j b ∂P) with hS
  have hSm : Measurable S :=
    Finset.measurable_sum _ fun j _ => (hYm j).sub_const _
  have hSi : Integrable S P :=
    integrable_finsetSum _ fun j _ => (hYi j).sub (integrable_const _)
  have hvar := integral_sq_sum_le (P := P) hYm hY0 hYM hind k
  have hS2i : Integrable (fun a => S a ^ 2) P := by
    refine Integrable.of_bound (hSm.pow_const 2).aestronglyMeasurable
      ((∑ j ∈ Finset.range k, (M + |∫ b, Y j b ∂P|)) ^ 2) (ae_of_all _ fun a => ?_)
    rw [norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)) 2
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg (hY0 j a)]
    exact hYM j a
  set h0 : ℝ := s * √k with hh0
  have hh00 : 0 < h0 := mul_pos hs0 (sqrt_pos.2 (by linarith))
  have habs : ∫ a, |S a| ∂P ≤ C * s * √k := by
    have le : ∀ a, |S a| ≤ (S a ^ 2 / h0 + h0) / 2 := by
      intro a
      have e : (S a ^ 2 / h0 + h0) / 2 - |S a| = (|S a| - h0) ^ 2 / (2 * h0) := by
        rw [← sq_abs (S a)]
        field_simp
        ring
      have : 0 ≤ (|S a| - h0) ^ 2 / (2 * h0) := by positivity
      linarith
    have i1 : Integrable (fun a => (S a ^ 2 / h0 + h0) / 2) P :=
      ((hS2i.div_const _).add (integrable_const _)).div_const _
    refine (integral_mono hSi.abs i1 le).trans ?_
    rw [integral_div, integral_add (hS2i.div_const _) (integrable_const _), integral_div]
    simp only [integral_const, probReal_univ, one_smul]
    have h1 : (∫ a, S a ^ 2 ∂P) / h0 ≤ (C - 1) * h0 := by
      rw [div_le_iff₀ hh00]
      refine hvar.trans (le_of_eq ?_)
      have e : h0 * h0 = s ^ 2 * k := by
        rw [hh0, mul_mul_mul_comm, mul_self_sqrt (Nat.cast_nonneg _), pow_two]
      rw [mul_assoc (C - 1), e, hC, hM]
      ring
    have h2 : (1 : ℝ) ≤ C := by
      rw [hC]
      have : (0 : ℝ) ≤ (2 * m + 1) * (2 * K) ^ 2 := by positivity
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hh00.le
    have e : C * s * √k = C * h0 := by rw [hh0]; ring
    rw [e]
    linarith
  -- assemble
  have key : ∀ᵐ a ∂P, max (Tc E (ω a) 0 (pt s k) - k * mT) 0
      ≤ |S a| + ∑ j ∈ Finset.range k, (F j ∪ G j).indicator (T j) a + k * (M * pbar s) := by
    have all : ∀ᵐ a ∂P, ∀ j, T j a ≤ Y j a + (F j ∪ G j).indicator (T j) a :=
      ae_all_iff.2 fun j => (hcmp j).mono fun a h => h.1
    filter_upwards [all, ae_le_sum hω hE s k hk] with a h1 h2
    have h3 : ∑ j ∈ Finset.range k, T j a
        ≤ ∑ j ∈ Finset.range k, Y j a + ∑ j ∈ Finset.range k, (F j ∪ G j).indicator (T j) a := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => h1 j
    have h4 : ∑ j ∈ Finset.range k, Y j a ≤ S a + k * (mT + M * pbar s) := by
      have h5 : ∑ j ∈ Finset.range k, ∫ b, Y j b ∂P ≤ k * (mT + M * pbar s) := by
        refine (Finset.sum_le_sum fun j _ => hEY j).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp only [hS, Finset.sum_sub_distrib]
      linarith
    have h6 : 0 ≤ ∑ j ∈ Finset.range k, (F j ∪ G j).indicator (T j) a :=
      Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => Rate.T_nonneg _ _) _
    have h7 : 0 ≤ (k : ℝ) * (M * pbar s) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hM0 (hpbar0 s).le)
    have h8 := le_abs_self (S a)
    refine max_le ?_ (by linarith [abs_nonneg (S a)])
    rw [mul_add] at h4
    linarith
  have iB : Integrable (fun a => ∑ j ∈ Finset.range k, (F j ∪ G j).indicator (T j) a) P :=
    integrable_finsetSum _ fun j _ => (hTi j).indicator ((hFm j).union (hGm j))
  have iL : Integrable (fun a => max (Tc E (ω a) 0 (pt s k) - k * mT) 0) P :=
    ((Rate.integrable_T hω hE _ _).sub (integrable_const _)).pos_part
  have i3 : Integrable
      (fun a => |S a| + ∑ j ∈ Finset.range k, (F j ∪ G j).indicator (T j) a) P := hSi.abs.add iB
  have h1 := integral_mono_ae iL (i3.add (integrable_const (k * (M * pbar s)))) key
  rw [integral_add' i3 (integrable_const _), integral_add hSi.abs iB,
    integral_finsetSum _ fun j _ => (hTi j).indicator ((hFm j).union (hGm j))] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  have h2 : ∑ j ∈ Finset.range k, ∫ a, (F j ∪ G j).indicator (T j) a ∂P ≤ k * (D * δ * s) := by
    refine (Finset.sum_le_sum fun j _ => hbadI j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h3 : k * (D * δ * s) + k * (M * pbar s) ≤ ε * (k * s) := by
    have h4 := mul_le_mul_of_nonneg_right (hs1 s ((le_max_left _ _).trans hs))
      (show (0 : ℝ) ≤ k * s by positivity)
    refine le_trans (le_of_eq ?_) h4
    rw [hM, hδ]
    ring
  linarith

end Ch2
end ProximityRoutesKPZ
