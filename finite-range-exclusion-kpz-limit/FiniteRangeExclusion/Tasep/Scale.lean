/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.FarExit
public import FiniteRangeExclusion.Tasep.CutEst

/-!
# The lower tail of the last passage value at the scale `T`

`weight_lower_tail_scaled`: for a box of size of order `T ^ 3` and a path which stays near the
line `i / w₀ + j / (1 - w₀) = C`, the zero-boundary value at `(m, n)` is rarely smaller than
`m / w₀ + n / (1 - w₀) - C` by more than a multiple of `T`.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Tasep

variable {m n : ℕ}

theorem measurePreserving_castLE_pi {k K : ℕ} (h : k ≤ K) {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (fun (f : Fin K → ℝ) i => f (Fin.castLE h i))
      (Measure.pi fun _ => expMeasure r) (Measure.pi fun _ => expMeasure r) := by
  have P := isProbabilityMeasure_expMeasure hr
  have e : Function.Injective (Fin.castLE h) := Fin.castLE_injective h
  have m1 : Measurable fun (f : Fin K → ℝ) i => f (Fin.castLE h i) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  refine ⟨m1, ?_⟩
  refine (Measure.pi_eq fun a ha => ?_).symm.symm
  rw [Measure.map_apply m1 (MeasurableSet.univ_pi ha)]
  set b : Fin K → Set ℝ := fun j => if hj : (j : ℕ) < k then a ⟨j, hj⟩ else Set.univ with hb
  have pre : (fun (f : Fin K → ℝ) i => f (Fin.castLE h i)) ⁻¹' Set.pi Set.univ a
      = Set.pi Set.univ b := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi, hb]
    constructor
    · intro hf j
      split_ifs with hj
      · exact hf ⟨j, hj⟩
      · trivial
    · intro hf i
      have := hf (Fin.castLE h i)
      rw [dif_pos (show ((Fin.castLE h i : Fin K) : ℕ) < k from i.isLt)] at this
      exact this
  rw [pre, Measure.pi_pi]
  have split : ∀ j : Fin K, expMeasure r (b j)
      = if hj : (j : ℕ) < k then expMeasure r (a ⟨j, hj⟩) else 1 := by
    intro j
    simp only [hb]
    split_ifs
    exacts [rfl, measure_univ]
  simp only [split]
  symm
  refine Finset.prod_bij_ne_one (fun i _ _ => Fin.castLE h i) (fun _ _ _ => Finset.mem_univ _)
    (fun _ _ _ _ _ _ he => e he) (fun j _ hj => ?_) (fun i _ _ => ?_)
  · by_cases c : (j : ℕ) < k
    · refine ⟨⟨j, c⟩, Finset.mem_univ _, ?_, rfl⟩
      rwa [dif_pos c] at hj
    · rw [dif_neg c] at hj
      exact absurd rfl hj
  · rw [dif_pos (show ((Fin.castLE h i : Fin K) : ℕ) < k from i.isLt)]
    rfl

/-- The walk bound for the first `k` of `K` increments. -/
theorem walk_dev_le {r θ x : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) (hθr : θ ≤ r / 2) {k K : ℕ}
    (h : k ≤ K) :
    (Measure.pi fun _ : Fin K => expMeasure r)
        {s | ∃ l ≤ k, x ≤ |∑ t ∈ range l, extZero s t - l / r|}
      ≤ ENNReal.ofReal (3 * Real.exp (-(θ * x) / 2 + k * θ ^ 2 / r ^ 2)) := by
  have mp := measurePreserving_castLE_pi h hr
  set E : Set (Fin k → ℝ) := {s | ∃ l ≤ k, x ≤ |∑ t ∈ range l, extZero s t - l / r|} with hE
  have Em : MeasurableSet E := by
    have : E = ⋃ l ∈ Finset.Iic k, {s | x ≤ |∑ t ∈ range l, extZero s t - l / r|} := by
      ext s
      simp [hE]
    rw [this]
    refine (Finset.Iic k).measurableSet_biUnion fun l _ => ?_
    exact measurableSet_le measurable_const
      ((Finset.measurable_sum _ fun t _ => measurable_extZero t).sub_const _).abs
  have pre : {s : Fin K → ℝ | ∃ l ≤ k, x ≤ |∑ t ∈ range l, extZero s t - l / r|}
      = (fun (f : Fin K → ℝ) i => f (Fin.castLE h i)) ⁻¹' E := by
    ext s
    have same : ∀ l ≤ k, ∑ t ∈ range l, extZero s t
        = ∑ t ∈ range l, extZero (fun i => s (Fin.castLE h i)) t := by
      intro l hl
      refine Finset.sum_congr rfl fun t ht => ?_
      have t1 : t < k := lt_of_lt_of_le (Finset.mem_range.1 ht) hl
      have t2 : t < K := lt_of_lt_of_le t1 h
      unfold extZero
      rw [dif_pos t1, dif_pos t2]
      rfl
    simp only [hE, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨l, hl, hx⟩
      exact ⟨l, hl, (same l hl) ▸ hx⟩
    · rintro ⟨l, hl, hx⟩
      exact ⟨l, hl, (same l hl).symm ▸ hx⟩
  rw [pre, mp.measure_preimage Em.nullMeasurableSet]
  exact walk_dev hr hθ hθr k

/-- Both walks, restricted to the first indices. -/
theorem state_walk_dev {r₁ r₂ θ x : ℝ} (h1 : 1 / 4 ≤ r₁) (h2 : 1 / 4 ≤ r₂) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / 8) {k₁ k₂ P : ℕ} (hk1 : k₁ ≤ m) (hk2 : k₂ ≤ n) (hP1 : k₁ ≤ P)
    (hP2 : k₂ ≤ P) :
    stateLaw m n r₁ r₂ {s | (∃ l ≤ k₁, x ≤ |sum₁ s l - l / r₁|)
        ∨ ∃ l ≤ k₂, x ≤ |sum₂ s l - l / r₂|}
      ≤ ENNReal.ofReal (6 * Real.exp (-(θ * x) / 2 + 16 * P * θ ^ 2)) := by
  have r1 : 0 < r₁ := by linarith
  have r2 : 0 < r₂ := by linarith
  have P1 := isProbabilityMeasure_expMeasure r1
  have P2 := isProbabilityMeasure_expMeasure r2
  set A : Set (Fin m → ℝ) := {s | ∃ l ≤ k₁, x ≤ |∑ t ∈ range l, extZero s t - l / r₁|} with hA
  set B : Set (Fin n → ℝ) := {s | ∃ l ≤ k₂, x ≤ |∑ t ∈ range l, extZero s t - l / r₂|} with hB
  have sub : {s : LState m n | (∃ l ≤ k₁, x ≤ |sum₁ s l - l / r₁|)
        ∨ ∃ l ≤ k₂, x ≤ |sum₂ s l - l / r₂|} ⊆ A ×ˢ Set.univ ∪ Set.univ ×ˢ B := by
    rintro s (h | h)
    exacts [Or.inl ⟨h, Set.mem_univ _⟩, Or.inr ⟨Set.mem_univ _, h⟩]
  have bound : ∀ (r : ℝ) (k : ℕ), 1 / 4 ≤ r → k ≤ P →
      3 * Real.exp (-(θ * x) / 2 + k * θ ^ 2 / r ^ 2)
        ≤ 3 * Real.exp (-(θ * x) / 2 + 16 * P * θ ^ 2) := by
    intro r k hr hk
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (add_le_add le_rfl ?_)) (by norm_num)
    have r0 : 0 < r := by linarith
    rw [div_le_iff₀ (by positivity)]
    have a : (k : ℝ) ≤ P := by exact_mod_cast hk
    have b : 1 ≤ 16 * r ^ 2 := by nlinarith
    have c : (k : ℝ) * θ ^ 2 ≤ P * θ ^ 2 := mul_le_mul_of_nonneg_right a (sq_nonneg _)
    have d := mul_le_mul_of_nonneg_left b (mul_nonneg (Nat.cast_nonneg P) (sq_nonneg θ))
    calc (k : ℝ) * θ ^ 2 ≤ P * θ ^ 2 * 1 := by rw [mul_one]; exact c
      _ ≤ P * θ ^ 2 * (16 * r ^ 2) := d
      _ = 16 * P * θ ^ 2 * r ^ 2 := by ring
  unfold stateLaw
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, measure_univ, one_mul]
  have e : 6 * Real.exp (-(θ * x) / 2 + 16 * P * θ ^ 2)
      = 3 * Real.exp (-(θ * x) / 2 + 16 * P * θ ^ 2)
        + 3 * Real.exp (-(θ * x) / 2 + 16 * P * θ ^ 2) := by ring
  rw [e, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ ?_
  · exact (walk_dev_le r1 hθ (by linarith) hk1).trans
      (ENNReal.ofReal_le_ofReal (bound r₁ k₁ h1 hP1))
  · exact (walk_dev_le r2 hθ (by linarith) hk2).trans
      (ENNReal.ofReal_le_ofReal (bound r₂ k₂ h2 hP2))

set_option maxHeartbeats 1600000 in
/-- The exponent of a far term, at the base rate `w₀`. -/
theorem far_exponent {T e s y V w₀ : ℝ} {m n : ℕ} (hT : 16 ≤ T) (he : 1 / T ≤ e)
    (he8 : e ≤ 1 / 8) (hw1 : 7 / 16 ≤ w₀) (hw2 : w₀ ≤ 9 / 16)
    (hV : V = m / w₀ + n / (1 - w₀) - s * T) (hbox : (m : ℝ) + n ≤ T ^ 3)
    (hy : e * (m / w₀ ^ 2 - n / (1 - w₀) ^ 2) + 64 * e ^ 2 * (m + n) + s * T + s * T ≤ y) :
    ((w₀ - e + 1 / T / 2) / (w₀ - e - 1 / T / 2)) ^ m
        * ((1 - (w₀ - e - 1 / T / 2)) / (1 - (w₀ - e + 1 / T / 2))) ^ n
        * Real.exp (-(((w₀ - e + 1 / T / 2) - (w₀ - e - 1 / T / 2)) * (V + y)))
      ≤ Real.exp (22 - s) := by
  have hT0 : 0 < T := by linarith
  set ε := 1 / T with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 / 16 := by
    rw [hε]
    exact one_div_le_one_div_of_le (by norm_num) hT
  have e0 : 0 ≤ e := ε0.le.trans he
  set p : ℝ := w₀ - e with hp
  set q : ℝ := 1 - w₀ + e with hq
  have p0 : 5 / 16 ≤ p := by linarith
  have q0 : 7 / 16 ≤ q := by linarith
  set a := ε / (2 * p) with ha
  set a' := ε / (2 * q) with ha'
  have a0 : 0 ≤ a := by positivity
  have a'0 : 0 ≤ a' := by positivity
  have a2 : a ≤ 8 / 5 * ε := by
    rw [ha, div_le_iff₀ (by linarith)]
    nlinarith
  have a'2 : a' ≤ 8 / 5 * ε := by
    rw [ha', div_le_iff₀ (by linarith)]
    nlinarith
  have a1 : a ≤ 1 / 2 := by linarith
  have a'1 : a' ≤ 1 / 2 := by linarith
  have q1 : (p + ε / 2) / (p - ε / 2) = (1 + a) / (1 - a) := by
    have d1 : p - ε / 2 ≠ 0 := by
      have : 0 < p - ε / 2 := by linarith
      exact this.ne'
    have d2 : 1 - a ≠ 0 := by
      have : 0 < 1 - a := by linarith
      exact this.ne'
    have p1 : p ≠ 0 := by linarith
    rw [div_eq_div_iff d1 d2, ha]
    field_simp
    ring
  have q2 : (1 - (p - ε / 2)) / (1 - (p + ε / 2)) = (1 + a') / (1 - a') := by
    have e1 : 1 - (p - ε / 2) = q + ε / 2 := by rw [hp, hq]; ring
    have e2 : 1 - (p + ε / 2) = q - ε / 2 := by rw [hp, hq]; ring
    have d1 : q - ε / 2 ≠ 0 := by
      have : 0 < q - ε / 2 := by linarith
      exact this.ne'
    have d2 : 1 - a' ≠ 0 := by
      have : 0 < 1 - a' := by linarith
      exact this.ne'
    have q1' : q ≠ 0 := by linarith
    rw [e1, e2, div_eq_div_iff d1 d2, ha']
    field_simp
    ring
  have h1 : 0 < (1 + a) / (1 - a) := div_pos (by linarith) (by linarith)
  have h2 : 0 < (1 + a') / (1 - a') := div_pos (by linarith) (by linarith)
  have width : (p + ε / 2) - (p - ε / 2) = ε := by ring
  rw [q1, q2, width, ← Real.exp_log h1, ← Real.exp_log h2, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have l1 := mul_le_mul_of_nonneg_left (log_ratio_le a0 a1) m0
  have l2 := mul_le_mul_of_nonneg_left (log_ratio_le a'0 a'1) n0
  have cube : ∀ b : ℝ, 0 ≤ b → b ≤ 8 / 5 * ε → 8 / 3 * b ^ 3 ≤ 11 * ε ^ 3 := by
    intro b b0 b2
    have := pow_le_pow_left₀ b0 b2 3
    have e3 : (0 : ℝ) ≤ ε ^ 3 := by positivity
    rw [mul_pow] at this
    nlinarith
  have c1 := mul_le_mul_of_nonneg_left (cube a a0 a2) m0
  have c2 := mul_le_mul_of_nonneg_left (cube a' a'0 a'2) n0
  have csum : ((m : ℝ) + n) * (11 * ε ^ 3) ≤ 22 := by
    refine (mul_le_mul_of_nonneg_right hbox (by positivity)).trans ?_
    have : T ^ 3 * (11 * ε ^ 3) = 11 := by
      rw [hε]
      field_simp
    linarith
  -- the expansion around the base rate
  have w0 : (0 : ℝ) < w₀ := by linarith
  have w1 : (0 : ℝ) < 1 - w₀ := by linarith
  have x1 : 1 / p ≤ 1 / w₀ + e / w₀ ^ 2 + 64 * e ^ 2 := by
    have id : 1 / p = 1 / w₀ + e / w₀ ^ 2 + e ^ 2 / (w₀ ^ 2 * p) := by
      have : p ≠ 0 := by linarith
      field_simp
      rw [hp]
      ring
    have : e ^ 2 / (w₀ ^ 2 * p) ≤ 64 * e ^ 2 := by
      rw [div_le_iff₀ (mul_pos (pow_pos w0 2) (by linarith))]
      have a : 1 / 64 ≤ w₀ ^ 2 * p := by
        have := mul_le_mul (pow_le_pow_left₀ (by norm_num) hw1 2) p0 (by norm_num) (sq_nonneg _)
        norm_num at this
        linarith
      have := mul_le_mul_of_nonneg_left a (show 0 ≤ 64 * e ^ 2 by positivity)
      linarith
    linarith
  have x2 : 1 / q ≤ 1 / (1 - w₀) - e / (1 - w₀) ^ 2 + 64 * e ^ 2 := by
    have id : 1 / q = 1 / (1 - w₀) - e / (1 - w₀) ^ 2 + e ^ 2 / ((1 - w₀) ^ 2 * q) := by
      have : q ≠ 0 := by linarith
      have : 1 - w₀ ≠ 0 := w1.ne'
      field_simp
      rw [hq]
      ring
    have : e ^ 2 / ((1 - w₀) ^ 2 * q) ≤ 64 * e ^ 2 := by
      rw [div_le_iff₀ (mul_pos (pow_pos w1 2) (by linarith))]
      have a : 1 / 64 ≤ (1 - w₀) ^ 2 * q := by
        have := mul_le_mul (pow_le_pow_left₀ (by norm_num) (show 7 / 16 ≤ 1 - w₀ by linarith) 2)
          q0 (by norm_num) (sq_nonneg _)
        norm_num at this
        linarith
      have := mul_le_mul_of_nonneg_left a (show 0 ≤ 64 * e ^ 2 by positivity)
      linarith
    linarith
  have m1 : (m : ℝ) * (2 * a) ≤ ε * (m * (1 / w₀ + e / w₀ ^ 2 + 64 * e ^ 2)) := by
    have e1 : (m : ℝ) * (2 * a) = ε * (m * (1 / p)) := by
      have : p ≠ 0 := by linarith
      rw [ha]
      field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x1 m0) ε0.le
  have m2 : (n : ℝ) * (2 * a') ≤ ε * (n * (1 / (1 - w₀) - e / (1 - w₀) ^ 2 + 64 * e ^ 2)) := by
    have e1 : (n : ℝ) * (2 * a') = ε * (n * (1 / q)) := by
      have : q ≠ 0 := by linarith
      rw [ha']
      field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x2 n0) ε0.le
  have goal : ε * (m * (1 / w₀ + e / w₀ ^ 2 + 64 * e ^ 2))
      + ε * (n * (1 / (1 - w₀) - e / (1 - w₀) ^ 2 + 64 * e ^ 2)) - ε * (V + y) ≤ -s := by
    have inner : (m : ℝ) * (1 / w₀ + e / w₀ ^ 2 + 64 * e ^ 2)
        + n * (1 / (1 - w₀) - e / (1 - w₀) ^ 2 + 64 * e ^ 2) - (V + y) ≤ -(s * T) := by
      have id : (m : ℝ) * (1 / w₀ + e / w₀ ^ 2 + 64 * e ^ 2)
          + n * (1 / (1 - w₀) - e / (1 - w₀) ^ 2 + 64 * e ^ 2)
          = m / w₀ + n / (1 - w₀) + e * (m / w₀ ^ 2 - n / (1 - w₀) ^ 2)
            + 64 * e ^ 2 * (m + n) := by ring
      rw [id, hV]
      linarith
    have := mul_le_mul_of_nonneg_left inner ε0.le
    have es : ε * -(s * T) = -s := by
      rw [hε]
      field_simp
    linarith
  rw [mul_add] at l1 l2
  rw [add_mul] at csum
  linarith

set_option maxHeartbeats 1600000 in
/-- **Lower tail at the scale `T`**, at the base rate `w₀`. -/
theorem weight_lower_tail_scaled {b : ℕ → ℕ} (hb : Antitone b) (hbn : ∀ i, b i ≤ n)
    {T e s x θ C w₀ : ℝ} {P Q₁ Q₂ : ℕ} (hT : 16 ≤ T) (hs : 0 ≤ s) (he : 1 / T ≤ e)
    (he8 : e ≤ 1 / 8) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 8) (hx : 0 ≤ x) (hC : 0 ≤ C)
    (hw1 : 7 / 16 ≤ w₀) (hw2 : w₀ ≤ 9 / 16)
    (hbox : (m : ℝ) + n ≤ T ^ 3) (hQ1 : Q₁ ≤ P) (hQ2 : Q₂ ≤ P) (hPm : P ≤ m) (hPn : P ≤ n)
    (near : ∀ i j, i ≤ m → j ≤ n → OnPath b i j → i < P → j < P →
      (i : ℝ) / w₀ + j / (1 - w₀) ≤ C)
    (farI : ∀ i j, i ≤ m → j ≤ n → OnPath b i j → P ≤ i → j ≤ Q₁)
    (farJ : ∀ i j, i ≤ m → j ≤ n → OnPath b i j → P ≤ j → i ≤ Q₂)
    (gain₁ : e * (m / w₀ ^ 2 - n / (1 - w₀) ^ 2) + 64 * e ^ 2 * (m + n) + 2 * (s * T)
      ≤ e * (P / w₀ ^ 2 - Q₁ / (1 - w₀) ^ 2) - 6 * (1 / T) * (P + Q₁) - 2 * x)
    (gain₂ : e * (n / (1 - w₀) ^ 2 - m / w₀ ^ 2) + 64 * e ^ 2 * (m + n) + 2 * (s * T)
      ≤ e * (P / (1 - w₀) ^ 2 - Q₂ / w₀ ^ 2) - 6 * (1 / T) * (P + Q₂) - 2 * x) :
    weightLaw m n {ω | lppB b (fun _ _ => 0) (wext ω) m n
        < m / w₀ + n / (1 - w₀) - s * T - ((1 + 4 * (1 / T)) * C + 2 * x)}
      ≤ ENNReal.ofReal (Real.exp (-s) + 2 * Real.exp (22 - s)
          + 18 * Real.exp (-(θ * x) / 2 + 16 * P * θ ^ 2)) := by
  have hT0 : 0 < T := by linarith
  set ε := 1 / T with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 / 16 := by
    rw [hε]
    exact one_div_le_one_div_of_le (by norm_num) hT
  have e0 : 0 ≤ e := ε0.le.trans he
  have v0 : (0 : ℝ) < w₀ := by linarith
  have v1 : (0 : ℝ) < 1 - w₀ := by linarith
  set z : ℝ := w₀ - ε / 2 with hz
  set w : ℝ := w₀ + ε / 2 with hw
  set w₁ : ℝ := w₀ - e + ε / 2 with hw₁
  set z₁ : ℝ := w₀ - e - ε / 2 with hz₁
  set w₂ : ℝ := w₀ + e + ε / 2 with hw₂
  set z₂ : ℝ := w₀ + e - ε / 2 with hz₂
  set l : ℝ := z / w₁ with hl
  set u : ℝ := (1 - w) / (1 - z₁) with hu
  set l' : ℝ := z / w₂ with hl'
  set u' : ℝ := (1 - w) / (1 - z₂) with hu'
  have z0 : 13 / 32 ≤ z := by linarith
  have w10 : 5 / 16 ≤ w₁ := by linarith
  have w20 : 7 / 16 ≤ w₂ := by linarith
  have oneu : 13 / 32 ≤ 1 - w := by linarith
  have p1 : 7 / 16 ≤ 1 - z₁ := by linarith
  have p2 : 5 / 16 ≤ 1 - z₂ := by linarith
  have hl1 : 1 ≤ l := by
    rw [hl, one_le_div (by linarith)]
    linarith
  have hu0 : 0 < u := div_pos (by linarith) (by linarith)
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one (by linarith)]
    linarith
  have hl'0 : 0 < l' := div_pos (by linarith) (by linarith)
  have hl'1 : l' ≤ 1 := by
    rw [hl', div_le_one (by linarith)]
    linarith
  have hu'1 : 1 ≤ u' := by
    rw [hu', one_le_div (by linarith)]
    linarith
  have r1 : z / l = w₁ := by
    rw [hl, div_div_cancel₀ (by linarith : z ≠ 0)]
  have r2 : (1 - w) / u = 1 - z₁ := by
    rw [hu, div_div_cancel₀ (by linarith : 1 - w ≠ 0)]
  have r1' : z / l' = w₂ := by
    rw [hl', div_div_cancel₀ (by linarith : z ≠ 0)]
  have r2' : (1 - w) / u' = 1 - z₂ := by
    rw [hu', div_div_cancel₀ (by linarith : 1 - w ≠ 0)]
  set c : ℝ := (1 + 4 * ε) * C + 2 * x with hc
  set y : ℝ := e * (P / w₀ ^ 2 - Q₁ / (1 - w₀) ^ 2) - 6 * ε * (P + Q₁) - 2 * x with hy
  set y' : ℝ := e * (P / (1 - w₀) ^ 2 - Q₂ / w₀ ^ 2) - 6 * ε * (P + Q₂) - 2 * x with hy'
  set V : ℝ := m / w₀ + n / (1 - w₀) - s * T with hV
  have c0 : 0 ≤ c := by
    have : 0 ≤ (1 + 4 * ε) * C := mul_nonneg (by linarith) hC
    rw [hc]
    linarith
  have main := weight_lower_tail_far (m := m) (n := n) (w := w) (z := z) (by linarith)
    (by linarith) (by linarith) hb hbn (l := l) (u := u) (l' := l') (u' := u') (c := c)
    (V := V) (y := y) (y' := y') (iu := P) (ju := Q₁) (iv := Q₂) (jv := P) c0 hl1 hu0 hu1 hl'0
    hl'1 hu'1 farI farJ (w₁ := w₁) (z₁ := z₁) (w₂ := w₂) (z₂ := z₂) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r1 r2 r1' r2'
  refine main.trans ?_
  have rz : 1 / 4 ≤ z := by linarith
  have rw' : 1 / 4 ≤ 1 - w := by linarith
  set W := Real.exp (-(θ * x) / 2 + 16 * P * θ ^ 2) with hW
  have W0 : 0 ≤ W := (Real.exp_pos _).le
  -- the first term
  have half : ∀ v : ℝ, 7 / 16 ≤ v → (v - ε / 2) / (v + ε / 2) ≤ Real.exp (-(ε / v)) := by
    intro v hv
    have v0 : 0 < v := by linarith
    set d : ℝ := ε / (2 * v) with hd
    have d0 : 0 ≤ d := by positivity
    have d1 : d < 1 := by
      rw [hd, div_lt_one (by positivity)]
      linarith
    have q : (v - ε / 2) / (v + ε / 2) = (1 - d) / (1 + d) := by
      have a : v + ε / 2 ≠ 0 := by
        have : 0 < v + ε / 2 := by linarith
        exact this.ne'
      have b : 1 + d ≠ 0 := by
        have : 0 < 1 + d := by linarith
        exact this.ne'
      have v1 : v ≠ 0 := v0.ne'
      rw [div_eq_div_iff a b, hd]
      field_simp
      ring
    have ev : ε / v = 2 * d := by
      rw [hd]
      field_simp
    rw [q, ev, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by linarith) (Real.exp_pos _),
      one_mul]
    have a : Real.exp (2 * d) ≤ (1 + d) / (1 - d) := by
      have p : 0 < (1 + d) / (1 - d) := div_pos (by linarith) (by linarith)
      rw [← Real.exp_log p]
      refine Real.exp_le_exp.2 ?_
      rw [Real.log_div (by linarith) (by linarith)]
      have := Real.sum_range_le_log_div d0 d1 1
      rw [Finset.sum_range_one, Real.log_div (by linarith) (by linarith)] at this
      simp only [Nat.cast_zero, mul_zero, zero_add, pow_one, div_one] at this
      linarith
    have := mul_le_mul_of_nonneg_left a (by linarith : (0 : ℝ) ≤ 1 - d)
    rwa [mul_div_cancel₀ _ (by linarith : 1 - d ≠ 0)] at this
  have t0 : (z / w) ^ m * ((1 - w) / (1 - z)) ^ n * Real.exp ((w - z) * V)
      ≤ Real.exp (-s) := by
    have e1 : (1 - w) / (1 - z) = (1 - w₀ - ε / 2) / (1 - w₀ + ε / 2) := by
      rw [hw, hz]
      ring
    have a := pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith) : 0 ≤ z / w)
      (half w₀ hw1) m
    have b := pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith) : 0 ≤ (1 - w) / (1 - z))
      (e1.le.trans (half (1 - w₀) (by linarith))) n
    refine (mul_le_mul_of_nonneg_right (mul_le_mul a b (pow_nonneg
      (div_nonneg (by linarith) (by linarith)) _) (pow_nonneg (Real.exp_pos _).le _))
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have wz : w - z = ε := by rw [hw, hz]; ring
    have es : ε * (s * T) = s := by
      rw [hε]
      field_simp
    have v2 : w₀ ≠ 0 := v0.ne'
    have v3 : 1 - w₀ ≠ 0 := v1.ne'
    rw [wz, hV]
    have id : (m : ℝ) * -(ε / w₀) + n * -(ε / (1 - w₀))
        + ε * (m / w₀ + n / (1 - w₀) - s * T) = -(ε * (s * T)) := by ring
    rw [id, es]
  have hy1 : e * (m / w₀ ^ 2 - n / (1 - w₀) ^ 2) + 64 * e ^ 2 * (m + n) + s * T + s * T ≤ y := by
    rw [hy]
    linarith
  have hy2 : e * (n / (1 - w₀) ^ 2 - m / (1 - (1 - w₀)) ^ 2) + 64 * e ^ 2 * (n + m) + s * T
      + s * T ≤ y' := by
    rw [hy', show 1 - (1 - w₀) = w₀ by ring, add_comm (n : ℝ) m]
    linarith
  have t1 := far_exponent (m := m) (n := n) (T := T) (e := e) (s := s) (y := y) (V := V)
    (w₀ := w₀) hT (hε ▸ he) he8 hw1 hw2 hV hbox hy1
  -- the second far term is the first one with the two sides exchanged
  have t2 := far_exponent (m := n) (n := m) (T := T) (e := e) (s := s) (y := y') (V := V)
    (w₀ := 1 - w₀) hT (hε ▸ he) he8 (by linarith) (by linarith)
    (by rw [hV, show 1 - (1 - w₀) = w₀ by ring]; ring) (by rwa [add_comm]) hy2
  rw [← hε] at t1 t2
  rw [← hw₁, ← hz₁] at t1
  have t2' : (w₂ / z₂) ^ m * ((1 - z₂) / (1 - w₂)) ^ n * Real.exp (-((w₂ - z₂) * (V + y')))
      ≤ Real.exp (22 - s) := by
    have e1 : 1 - w₀ - e + ε / 2 = 1 - z₂ := by rw [hz₂]; ring
    have e2 : 1 - w₀ - e - ε / 2 = 1 - w₂ := by rw [hw₂]; ring
    rw [e1, e2, sub_sub_cancel, sub_sub_cancel] at t2
    have d' : (1 - z₂) - (1 - w₂) = w₂ - z₂ := by ring
    rw [d', mul_comm (((1 - z₂) / (1 - w₂)) ^ n)] at t2
    exact t2
  -- the walks
  have near' : stateLaw m n z (1 - w)
      {s' | ∃ i j, i ≤ m ∧ j ≤ n ∧ OnPath b i j ∧ i < P ∧ j < P ∧ c < sval s' i j}
      ≤ ENNReal.ofReal (6 * W) := by
    refine (measure_mono ?_).trans (state_walk_dev (x := x) rz rw' hθ hθ1 hPm hPn le_rfl le_rfl)
    rintro s' ⟨i, j, hi, hj, hp, iP, jP, h⟩
    by_contra con
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at con
    have a := (abs_lt.1 (con.1 i iP.le)).2
    have bb := (abs_lt.1 (con.2 j jP.le)).2
    have ij := near i j hi hj hp iP jP
    have k : ∀ v d : ℝ, 13 / 32 ≤ d → d = v - ε / 2 → 7 / 16 ≤ v → ∀ i : ℕ,
        (i : ℝ) / d ≤ (1 + 4 * ε) * (i / v) := by
      intro v d hd hdv hv i
      have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have v0 : 0 < v := by linarith
      rw [show (1 + 4 * ε) * ((i : ℝ) / v) = (1 + 4 * ε) * i / v by ring,
        div_le_div_iff₀ (by linarith) v0]
      have : v ≤ (1 + 4 * ε) * d := by
        have := mul_le_mul_of_nonneg_left hv ε0.le
        have := mul_le_mul_of_nonneg_left ε1 ε0.le
        rw [hdv]
        linarith
      have := mul_le_mul_of_nonneg_left this i0
      linarith
    have ki := k w₀ z z0 rfl hw1 i
    have kj := k (1 - w₀) (1 - w) oneu (by rw [hw]; ring) (by linarith) j
    have tot := mul_le_mul_of_nonneg_left ij (by linarith : (0 : ℝ) ≤ 1 + 4 * ε)
    rw [sval_eq_sums, hc] at h
    linarith
  have gainW : ∀ (k₁ k₂ : ℕ), k₁ ≤ m → k₂ ≤ n → k₁ ≤ P → k₂ ≤ P →
      ∀ S : Set (LState m n),
      (S ⊆ {s' | (∃ l ≤ k₁, x ≤ |sum₁ s' l - l / z|) ∨ ∃ l ≤ k₂, x ≤ |sum₂ s' l - l / (1 - w)|}) →
      stateLaw m n z (1 - w) S ≤ ENNReal.ofReal (6 * W) := fun k₁ k₂ h1 h2 h3 h4 S hS =>
    (measure_mono hS).trans (state_walk_dev rz rw' hθ hθ1 h1 h2 h3 h4)
  -- the means of the gains
  have sq : ∀ v a b : ℝ, 7 / 16 ≤ v → 0 < a → 0 < b → a * b ≤ v ^ 2 → ∀ (d : ℝ), 0 ≤ d →
      ∀ k : ℕ, d * (k / v ^ 2) ≤ d / b * (k / a) := by
    intro v a b hv a0 b0 hab d d0 k
    have e1 : d / b * ((k : ℝ) / a) = d * (k / (a * b)) := by
      field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg k) (mul_pos a0 b0) hab) d0
  have sq' : ∀ v a b : ℝ, 7 / 16 ≤ v → 0 < a → 0 < b → v ^ 2 ≤ a * b → ∀ (d : ℝ), 0 ≤ d →
      ∀ k : ℕ, d / b * (k / a) ≤ d * (k / v ^ 2) := by
    intro v a b hv a0 b0 hab d d0 k
    have e1 : d / b * ((k : ℝ) / a) = d * (k / (a * b)) := by
      field_simp
    rw [e1]
    have v0 : 0 < v := by linarith
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg k) (pow_pos v0 2) hab) d0
  have six : ∀ v : ℝ, 7 / 16 ≤ v → ∀ k : ℕ, ε * (k / v ^ 2) ≤ 6 * ε * k := by
    intro v hv k
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (k : ℝ) / v ^ 2 ≤ 6 * k := by
      rw [div_le_iff₀ (pow_pos (by linarith) 2)]
      have a := pow_le_pow_left₀ (by norm_num) hv 2
      have := mul_le_mul_of_nonneg_left a k0
      nlinarith
    have := mul_le_mul_of_nonneg_left this ε0.le
    linarith
  have gains : ∀ (lo hi d₁ d₂ x₁ x₂ a b : ℝ), 0 ≤ lo → lo ≤ 1 → 0 ≤ hi → hi ≤ 1 →
      a - x ≤ x₁ → x₂ ≤ b + x → lo * x₁ - hi * x₂ < d₁ → d₁ + d₂ ≤ lo * a - hi * b →
      d₂ + 2 * x ≤ 0 → False := by
    intro lo hi d₁ d₂ x₁ x₂ a b l0 l1 h0 h1 ha hb' hlt hsum h2
    have A := mul_le_mul_of_nonneg_left ha l0
    have B := mul_le_mul_of_nonneg_left hb' h0
    have c1 := mul_le_mul_of_nonneg_right l1 hx
    have c2 := mul_le_mul_of_nonneg_right h1 hx
    rw [mul_sub] at A
    rw [mul_add] at B
    linarith
  have g1 : stateLaw m n z (1 - w) {s' | (l - 1) * sum₁ s' P - (1 - u) * sum₂ s' Q₁ < y}
      ≤ ENNReal.ofReal (6 * W) := by
    refine gainW P Q₁ hPm (hQ1.trans hPn) le_rfl hQ1 _ fun s' h => ?_
    by_contra con
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at con
    have a := (abs_lt.1 (con.1 P le_rfl)).1
    have bb := (abs_lt.1 (con.2 Q₁ le_rfl)).2
    have el : l - 1 = (e - ε) / w₁ := by
      have : w₁ ≠ 0 := by linarith
      rw [hl, div_sub_one this]
      congr 1
      rw [hz, hw₁]
      ring
    have eu : 1 - u = (e + ε) / (1 - z₁) := by
      have : 1 - z₁ ≠ 0 := by linarith
      rw [hu, one_sub_div this]
      congr 1
      rw [hw, hz₁]
      ring
    have lo1 : l - 1 ≤ 1 := by
      rw [el, div_le_one (by linarith)]
      linarith
    have hi1 : 1 - u ≤ 1 := by linarith
    have m1 := sq w₀ z w₁ hw1 (by linarith) (by linarith)
      (by
        rw [pow_two]
        exact mul_le_mul (by linarith) (by linarith) (by linarith) v0.le)
      (e - ε) (by linarith) P
    have m2 := sq' (1 - w₀) (1 - w) (1 - z₁) (by linarith) (by linarith) (by linarith)
      (by
        have e1 : 1 - w = 1 - w₀ - ε / 2 := by rw [hw]; ring
        have e2 : 1 - z₁ = 1 - w₀ + e + ε / 2 := by rw [hz₁]; ring
        rw [e1, e2]
        have a1 := mul_le_mul_of_nonneg_left (show ε ≤ 1 - w₀ by linarith) e0
        have a2 := mul_le_mul_of_nonneg_right (show ε ≤ e from he) v1.le
        have a3 := mul_le_mul_of_nonneg_left (show ε ≤ e from he) ε0.le
        nlinarith)
      (e + ε) (by linarith) Q₁
    rw [← el] at m1
    rw [← eu] at m2
    have s1 := six w₀ hw1 P
    have s2 := six (1 - w₀) (by linarith) Q₁
    refine gains (l - 1) (1 - u) y (-2 * x) (sum₁ s' P) (sum₂ s' Q₁) (P / z) (Q₁ / (1 - w))
      (by linarith) lo1 (by linarith) hi1 (by linarith) (by linarith) h ?_ (by linarith)
    rw [hy]
    linarith
  have g2 : stateLaw m n z (1 - w) {s' | (u' - 1) * sum₂ s' P - (1 - l') * sum₁ s' Q₂ < y'}
      ≤ ENNReal.ofReal (6 * W) := by
    refine gainW Q₂ P (hQ2.trans hPm) hPn hQ2 le_rfl _ fun s' h => ?_
    by_contra con
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at con
    have a := (abs_lt.1 (con.2 P le_rfl)).1
    have bb := (abs_lt.1 (con.1 Q₂ le_rfl)).2
    have el : u' - 1 = (e - ε) / (1 - z₂) := by
      have : 1 - z₂ ≠ 0 := by linarith
      rw [hu', div_sub_one this]
      congr 1
      rw [hw, hz₂]
      ring
    have eu : 1 - l' = (e + ε) / w₂ := by
      have : w₂ ≠ 0 := by linarith
      rw [hl', one_sub_div this]
      congr 1
      rw [hz, hw₂]
      ring
    have lo1 : u' - 1 ≤ 1 := by
      rw [el, div_le_one (by linarith)]
      linarith
    have hi1 : 1 - l' ≤ 1 := by linarith
    have m1 := sq (1 - w₀) (1 - w) (1 - z₂) (by linarith) (by linarith) (by linarith)
      (by
        rw [pow_two]
        exact mul_le_mul (by linarith) (by linarith) (by linarith) v1.le)
      (e - ε) (by linarith) P
    have m2 := sq' w₀ z w₂ hw1 (by linarith) (by linarith)
      (by
        have e2 : w₂ = w₀ + e + ε / 2 := hw₂
        rw [hz, e2]
        have a1 := mul_le_mul_of_nonneg_left (show ε ≤ w₀ by linarith) e0
        have a2 := mul_le_mul_of_nonneg_right (show ε ≤ e from he) v0.le
        have a3 := mul_le_mul_of_nonneg_left (show ε ≤ e from he) ε0.le
        nlinarith)
      (e + ε) (by linarith) Q₂
    rw [← el] at m1
    rw [← eu] at m2
    have s1 := six (1 - w₀) (by linarith) P
    have s2 := six w₀ hw1 Q₂
    refine gains (u' - 1) (1 - l') y' (-2 * x) (sum₂ s' P) (sum₁ s' Q₂) (P / (1 - w)) (Q₂ / z)
      (by linarith) lo1 (by linarith) hi1 (by linarith) (by linarith) h ?_ (by linarith)
    rw [hy']
    linarith
  have s6 : (0 : ℝ) ≤ 6 * W := by positivity
  have total : Real.exp (-s) + 2 * Real.exp (22 - s) + 18 * W
      = Real.exp (-s) + 6 * W + Real.exp (22 - s) + Real.exp (22 - s) + 6 * W + 6 * W := by
    ring
  rw [total]
  have p1' := (Real.exp_pos (-s)).le
  have p2' := (Real.exp_pos (22 - s)).le
  rw [ENNReal.ofReal_add (by positivity) s6, ENNReal.ofReal_add (by positivity) s6,
    ENNReal.ofReal_add (by positivity) p2', ENNReal.ofReal_add (by positivity) p2',
    ENNReal.ofReal_add p1' s6]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (ENNReal.ofReal_le_ofReal t0) near') (ENNReal.ofReal_le_ofReal t1))
    (ENNReal.ofReal_le_ofReal t2')) g1) g2

end FiniteRangeExclusion.Tasep
