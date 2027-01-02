/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.FarExit
public import FiniteRangeExclusion.Tasep.CutEst

/-!
# The lower tail of the last passage value at the scale `T`

`weight_lower_tail_scaled`: for a box of size of order `T ^ 3` and a path which stays near one
antidiagonal around the middle, the zero-boundary value is rarely smaller than twice the distance
from the antidiagonal to the far corner, by more than a multiple of `T`.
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

/-- The exponent of a far term. -/
theorem far_exponent {T e s y0 y V : ℝ} {m n : ℕ} (hT : 16 ≤ T) (he : 1 / T ≤ e)
    (he8 : e ≤ 1 / 8) (hs : y0 = s * T) (hV : V = 2 * (m + n) - y0)
    (hbox : (m : ℝ) + n ≤ T ^ 3) {d : ℝ} (hd : d = (m : ℝ) - n)
    (hy : 4 * e * d + 11 * e ^ 2 * (m + n) + y0 + s * T ≤ y) :
    ((1 / 2 - e + 1 / T / 2) / (1 / 2 - e - 1 / T / 2)) ^ m
        * ((1 - (1 / 2 - e - 1 / T / 2)) / (1 - (1 / 2 - e + 1 / T / 2))) ^ n
        * Real.exp (-(((1 / 2 - e + 1 / T / 2) - (1 / 2 - e - 1 / T / 2)) * (V + y)))
      ≤ Real.exp (22 - s) := by
  have hT0 : 0 < T := by linarith
  set ε := 1 / T with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 / 16 := by
    rw [hε]
    exact one_div_le_one_div_of_le (by norm_num) hT
  have e0 : 0 ≤ e := ε0.le.trans he
  set a := ε / (1 - 2 * e) with ha
  set a' := ε / (1 + 2 * e) with ha'
  have p1 : 0 < 1 - 2 * e := by linarith
  have p2 : 0 < 1 + 2 * e := by linarith
  have a0 : 0 ≤ a := by positivity
  have a'0 : 0 ≤ a' := by positivity
  have a2 : a ≤ 2 * ε := by
    rw [ha, div_le_iff₀ p1]
    nlinarith
  have a'2 : a' ≤ 2 * ε := by
    rw [ha', div_le_iff₀ p2]
    nlinarith
  have a1 : a ≤ 1 / 2 := by linarith
  have a'1 : a' ≤ 1 / 2 := by linarith
  have q1 : (1 / 2 - e + ε / 2) / (1 / 2 - e - ε / 2) = (1 + a) / (1 - a) := by
    have d1 : (1 / 2 - e - ε / 2) ≠ 0 := by
      have : 0 < 1 / 2 - e - ε / 2 := by linarith
      exact this.ne'
    have d2 : 1 - a ≠ 0 := by
      have : 0 < 1 - a := by linarith
      exact this.ne'
    rw [div_eq_div_iff d1 d2, ha]
    field_simp
    ring
  have q2 : (1 - (1 / 2 - e - ε / 2)) / (1 - (1 / 2 - e + ε / 2)) = (1 + a') / (1 - a') := by
    have d1 : (1 - (1 / 2 - e + ε / 2)) ≠ 0 := by
      have : 0 < 1 - (1 / 2 - e + ε / 2) := by linarith
      exact this.ne'
    have d2 : 1 - a' ≠ 0 := by
      have : 0 < 1 - a' := by linarith
      exact this.ne'
    rw [div_eq_div_iff d1 d2, ha']
    field_simp
    ring
  have h1 : 0 < (1 + a) / (1 - a) := div_pos (by linarith) (by linarith)
  have h2 : 0 < (1 + a') / (1 - a') := div_pos (by linarith) (by linarith)
  have width : (1 / 2 - e + ε / 2) - (1 / 2 - e - ε / 2) = ε := by ring
  rw [q1, q2, width, ← Real.exp_log h1, ← Real.exp_log h2, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have l1 := mul_le_mul_of_nonneg_left (log_ratio_le a0 a1) (Nat.cast_nonneg (α := ℝ) m)
  have l2 := mul_le_mul_of_nonneg_left (log_ratio_le a'0 a'1) (Nat.cast_nonneg (α := ℝ) n)
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have cube : ∀ b : ℝ, 0 ≤ b → b ≤ 2 * ε → 8 / 3 * b ^ 3 ≤ 22 * ε ^ 3 := by
    intro b b0 b2
    have := pow_le_pow_left₀ b0 b2 3
    have e3 : (0 : ℝ) ≤ ε ^ 3 := by positivity
    rw [mul_pow] at this
    nlinarith
  have main : ∀ (k : ℕ) (f : ℝ), 0 < f → 3 / 4 ≤ f → ∀ g : ℝ, g = 2 - f →
      (k : ℝ) * (2 * (ε / f)) ≤ ε * (k : ℝ) * (2 + 2 * (1 - f) + 11 / 4 * (1 - f) ^ 2) := by
    intro k f f0 f34 g _
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have inv : 2 / f ≤ 2 + 2 * (1 - f) + 11 / 4 * (1 - f) ^ 2 := by
      rw [div_le_iff₀ f0]
      nlinarith [mul_nonneg (sq_nonneg (1 - f)) (by linarith : (0 : ℝ) ≤ f - 3 / 4)]
    have e1 : (k : ℝ) * (2 * (ε / f)) = ε * k * (2 / f) := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left inv (mul_nonneg ε0.le k0)
  have m1 := main m (1 - 2 * e) p1 (by linarith) _ rfl
  have m2 := main n (1 + 2 * e) p2 (by linarith) _ rfl
  rw [← ha] at m1
  rw [← ha'] at m2
  have c1 := mul_le_mul_of_nonneg_left (cube a a0 a2) m0
  have c2 := mul_le_mul_of_nonneg_left (cube a' a'0 a'2) n0
  have csum : ((m : ℝ) + n) * (22 * ε ^ 3) ≤ 22 := by
    refine (mul_le_mul_of_nonneg_right hbox (by positivity)).trans_eq ?_
    rw [hε]
    field_simp
  have goal : ε * (2 * (m + n) + 4 * e * d + 11 * e ^ 2 * (m + n)) - ε * (V + y) ≤ -s := by
    have : 2 * ((m : ℝ) + n) + 4 * e * d + 11 * e ^ 2 * (m + n) - (V + y) ≤ -(s * T) := by
      rw [hV]
      linarith
    have := mul_le_mul_of_nonneg_left this ε0.le
    have es : ε * -(s * T) = -s := by
      rw [hε]
      field_simp
    linarith
  have collect : ε * (m : ℝ) * (2 + 2 * (1 - (1 - 2 * e)) + 11 / 4 * (1 - (1 - 2 * e)) ^ 2)
      + ε * (n : ℝ) * (2 + 2 * (1 - (1 + 2 * e)) + 11 / 4 * (1 - (1 + 2 * e)) ^ 2)
      = ε * (2 * (m + n) + 4 * e * d + 11 * e ^ 2 * (m + n)) := by
    rw [hd]
    ring
  have t1 : (m : ℝ) * Real.log ((1 + a) / (1 - a)) + n * Real.log ((1 + a') / (1 - a'))
      ≤ ε * (2 * (m + n) + 4 * e * d + 11 * e ^ 2 * (m + n)) + 22 := by
    rw [mul_add] at l1 l2
    rw [add_mul] at csum
    linarith
  linarith

/-- **Lower tail at the scale `T`.** -/
theorem weight_lower_tail_scaled {b : ℕ → ℕ} (hb : Antitone b) (hbn : ∀ i, b i ≤ n)
    {T e s x θ C : ℝ} {P Q : ℕ} (hT : 16 ≤ T) (hs : 0 ≤ s) (he : 1 / T ≤ e) (he8 : e ≤ 1 / 8)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 8) (hx : 0 ≤ x) (hC : 0 ≤ C)
    (hbox : (m : ℝ) + n ≤ T ^ 3) (hQP : Q ≤ P) (hPm : P ≤ m) (hPn : P ≤ n)
    (near : ∀ i j, i ≤ m → j ≤ n → OnPath b i j → i < P → j < P → (i : ℝ) + j ≤ C)
    (farI : ∀ i j, i ≤ m → j ≤ n → OnPath b i j → P ≤ i → j ≤ Q)
    (farJ : ∀ i j, i ≤ m → j ≤ n → OnPath b i j → P ≤ j → i ≤ Q)
    (gain : 4 * e * |(m : ℝ) - n| + 11 * e ^ 2 * (m + n) + 2 * (s * T)
      ≤ 4 * e * ((P : ℝ) - Q) - 4 * (1 / T) * (P + Q) - 2 * x) :
    weightLaw m n {ω | lppB b (fun _ _ => 0) (wext ω) m n
        < 2 * ((m : ℝ) + n) - s * T - (2 * (1 + 2 * (1 / T)) * C + 2 * x)}
      ≤ ENNReal.ofReal (Real.exp (-s) + 2 * Real.exp (22 - s)
          + 18 * Real.exp (-(θ * x) / 2 + 16 * P * θ ^ 2)) := by
  have hT0 : 0 < T := by linarith
  set ε := 1 / T with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 / 16 := by
    rw [hε]
    exact one_div_le_one_div_of_le (by norm_num) hT
  have e0 : 0 ≤ e := ε0.le.trans he
  set z : ℝ := 1 / 2 - ε / 2 with hz
  set w : ℝ := 1 / 2 + ε / 2 with hw
  set w₁ : ℝ := 1 / 2 - e + ε / 2 with hw₁
  set z₁ : ℝ := 1 / 2 - e - ε / 2 with hz₁
  set w₂ : ℝ := 1 / 2 + e + ε / 2 with hw₂
  set z₂ : ℝ := 1 / 2 + e - ε / 2 with hz₂
  set l : ℝ := z / w₁ with hl
  set u : ℝ := (1 - w) / (1 - z₁) with hu
  set l' : ℝ := z / w₂ with hl'
  set u' : ℝ := (1 - w) / (1 - z₂) with hu'
  have z0 : 7 / 16 ≤ z := by linarith
  have w10 : 5 / 16 ≤ w₁ := by linarith
  have w20 : 1 / 2 ≤ w₂ := by linarith
  have oneu : 1 - w = z := by rw [hw, hz]; ring
  have p1 : 1 / 2 ≤ 1 - z₁ := by linarith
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
  set c : ℝ := 2 * (1 + 2 * ε) * C + 2 * x with hc
  set y : ℝ := 4 * e * ((P : ℝ) - Q) - 4 * ε * (P + Q) - 2 * x with hy
  set V : ℝ := 2 * ((m : ℝ) + n) - s * T with hV
  have c0 : 0 ≤ c := by
    have : 0 ≤ (1 + 2 * ε) * C := mul_nonneg (by linarith) hC
    rw [hc]
    linarith
  have main := weight_lower_tail_far (m := m) (n := n) (w := w) (z := z) (by linarith)
    (by linarith) (by linarith) hb hbn (l := l) (u := u) (l' := l') (u' := u') (c := c)
    (V := V) (y := y) (y' := y) (iu := P) (ju := Q) (iv := Q) (jv := P) c0 hl1 hu0 hu1 hl'0
    hl'1 hu'1 farI farJ (w₁ := w₁) (z₁ := z₁) (w₂ := w₂) (z₂ := z₂) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r1 r2 r1' r2'
  refine main.trans ?_
  have rz : 1 / 4 ≤ z := by linarith
  have rw' : 1 / 4 ≤ 1 - w := by linarith
  set W := Real.exp (-(θ * x) / 2 + 16 * P * θ ^ 2) with hW
  have W0 : 0 ≤ W := (Real.exp_pos _).le
  -- the first term
  have t0 : (z / w) ^ m * ((1 - w) / (1 - z)) ^ n * Real.exp ((w - z) * V)
      ≤ Real.exp (-s) := by
    have ez : 1 - z = w := by rw [hw, hz]; ring
    rw [oneu, ez, ← pow_add]
    have q : z / w = (1 - ε) / (1 + ε) := by
      rw [div_eq_div_iff (by linarith) (by linarith), hz, hw]
      ring
    have le : z / w ≤ Real.exp (-(2 * ε)) := by
      rw [q, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by linarith) (Real.exp_pos _),
        one_mul]
      have a : Real.exp (2 * ε) ≤ (1 + ε) / (1 - ε) := by
        have p : 0 < (1 + ε) / (1 - ε) := div_pos (by linarith) (by linarith)
        rw [← Real.exp_log p]
        refine Real.exp_le_exp.2 ?_
        rw [Real.log_div (by linarith) (by linarith)]
        have := Real.sum_range_le_log_div ε0.le (by linarith : ε < 1) 1
        rw [Finset.sum_range_one, Real.log_div (by linarith) (by linarith)] at this
        simp only [Nat.cast_zero, mul_zero, zero_add, pow_one, div_one] at this
        linarith
      have := mul_le_mul_of_nonneg_left a (by linarith : (0 : ℝ) ≤ 1 - ε)
      rwa [mul_div_cancel₀ _ (by linarith : 1 - ε ≠ 0)] at this
    have pw := pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith) : 0 ≤ z / w) le (m + n)
    refine (mul_le_mul_of_nonneg_right pw (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    have wz : w - z = ε := by rw [hw, hz]; ring
    have es : ε * (s * T) = s := by
      rw [hε]
      field_simp
    rw [wz, hV, Nat.cast_add]
    linear_combination -es
  have dm : (m : ℝ) - n ≤ |(m : ℝ) - n| := le_abs_self _
  have dm' : (n : ℝ) - m ≤ |(m : ℝ) - n| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  have hy1 : 4 * e * ((m : ℝ) - n) + 11 * e ^ 2 * (m + n) + s * T + s * T ≤ y := by
    have := mul_le_mul_of_nonneg_left dm (by linarith : (0 : ℝ) ≤ 4 * e)
    linarith
  have hy2 : 4 * e * ((n : ℝ) - m) + 11 * e ^ 2 * (n + m) + s * T + s * T ≤ y := by
    have := mul_le_mul_of_nonneg_left dm' (by linarith : (0 : ℝ) ≤ 4 * e)
    rw [add_comm (n : ℝ) m]
    linarith
  have t1 := far_exponent (m := m) (n := n) (T := T) (e := e) (s := s) (y0 := s * T) (y := y)
    (V := V) hT (hε ▸ he) he8 rfl hV hbox rfl hy1
  -- the second far term is the first one with the two sides exchanged
  have t2 := far_exponent (m := n) (n := m) (T := T) (e := e) (s := s) (y0 := s * T) (y := y)
    (V := V) hT (hε ▸ he) he8 rfl (by rw [hV, add_comm (m : ℝ)]) (by rwa [add_comm]) rfl hy2
  rw [← hε] at t1 t2
  rw [← hw₁, ← hz₁] at t1 t2
  have t2' : (w₂ / z₂) ^ m * ((1 - z₂) / (1 - w₂)) ^ n * Real.exp (-((w₂ - z₂) * (V + y)))
      ≤ Real.exp (22 - s) := by
    have a : w₂ / z₂ = (1 - z₁) / (1 - w₁) := by
      have e1 : 1 - z₁ = w₂ := by rw [hz₁, hw₂]; ring
      have e2 : 1 - w₁ = z₂ := by rw [hw₁, hz₂]; ring
      rw [e1, e2]
    have b' : (1 - z₂) / (1 - w₂) = w₁ / z₁ := by
      have e1 : 1 - z₂ = w₁ := by rw [hz₂, hw₁]; ring
      have e2 : 1 - w₂ = z₁ := by rw [hw₂, hz₁]; ring
      rw [e1, e2]
    have d' : w₂ - z₂ = w₁ - z₁ := by rw [hw₂, hz₂, hw₁, hz₁]; ring
    rw [a, b', d', mul_comm (((1 - z₁) / (1 - w₁)) ^ m)]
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
    have k : ∀ i : ℕ, (i : ℝ) / z ≤ 2 * (1 + 2 * ε) * i := by
      intro i
      rw [div_le_iff₀ (by linarith)]
      have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have : 1 ≤ 2 * (1 + 2 * ε) * z := by
        rw [hz]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this i0]
    have ki := k i
    have kj := k j
    have tot := mul_le_mul_of_nonneg_left ij (by linarith : (0 : ℝ) ≤ 2 * (1 + 2 * ε))
    rw [oneu] at bb
    rw [sval_eq_sums, hc] at h
    linarith
  have gainW : ∀ (k₁ k₂ : ℕ), k₁ ≤ m → k₂ ≤ n → k₁ ≤ P → k₂ ≤ P →
      ∀ S : Set (LState m n),
      (S ⊆ {s' | (∃ l ≤ k₁, x ≤ |sum₁ s' l - l / z|) ∨ ∃ l ≤ k₂, x ≤ |sum₂ s' l - l / (1 - w)|}) →
      stateLaw m n z (1 - w) S ≤ ENNReal.ofReal (6 * W) := fun k₁ k₂ h1 h2 h3 h4 S hS =>
    (measure_mono hS).trans (state_walk_dev rz rw' hθ hθ1 h1 h2 h3 h4)
  have g1 : stateLaw m n z (1 - w) {s' | (l - 1) * sum₁ s' P - (1 - u) * sum₂ s' Q < y}
      ≤ ENNReal.ofReal (6 * W) := by
    refine gainW P Q hPm (hQP.trans hPn) le_rfl hQP _ fun s' h => ?_
    by_contra con
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at con
    have a := (abs_lt.1 (con.1 P le_rfl)).1
    have bb := (abs_lt.1 (con.2 Q le_rfl)).2
    have l0 : 0 ≤ l - 1 := by linarith
    have u0 : 0 ≤ 1 - u := by linarith
    have l2 : l - 1 ≤ 1 := by
      have : l ≤ 2 := by
        rw [hl, div_le_iff₀ (by linarith)]
        linarith
      linarith
    have u2 : 1 - u ≤ 1 := by linarith
    have A1 := mul_le_mul_of_nonneg_left (show (P : ℝ) / z - x ≤ sum₁ s' P by linarith) l0
    have B1 := mul_le_mul_of_nonneg_left (show sum₂ s' Q ≤ Q / (1 - w) + x by linarith) u0
    have mean1 : 4 * (e - ε) * P ≤ (l - 1) * (P / z) := by
      have q : (l - 1) * (P / z) = (e - ε) / (w₁ * z) * P := by
        have w1 : w₁ ≠ 0 := by linarith
        have z1 : z ≠ 0 := by linarith
        rw [hl]
        field_simp
        rw [hz, hw₁]
        ring
      rw [q]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg P)
      rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]
      have : w₁ * z ≤ 1 / 4 := by
        have a1 : w₁ ≤ 1 / 2 := by linarith
        have a2 : z ≤ 1 / 2 := by linarith
        have := mul_le_mul a1 a2 (by linarith) (by norm_num)
        linarith
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 4 * (e - ε))
      linarith
    have mean2 : (1 - u) * (Q / (1 - w)) ≤ 4 * (e + ε) * Q := by
      have q : (1 - u) * (Q / (1 - w)) = (e + ε) / ((1 - z₁) * z) * Q := by
        have w1 : 1 - z₁ ≠ 0 := by linarith
        have z1 : z ≠ 0 := by linarith
        rw [hu, oneu]
        field_simp
        rw [hz, hz₁]
        ring
      rw [q]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg Q)
      rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
      have : 1 / 4 ≤ (1 - z₁) * z := by
        rw [hz₁, hz]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ e - ε / 2) (by linarith : (0 : ℝ) ≤ 1 - ε)]
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 4 * (e + ε))
      linarith
    have x1 := mul_le_mul_of_nonneg_right l2 hx
    have x2 := mul_le_mul_of_nonneg_right u2 hx
    rw [mul_sub] at A1
    rw [mul_add] at B1
    have hh : (l - 1) * sum₁ s' P - (1 - u) * sum₂ s' Q < y := h
    rw [hy] at hh
    linarith
  have g2 : stateLaw m n z (1 - w) {s' | (u' - 1) * sum₂ s' P - (1 - l') * sum₁ s' Q < y}
      ≤ ENNReal.ofReal (6 * W) := by
    refine gainW Q P (hQP.trans hPm) hPn hQP le_rfl _ fun s' h => ?_
    by_contra con
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at con
    have a := (abs_lt.1 (con.2 P le_rfl)).1
    have bb := (abs_lt.1 (con.1 Q le_rfl)).2
    have l0 : 0 ≤ u' - 1 := by linarith
    have u0 : 0 ≤ 1 - l' := by linarith
    have l2 : u' - 1 ≤ 1 := by
      have : u' ≤ 2 := by
        rw [hu', div_le_iff₀ (by linarith), oneu]
        linarith
      linarith
    have u2 : 1 - l' ≤ 1 := by linarith
    have A1 := mul_le_mul_of_nonneg_left (show (P : ℝ) / (1 - w) - x ≤ sum₂ s' P by linarith) l0
    have B1 := mul_le_mul_of_nonneg_left (show sum₁ s' Q ≤ Q / z + x by linarith) u0
    have e1 : 1 - z₂ = w₁ := by rw [hz₂, hw₁]; ring
    have e2 : w₂ = 1 - z₁ := by rw [hz₁, hw₂]; ring
    have mean1 : 4 * (e - ε) * P ≤ (u' - 1) * (P / (1 - w)) := by
      have q : (u' - 1) * (P / (1 - w)) = (e - ε) / (w₁ * z) * P := by
        have w1 : w₁ ≠ 0 := by linarith
        have z1 : z ≠ 0 := by linarith
        rw [hu', oneu, e1]
        field_simp
        rw [hz, hw₁]
        ring
      rw [q]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg P)
      rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]
      have : w₁ * z ≤ 1 / 4 := by
        have a1 : w₁ ≤ 1 / 2 := by linarith
        have a2 : z ≤ 1 / 2 := by linarith
        have := mul_le_mul a1 a2 (by linarith) (by norm_num)
        linarith
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 4 * (e - ε))
      linarith
    have mean2 : (1 - l') * (Q / z) ≤ 4 * (e + ε) * Q := by
      have q : (1 - l') * (Q / z) = (e + ε) / ((1 - z₁) * z) * Q := by
        have w1 : 1 - z₁ ≠ 0 := by linarith
        have z1 : z ≠ 0 := by linarith
        rw [hl', e2]
        field_simp
        rw [hz, hz₁]
        ring
      rw [q]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg Q)
      rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
      have : 1 / 4 ≤ (1 - z₁) * z := by
        rw [hz₁, hz]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ e - ε / 2) (by linarith : (0 : ℝ) ≤ 1 - ε)]
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 4 * (e + ε))
      linarith
    have x1 := mul_le_mul_of_nonneg_right l2 hx
    have x2 := mul_le_mul_of_nonneg_right u2 hx
    rw [mul_sub] at A1
    rw [mul_add] at B1
    have hh : (u' - 1) * sum₂ s' P - (1 - l') * sum₁ s' Q < y := h
    rw [hy] at hh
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
