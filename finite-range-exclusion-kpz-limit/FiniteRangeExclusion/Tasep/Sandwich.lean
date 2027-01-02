/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.CutOff
public import Mathlib.Analysis.Complex.Exponential

/-!
# One-point tails of the last passage value from any down-right path

The last passage value with zero boundary values is compared with the value with independent
exponential boundary increments along the same path, whose exponential moments are products. So
both tails are bounded by the fluctuations of the boundary increments along the path
(`weight_upper_tail`, `weight_lower_tail`), for every path.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Tasep

variable {m n : ℕ}

/-- The second exponential moment identity: the boundary is heavier. -/
theorem lintegral_exp_neg_lppValue {w z : ℝ} (hz : 0 < z) (hzw : z < w) (hw : w < 1)
    {b : ℕ → ℕ} (hb : Antitone b) (hbn : ∀ i, b i ≤ n) :
    ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (Real.exp (-(w - z) * lppValue b s ω m n))
        ∂stateLaw m n z (1 - w) ∂weightLaw m n
      = ENNReal.ofReal ((z / w) ^ m * ((1 - w) / (1 - z)) ^ n) := by
  have hw0 : 0 < w := hz.trans hzw
  have hz1 : 0 < 1 - z := by linarith
  have hw1 : 0 < 1 - w := by linarith
  have e1 : IsProbabilityMeasure (expMeasure w) := isProbabilityMeasure_expMeasure hw0
  have e2 : IsProbabilityMeasure (expMeasure z) := isProbabilityMeasure_expMeasure hz
  have e3 : IsProbabilityMeasure (expMeasure (1 - z)) := isProbabilityMeasure_expMeasure hz1
  have e4 : IsProbabilityMeasure (expMeasure (1 - w)) := isProbabilityMeasure_expMeasure hw1
  have e5 : IsProbabilityMeasure (weightLaw m n) := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    unfold weightLaw; infer_instance
  set L := regionCells m n b with hL
  set G : LState m n → ℝ≥0∞ :=
    fun s => ENNReal.ofReal (Real.exp (-(w - z) * ∑ k, s.1 k)) with hG
  have hGm : Measurable G := by fun_prop
  have hjm : Measurable fun q : LWeights m n × LState m n => G (runCells L q.2 q.1) :=
    hGm.comp ((measurable_runCells L).comp (measurable_snd.prodMk measurable_fst))
  set K : ℝ≥0∞ := ENNReal.ofReal ((1 - w) / (1 - z)) ^ n with hK
  have tilt : ∀ ω, ∫⁻ s, ENNReal.ofReal (Real.exp (-(w - z) * lppValue b s ω m n))
      ∂stateLaw m n z (1 - w) = K * ∫⁻ s, G (runCells L s ω) ∂stateLaw m n z (1 - z) := by
    intro ω
    have hr : Measurable fun s : LState m n => G (runCells L s ω) :=
      hjm.comp (f := fun s : LState m n => (ω, s)) (measurable_const.prodMk measurable_id)
    have hp : ∀ s : LState m n,
        ENNReal.ofReal (Real.exp (-(w - z) * lppValue b s ω m n))
          = ENNReal.ofReal (Real.exp (-(w - z) * ∑ t, s.2 t)) * G (runCells L s ω) := by
      intro s
      rw [hG, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add,
        lppValue_eq_sum hb hbn, add_comm (∑ t, s.2 t)]
    simp only [hp]
    have hd : Measurable fun y : Fin n → ℝ =>
        ENNReal.ofReal (Real.exp (-(w - z) * ∑ t, y t)) := by fun_prop
    have hwz : 1 - w - -(w - z) = 1 - z := by ring
    have hT := withDensity_exp_pi (k := n) (t := -(w - z)) hw1 (by linarith)
    rw [hwz] at hT
    have hm : Measurable fun s : LState m n =>
        ENNReal.ofReal (Real.exp (-(w - z) * ∑ t, s.2 t)) * G (runCells L s ω) :=
      (hd.comp measurable_snd).mul hr
    unfold stateLaw
    rw [lintegral_prod_symm _ hm.aemeasurable, lintegral_prod_symm _ hr.aemeasurable]
    have hI : Measurable fun y : Fin n → ℝ => ∫⁻ x, G (runCells L (x, y) ω)
        ∂Measure.pi fun _ : Fin m => expMeasure z := hr.lintegral_prod_left'
    have a : ∀ y : Fin n → ℝ, ∫⁻ x, ENNReal.ofReal (Real.exp (-(w - z) * ∑ t, y t))
        * G (runCells L (x, y) ω) ∂Measure.pi (fun _ : Fin m => expMeasure z)
        = ENNReal.ofReal (Real.exp (-(w - z) * ∑ t, y t))
          * ∫⁻ x, G (runCells L (x, y) ω)
              ∂Measure.pi fun _ : Fin m => expMeasure z := fun y =>
      lintegral_const_mul _ (hr.comp measurable_prodMk_right)
    simp only [a]
    have := lintegral_withDensity_eq_lintegral_mul
      (Measure.pi fun _ : Fin n => expMeasure (1 - w)) hd hI
    simp only [Pi.mul_apply] at this
    rw [← this, hT, lintegral_smul_measure, smul_eq_mul]
  simp only [tilt]
  have hzz : IsProbabilityMeasure (stateLaw m n z (1 - z)) := by unfold stateLaw; infer_instance
  rw [lintegral_const_mul _ (hjm.lintegral_prod_right' (ν := stateLaw m n z (1 - z))),
    lintegral_runCells hz hz1 (by ring) (nodup_regionCells b) hGm]
  have hfst : ∫⁻ s, G s ∂stateLaw m n z (1 - z) = ENNReal.ofReal (z / w) ^ m := by
    have hd : Measurable fun x : Fin m → ℝ =>
        ENNReal.ofReal (Real.exp (-(w - z) * ∑ k, x k)) := by fun_prop
    have hwz : z - -(w - z) = w := by ring
    have hT := withDensity_exp_pi (k := m) (t := -(w - z)) hz (by linarith)
    rw [hwz] at hT
    have hm : Measurable fun s : LState m n => G s := hGm
    unfold stateLaw
    rw [lintegral_prod _ hm.aemeasurable]
    simp only [hG, lintegral_const, measure_univ, mul_one]
    have := lintegral_withDensity_eq_lintegral_mul
      (Measure.pi fun _ : Fin m => expMeasure z) hd (measurable_const (a := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one] at this
    have e6 : IsProbabilityMeasure (expMeasure w) := e1
    rw [← this, hT, lintegral_smul_measure, smul_eq_mul, lintegral_one, measure_univ, mul_one]
  rw [hfst, hK, ← ENNReal.ofReal_pow (div_nonneg hw1.le hz1.le),
    ← ENNReal.ofReal_pow (div_nonneg hz.le hw0.le),
    ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hw1.le hz1.le) _), mul_comm]

/-- The boundary value at the vertex `(i, j)` from the increments `s`. -/
noncomputable def sval (s : LState m n) (i j : ℕ) : ℝ :=
  ∑ t ∈ range i, extZero s.1 t + ∑ t ∈ range j, extZero s.2 t

theorem measurable_extZero {k : ℕ} (t : ℕ) : Measurable fun f : Fin k → ℝ => extZero f t := by
  unfold extZero
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

theorem measurable_sval (i j : ℕ) : Measurable fun s : LState m n => sval s i j := by
  unfold sval
  exact (Finset.measurable_sum _ fun t _ => (measurable_extZero t).comp measurable_fst).add
    (Finset.measurable_sum _ fun t _ => (measurable_extZero t).comp measurable_snd)

theorem lppValue_eq_lppB (b : ℕ → ℕ) (s : LState m n) (ω : LWeights m n) (i j : ℕ) :
    lppValue b s ω i j = lppB b (sval s) (wext ω) i j := by
  unfold lppValue
  rw [lpp_eq_lppB]
  rfl

/-- Boundary values at least `c` on the path raise the value by at least `c`. -/
theorem add_le_lppB {b : ℕ → ℕ} (hb : Antitone b) {β ω : ℕ → ℕ → ℝ} {c : ℝ} {i₀ j₀ : ℕ}
    (h : ∀ i j, i ≤ i₀ → j ≤ j₀ → OnPath b i j → c ≤ β i j) (hij : b i₀ ≤ j₀) :
    lppB b (fun _ _ => 0) ω i₀ j₀ + c ≤ lppB b β ω i₀ j₀ := by
  set β' : ℕ → ℕ → ℝ := fun i j => if i ≤ i₀ ∧ j ≤ j₀ then β i j else c with hβ'
  have e : lppB b β ω i₀ j₀ = lppB b β' ω i₀ j₀ :=
    lppB_congr b (fun i j hi hj => by rw [hβ']; exact (if_pos ⟨hi, hj⟩).symm)
      (fun _ _ _ _ => rfl) i₀ j₀ le_rfl le_rfl
  rw [e, ← lppB_add_const]
  refine lppB_mono hb (fun i j hp => ?_) hij
  rw [zero_add]
  simp only [hβ']
  split_ifs with hc
  exacts [h i j hc.1 hc.2 hp, le_rfl]

/-- Boundary values at most `c` on the path raise the value by at most `c`. -/
theorem lppB_le_add {b : ℕ → ℕ} (hb : Antitone b) {β ω : ℕ → ℕ → ℝ} {c : ℝ} {i₀ j₀ : ℕ}
    (h : ∀ i j, i ≤ i₀ → j ≤ j₀ → OnPath b i j → β i j ≤ c) (hij : b i₀ ≤ j₀) :
    lppB b β ω i₀ j₀ ≤ lppB b (fun _ _ => 0) ω i₀ j₀ + c := by
  set β' : ℕ → ℕ → ℝ := fun i j => if i ≤ i₀ ∧ j ≤ j₀ then β i j else c with hβ'
  have e : lppB b β ω i₀ j₀ = lppB b β' ω i₀ j₀ :=
    lppB_congr b (fun i j hi hj => by rw [hβ']; exact (if_pos ⟨hi, hj⟩).symm)
      (fun _ _ _ _ => rfl) i₀ j₀ le_rfl le_rfl
  rw [e, ← lppB_add_const]
  refine lppB_mono hb (fun i j hp => ?_) hij
  rw [zero_add]
  simp only [hβ']
  split_ifs with hc
  exacts [h i j hc.1 hc.2 hp, le_rfl]

/-- **Upper tail** of the value with zero boundary values. -/
theorem weight_upper_tail {w z : ℝ} (hz : 0 < z) (hzw : z < w) (hw : w < 1)
    {b : ℕ → ℕ} (hb : Antitone b) (hbn : ∀ i, b i ≤ n) (V c : ℝ) :
    weightLaw m n {ω | V < lppB b (fun _ _ => 0) (wext ω) m n}
      ≤ ENNReal.ofReal ((w / z) ^ m * ((1 - z) / (1 - w)) ^ n
          * Real.exp (-((w - z) * (V + c))))
        + stateLaw m n w (1 - z)
          {s | ∃ i j, i ≤ m ∧ j ≤ n ∧ OnPath b i j ∧ sval s i j < c} := by
  have hw0 : 0 < w := hz.trans hzw
  have hz1 : 0 < 1 - z := by linarith
  have hw1 : 0 < 1 - w := by linarith
  have e1 : IsProbabilityMeasure (expMeasure w) := isProbabilityMeasure_expMeasure hw0
  have e3 : IsProbabilityMeasure (expMeasure (1 - z)) := isProbabilityMeasure_expMeasure hz1
  have e5 : IsProbabilityMeasure (weightLaw m n) := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    unfold weightLaw; infer_instance
  have e6 : IsProbabilityMeasure (stateLaw m n w (1 - z)) := by unfold stateLaw; infer_instance
  set bad : Set (LState m n) :=
    {s | ∃ i j, i ≤ m ∧ j ≤ n ∧ OnPath b i j ∧ sval s i j < c} with hbad
  set A : Set (LWeights m n) := {ω | V < lppB b (fun _ _ => 0) (wext ω) m n} with hA
  set F : LWeights m n × LState m n → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp ((w - z) * lppValue b p.2 p.1 m n)) with hF
  have Fm : Measurable F :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_lppValue b m n).const_mul _))
  set E : Set (LWeights m n × LState m n) :=
    {p | ENNReal.ofReal (Real.exp ((w - z) * (V + c))) ≤ F p} with hE
  have sub : A ×ˢ (Set.univ : Set (LState m n)) ⊆ E ∪ (Set.univ ×ˢ bad) := by
    rintro ⟨ω, s⟩ ⟨h1, -⟩
    by_cases hs : s ∈ bad
    · exact Or.inr ⟨Set.mem_univ _, hs⟩
    refine Or.inl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left ?_ (by linarith))))
    have good : ∀ i j, i ≤ m → j ≤ n → OnPath b i j → c ≤ sval s i j := by
      intro i j hi hj hp
      exact not_lt.1 fun h => hs ⟨i, j, hi, hj, hp, h⟩
    change V + c ≤ lppValue b s ω m n
    rw [lppValue_eq_lppB]
    have := add_le_lppB hb (ω := wext ω) good (hbn m)
    have h1' : V < lppB b (fun _ _ => 0) (wext ω) m n := h1
    linarith
  have le : weightLaw m n A
      ≤ ((weightLaw m n).prod (stateLaw m n w (1 - z))) E
        + stateLaw m n w (1 - z) bad := by
    have h := (measure_mono sub).trans (measure_union_le
      (μ := (weightLaw m n).prod (stateLaw m n w (1 - z))) _ _)
    rwa [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, measure_univ,
      one_mul] at h
  refine le.trans (add_le_add ?_ le_rfl)
  set a : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((w - z) * (V + c))) with ha
  have a0 : a ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have atop : a ≠ ∞ := ENNReal.ofReal_ne_top
  have mk := mul_meas_ge_le_lintegral
    (μ := (weightLaw m n).prod (stateLaw m n w (1 - z))) Fm a
  rw [lintegral_prod _ Fm.aemeasurable, lintegral_exp_lppValue hz hzw hw hb hbn] at mk
  have e : ENNReal.ofReal ((w / z) ^ m * ((1 - z) / (1 - w)) ^ n
        * Real.exp (-((w - z) * (V + c))))
      = ENNReal.ofReal ((w / z) ^ m * ((1 - z) / (1 - w)) ^ n) / a := by
    rw [ha, Real.exp_neg, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  rw [e, ENNReal.le_div_iff_mul_le (Or.inl a0) (Or.inl atop), mul_comm]
  exact mk

/-- **Lower tail** of the value with zero boundary values. -/
theorem weight_lower_tail {w z : ℝ} (hz : 0 < z) (hzw : z < w) (hw : w < 1)
    {b : ℕ → ℕ} (hb : Antitone b) (hbn : ∀ i, b i ≤ n) (V c : ℝ) :
    weightLaw m n {ω | lppB b (fun _ _ => 0) (wext ω) m n < V}
      ≤ ENNReal.ofReal ((z / w) ^ m * ((1 - w) / (1 - z)) ^ n
          * Real.exp ((w - z) * (V + c)))
        + stateLaw m n z (1 - w)
          {s | ∃ i j, i ≤ m ∧ j ≤ n ∧ OnPath b i j ∧ c < sval s i j} := by
  have hw0 : 0 < w := hz.trans hzw
  have hz1 : 0 < 1 - z := by linarith
  have hw1 : 0 < 1 - w := by linarith
  have e1 : IsProbabilityMeasure (expMeasure z) := isProbabilityMeasure_expMeasure hz
  have e3 : IsProbabilityMeasure (expMeasure (1 - w)) := isProbabilityMeasure_expMeasure hw1
  have e5 : IsProbabilityMeasure (weightLaw m n) := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    unfold weightLaw; infer_instance
  have e6 : IsProbabilityMeasure (stateLaw m n z (1 - w)) := by unfold stateLaw; infer_instance
  set bad : Set (LState m n) :=
    {s | ∃ i j, i ≤ m ∧ j ≤ n ∧ OnPath b i j ∧ c < sval s i j} with hbad
  set A : Set (LWeights m n) := {ω | lppB b (fun _ _ => 0) (wext ω) m n < V} with hA
  set F : LWeights m n × LState m n → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (-(w - z) * lppValue b p.2 p.1 m n)) with hF
  have Fm : Measurable F :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_lppValue b m n).const_mul _))
  set E : Set (LWeights m n × LState m n) :=
    {p | ENNReal.ofReal (Real.exp (-(w - z) * (V + c))) ≤ F p} with hE
  have sub : A ×ˢ (Set.univ : Set (LState m n)) ⊆ E ∪ (Set.univ ×ˢ bad) := by
    rintro ⟨ω, s⟩ ⟨h1, -⟩
    by_cases hs : s ∈ bad
    · exact Or.inr ⟨Set.mem_univ _, hs⟩
    refine Or.inl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonpos_left ?_ (by linarith))))
    have good : ∀ i j, i ≤ m → j ≤ n → OnPath b i j → sval s i j ≤ c := by
      intro i j hi hj hp
      exact not_lt.1 fun h => hs ⟨i, j, hi, hj, hp, h⟩
    change lppValue b s ω m n ≤ V + c
    rw [lppValue_eq_lppB]
    have := lppB_le_add hb (ω := wext ω) good (hbn m)
    have h1' : lppB b (fun _ _ => 0) (wext ω) m n < V := h1
    linarith
  have le : weightLaw m n A
      ≤ ((weightLaw m n).prod (stateLaw m n z (1 - w))) E
        + stateLaw m n z (1 - w) bad := by
    have h := (measure_mono sub).trans (measure_union_le
      (μ := (weightLaw m n).prod (stateLaw m n z (1 - w))) _ _)
    rwa [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, measure_univ,
      one_mul] at h
  refine le.trans (add_le_add ?_ le_rfl)
  set a : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(w - z) * (V + c))) with ha
  have a0 : a ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have atop : a ≠ ∞ := ENNReal.ofReal_ne_top
  have mk := mul_meas_ge_le_lintegral
    (μ := (weightLaw m n).prod (stateLaw m n z (1 - w))) Fm a
  rw [lintegral_prod _ Fm.aemeasurable, lintegral_exp_neg_lppValue hz hzw hw hb hbn] at mk
  have e : ENNReal.ofReal ((z / w) ^ m * ((1 - w) / (1 - z)) ^ n
        * Real.exp ((w - z) * (V + c)))
      = ENNReal.ofReal ((z / w) ^ m * ((1 - w) / (1 - z)) ^ n) / a := by
    rw [ha, neg_mul, Real.exp_neg, ← ENNReal.ofReal_div_of_pos (inv_pos.2 (Real.exp_pos _)),
      div_inv_eq_mul]
  rw [e, ENNReal.le_div_iff_mul_le (Or.inl a0) (Or.inl atop), mul_comm]
  exact mk

/-! ## The boundary increments along the path -/

set_option maxHeartbeats 1600000 in
/-- The sum of the first `k` of `n` exponentials of rate `r` deviates by `x` from `k / r` for
some `k ≤ n` only rarely. -/
theorem walk_dev {r θ x : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) (hθr : θ ≤ r / 2) (k : ℕ) :
    (Measure.pi fun _ : Fin k => expMeasure r)
        {s | ∃ l ≤ k, x ≤ |∑ t ∈ range l, extZero s t - l / r|}
      ≤ ENNReal.ofReal (3 * Real.exp (-(θ * x) / 2 + k * θ ^ 2 / r ^ 2)) := by
  have hP := isProbabilityMeasure_expMeasure hr
  set μ := Measure.pi fun _ : Fin k => expMeasure r with hμ
  have hθlt : θ < r := by linarith
  have hrθ : 0 < r - θ := by linarith
  set M := Real.exp (θ * (1 / r)) * (r / (r + θ)) with hM
  have M1 : 1 ≤ M := by
    have e : r / (r + θ) = (1 + θ / r)⁻¹ := by field_simp
    rw [hM, e, ← div_eq_mul_inv, one_le_div (by positivity), mul_one_div, add_comm]
    exact Real.add_one_le_exp _
  have Mle : M ≤ Real.exp (θ ^ 2 / r ^ 2) := by
    have h1 : r / (r + θ) ≤ Real.exp (-(θ / r) + θ ^ 2 / r ^ 2) := by
      have u0 : 0 ≤ θ / r := div_nonneg hθ hr.le
      have e : r / (r + θ) = (1 + θ / r)⁻¹ := by field_simp
      have e2 : θ ^ 2 / r ^ 2 = (θ / r) ^ 2 := by rw [div_pow]
      rw [e, e2]
      refine (inv_le_iff_one_le_mul₀ (by positivity)).2 ?_
      set u := θ / r with hu
      have u1 : u ≤ 1 / 2 := by
        rw [hu, div_le_iff₀ hr]
        linarith
      have a : 1 + (-u + u ^ 2) ≤ Real.exp (-u + u ^ 2) := by
        rw [add_comm]
        exact Real.add_one_le_exp _
      have b : 1 ≤ (1 + (-u + u ^ 2)) * (1 + u) := by
        nlinarith [pow_nonneg u0 3]
      exact b.trans (mul_le_mul_of_nonneg_right a (by positivity))
    rw [hM]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have Mpow : M ^ k ≤ Real.exp (k * θ ^ 2 / r ^ 2) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans M1) Mle k).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_div_assoc]
  -- the lower deviations
  have low : ∀ y : ℝ, μ {s | ∃ l ≤ k, y ≤ ∑ t ∈ range l, (1 / r - extZero s t)}
      ≤ ENNReal.ofReal (Real.exp (-(θ * y) + k * θ ^ 2 / r ^ 2)) := by
    intro y
    refine (maximal_exp_sum hr hθ M1 k y).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.exp_add, neg_mul]
    exact mul_le_mul_of_nonneg_left Mpow (Real.exp_pos _).le
  -- the whole sum
  have whole : μ {s | x / 2 ≤ ∑ t, s t - k / r}
      ≤ ENNReal.ofReal (Real.exp (-(θ * x) / 2 + k * θ ^ 2 / r ^ 2)) := by
    have mF : Measurable fun s : Fin k → ℝ => ENNReal.ofReal (Real.exp (θ * ∑ t, s t)) := by
      fun_prop
    set a : ℝ≥0∞ := ENNReal.ofReal (Real.exp (θ * (x / 2 + k / r))) with ha
    have a0 : a ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have sub : {s : Fin k → ℝ | x / 2 ≤ ∑ t, s t - k / r}
        ⊆ {s | a ≤ ENNReal.ofReal (Real.exp (θ * ∑ t, s t))} := by
      intro s hs
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hθ))
      have : x / 2 ≤ ∑ t, s t - k / r := hs
      linarith
    have total : ∫⁻ s, ENNReal.ofReal (Real.exp (θ * ∑ t, s t)) ∂μ
        = ENNReal.ofReal (r / (r - θ)) ^ k := by
      have hT := withDensity_exp_pi (k := k) (t := θ) hr hθlt
      have P2 := isProbabilityMeasure_expMeasure hrθ
      have := lintegral_withDensity_eq_lintegral_mul μ mF
        (measurable_const (a := (1 : ℝ≥0∞)))
      simp only [Pi.mul_apply, mul_one] at this
      rw [← this, hμ, hT, lintegral_smul_measure, smul_eq_mul, lintegral_one, measure_univ,
        mul_one]
    have mk := mul_meas_ge_le_lintegral (μ := μ) mF a
    rw [total] at mk
    have le : ENNReal.ofReal (r / (r - θ)) ^ k
        ≤ a * ENNReal.ofReal (Real.exp (-(θ * x) / 2 + k * θ ^ 2 / r ^ 2)) := by
      have u0 : 0 ≤ θ / r := div_nonneg hθ hr.le
      have u1 : θ / r ≤ 1 / 2 := by
        rw [div_le_iff₀ hr]
        linarith
      have h1 : r / (r - θ) ≤ Real.exp (θ / r + θ ^ 2 / r ^ 2 * 1) := by
        have e : r / (r - θ) = (1 - θ / r)⁻¹ := by field_simp
        have e2 : θ ^ 2 / r ^ 2 = (θ / r) ^ 2 := by rw [div_pow]
        rw [e, e2, mul_one]
        set u := θ / r with hu
        refine (inv_le_iff_one_le_mul₀ (by linarith)).2 ?_
        have a' : 1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2 ≤ Real.exp (u + u ^ 2) :=
          Real.quadratic_le_exp_of_nonneg (by positivity)
        have b : 1 ≤ (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) * (1 - u) := by
          have u2 : 0 ≤ u ^ 2 := sq_nonneg u
          nlinarith [mul_nonneg u2 u0, mul_nonneg (mul_nonneg u2 u0) u0,
            mul_nonneg u2 (by linarith : (0 : ℝ) ≤ 1 / 2 - u)]
        exact b.trans (mul_le_mul_of_nonneg_right a' (by linarith))
      have h0 : 0 ≤ r / (r - θ) := div_nonneg hr.le hrθ.le
      rw [← ENNReal.ofReal_pow h0, ha, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ h0 h1 k).trans_eq ?_)
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    refine (measure_mono sub).trans ?_
    exact (ENNReal.mul_le_mul_iff_right a0 ENNReal.ofReal_ne_top).1 (mk.trans le)
  -- the sums from the end
  have back : μ {s | ∃ l ≤ k, x / 2 ≤ ∑ t ∈ range l,
        (1 / r - extZero (fun i : Fin k => s i.rev) t)}
      ≤ ENNReal.ofReal (Real.exp (-(θ * (x / 2)) + k * θ ^ 2 / r ^ 2)) := by
    have mp : MeasurePreserving (fun s : Fin k → ℝ => fun i => s i.rev) μ μ := by
      have m : Measurable fun s : Fin k → ℝ => fun i => s i.rev :=
        Measurable.of_eval fun _ => measurable_pi_apply _
      refine ⟨m, ?_⟩
      refine (Measure.pi_eq fun a ha => ?_).symm.symm
      rw [Measure.map_apply m (MeasurableSet.univ_pi ha)]
      have e : (fun s : Fin k → ℝ => fun i => s i.rev) ⁻¹' Set.pi Set.univ a
          = Set.pi Set.univ fun i => a i.rev := by
        ext s
        simp only [Set.mem_preimage, Set.mem_univ_pi]
        constructor
        · intro h i
          simpa using h i.rev
        · intro h i
          simpa using h i.rev
      rw [e, hμ, Measure.pi_pi]
      exact Equiv.prod_comp Fin.revPerm (fun i => expMeasure r (a i))
    set E : Set (Fin k → ℝ) := {s | ∃ l ≤ k, x / 2 ≤ ∑ t ∈ range l, (1 / r - extZero s t)}
      with hE
    have Em : MeasurableSet E := by
      have : E = ⋃ l ∈ Finset.Iic k, {s | x / 2 ≤ ∑ t ∈ range l, (1 / r - extZero s t)} := by
        ext s
        simp [hE]
      rw [this]
      refine (Finset.Iic k).measurableSet_biUnion fun l _ => ?_
      exact measurableSet_le measurable_const (Finset.measurable_sum _ fun t _ =>
        measurable_const.sub (measurable_extZero t))
    have := mp.measure_preimage Em.nullMeasurableSet
    change μ ((fun s : Fin k → ℝ => fun i => s i.rev) ⁻¹' E) ≤ _
    rw [this]
    exact low (x / 2)
  have sub : {s : Fin k → ℝ | ∃ l ≤ k, x ≤ |∑ t ∈ range l, extZero s t - l / r|}
      ⊆ {s | ∃ l ≤ k, x ≤ ∑ t ∈ range l, (1 / r - extZero s t)}
        ∪ ({s | x / 2 ≤ ∑ t, s t - k / r}
          ∪ {s | ∃ l ≤ k, x / 2 ≤ ∑ t ∈ range l, (1 / r - extZero (fun i : Fin k => s i.rev) t)}) := by
    rintro s ⟨l, hl, h⟩
    have sum_const : ∀ l : ℕ, ∑ t ∈ range l, (1 / r - extZero s t)
        = l / r - ∑ t ∈ range l, extZero s t := by
      intro l
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
    rcases le_abs.1 h with h | h
    · refine Or.inr ?_
      have all : ∑ t ∈ range k, extZero s t = ∑ t, s t := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ => extZero_val s i
      have split : ∑ t ∈ range l, extZero s t
          + ∑ t ∈ range (k - l), extZero (fun i : Fin k => s i.rev) t = ∑ t, s t := by
        rw [← all, ← Finset.sum_range_add_sum_Ico _ hl]
        congr 1
        rw [Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect
          (fun t => extZero s (l + t))]
        refine Finset.sum_congr rfl fun t ht => ?_
        have tl := Finset.mem_range.1 ht
        have tk : t < k := by omega
        have t2 : l + (k - l - 1 - t) < k := by omega
        unfold extZero
        rw [dif_pos tk, dif_pos t2]
        congr 1
        exact Fin.ext (by
          first
            | omega
            | (simp only [Fin.val_rev]; omega)
            | (simp [Fin.rev] <;> omega))
      have cast : ((k - l : ℕ) : ℝ) = k - l := Nat.cast_sub hl
      have rest : ∑ t ∈ range (k - l), (1 / r - extZero (fun i : Fin k => s i.rev) t)
          = ((k - l : ℕ) : ℝ) / r - ∑ t ∈ range (k - l), extZero (fun i : Fin k => s i.rev) t := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one_div]
      have key : x ≤ (∑ t, s t - k / r)
          + ∑ t ∈ range (k - l), (1 / r - extZero (fun i : Fin k => s i.rev) t) := by
        rw [rest, cast, sub_div, ← split]
        linarith
      by_cases c : x / 2 ≤ ∑ t, s t - k / r
      · exact Or.inl c
      · exact Or.inr ⟨k - l, Nat.sub_le _ _, by linarith⟩
    · refine Or.inl ⟨l, hl, ?_⟩
      rw [sum_const]
      linarith
  have e0 : 0 ≤ (k : ℝ) * θ ^ 2 / r ^ 2 := by positivity
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add le_rfl (measure_union_le _ _)).trans ?_
  have bx : μ {s | ∃ l ≤ k, x ≤ ∑ t ∈ range l, (1 / r - extZero s t)}
      ≤ ENNReal.ofReal (Real.exp (-(θ * x) / 2 + k * θ ^ 2 / r ^ 2)) := by
    rcases le_or_gt x 0 with c | c
    · have P : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
      refine prob_le_one.trans ?_
      rw [ENNReal.one_le_ofReal]
      refine Real.one_le_exp ?_
      have : θ * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ c
      linarith
    · refine (low x).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      have : 0 ≤ θ * x := mul_nonneg hθ c.le
      linarith
  have bb : μ {s | ∃ l ≤ k, x / 2 ≤ ∑ t ∈ range l, (1 / r - extZero (fun i : Fin k => s i.rev) t)}
      ≤ ENNReal.ofReal (Real.exp (-(θ * x) / 2 + k * θ ^ 2 / r ^ 2)) := by
    refine back.trans (le_of_eq ?_)
    congr 2
    ring
  refine (add_le_add bx (add_le_add whole bb)).trans (le_of_eq ?_)
  have p := (Real.exp_pos (-(θ * x) / 2 + k * θ ^ 2 / r ^ 2)).le
  rw [← ENNReal.ofReal_add p p, ← ENNReal.ofReal_add p (add_nonneg p p)]
  congr 1
  ring

/-- The boundary value along the path deviates from its mean only rarely. -/
theorem sval_dev {r₁ r₂ θ x : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ r₁ / 2) (hθ2 : θ ≤ r₂ / 2) :
    stateLaw m n r₁ r₂ {s | ∃ i j, i ≤ m ∧ j ≤ n ∧ 2 * x ≤ |sval s i j - (i / r₁ + j / r₂)|}
      ≤ ENNReal.ofReal (3 * Real.exp (-(θ * x) / 2 + m * θ ^ 2 / r₁ ^ 2)
          + 3 * Real.exp (-(θ * x) / 2 + n * θ ^ 2 / r₂ ^ 2)) := by
  have P1 := isProbabilityMeasure_expMeasure h1
  have P2 := isProbabilityMeasure_expMeasure h2
  set A : Set (Fin m → ℝ) := {s | ∃ l ≤ m, x ≤ |∑ t ∈ range l, extZero s t - l / r₁|} with hA
  set B : Set (Fin n → ℝ) := {s | ∃ l ≤ n, x ≤ |∑ t ∈ range l, extZero s t - l / r₂|} with hB
  have sub : {s : LState m n | ∃ i j, i ≤ m ∧ j ≤ n ∧ 2 * x ≤ |sval s i j - (i / r₁ + j / r₂)|}
      ⊆ A ×ˢ Set.univ ∪ Set.univ ×ˢ B := by
    rintro s ⟨i, j, hi, hj, h⟩
    by_cases c : x ≤ |∑ t ∈ range i, extZero s.1 t - i / r₁|
    · exact Or.inl ⟨⟨i, hi, c⟩, Set.mem_univ _⟩
    refine Or.inr ⟨Set.mem_univ _, j, hj, ?_⟩
    have e : sval s i j - (i / r₁ + j / r₂)
        = (∑ t ∈ range i, extZero s.1 t - i / r₁) + (∑ t ∈ range j, extZero s.2 t - j / r₂) := by
      unfold sval
      ring
    rw [e] at h
    have := abs_add_le (∑ t ∈ range i, extZero s.1 t - i / r₁)
      (∑ t ∈ range j, extZero s.2 t - j / r₂)
    have c' := not_le.1 c
    linarith
  unfold stateLaw
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, measure_univ, one_mul,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (walk_dev h1 hθ hθ1 m) (walk_dev h2 hθ hθ2 n)

end FiniteRangeExclusion.Tasep
