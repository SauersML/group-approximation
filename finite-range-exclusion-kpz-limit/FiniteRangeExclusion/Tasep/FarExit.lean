/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Sandwich

/-!
# The lower tail of the last passage value, with the far exits removed

Scaling the two boundary rates changes the density of the boundary increments. Far along the path
the scaled value exceeds the original one by a large amount, so the paths which leave the boundary
far away are too short. Hence the zero-boundary value is controlled by the boundary increments near
one point of the path only (`weight_lower_tail_far`).
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Tasep

variable {m n : ℕ}

/-- The increments scaled by `l` along the first side and `u` along the second. -/
def sscale (l u : ℝ) (s : LState m n) : LState m n := (fun i => l * s.1 i, fun j => u * s.2 j)

/-- The increments along the first side up to `i`. -/
noncomputable def sum₁ (s : LState m n) (i : ℕ) : ℝ := ∑ t ∈ range i, extZero s.1 t

/-- The increments along the second side up to `j`. -/
noncomputable def sum₂ (s : LState m n) (j : ℕ) : ℝ := ∑ t ∈ range j, extZero s.2 t

theorem sval_eq_sums (s : LState m n) (i j : ℕ) : sval s i j = sum₁ s i + sum₂ s j := rfl

theorem extZero_mul {k : ℕ} (l : ℝ) (f : Fin k → ℝ) (t : ℕ) :
    extZero (fun i => l * f i) t = l * extZero f t := by
  unfold extZero
  split_ifs
  exacts [rfl, (mul_zero l).symm]

theorem sval_sscale (l u : ℝ) (s : LState m n) (i j : ℕ) :
    sval (sscale l u s) i j = l * sum₁ s i + u * sum₂ s j := by
  unfold sval sscale sum₁ sum₂
  simp only [extZero_mul, Finset.mul_sum]

theorem extZero_nonneg {k : ℕ} {f : Fin k → ℝ} (hf : ∀ i, 0 ≤ f i) (t : ℕ) : 0 ≤ extZero f t := by
  unfold extZero
  split_ifs
  exacts [hf _, le_rfl]

theorem sum₁_mono {s : LState m n} (hs : ∀ i, 0 ≤ s.1 i) : Monotone (sum₁ s) := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun t _ _ => extZero_nonneg hs t

theorem sum₂_mono {s : LState m n} (hs : ∀ j, 0 ≤ s.2 j) : Monotone (sum₂ s) := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun t _ _ => extZero_nonneg hs t

theorem sum₁_nonneg {s : LState m n} (hs : ∀ i, 0 ≤ s.1 i) (i : ℕ) : 0 ≤ sum₁ s i :=
  Finset.sum_nonneg fun t _ => extZero_nonneg hs t

theorem sum₂_nonneg {s : LState m n} (hs : ∀ j, 0 ≤ s.2 j) (j : ℕ) : 0 ≤ sum₂ s j :=
  Finset.sum_nonneg fun t _ => extZero_nonneg hs t

theorem measurable_sscale (l u : ℝ) : Measurable (sscale (m := m) (n := n) l u) := by
  unfold sscale
  exact (Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).const_mul l).prodMk
    (Measurable.of_eval fun j => ((measurable_pi_apply j).comp measurable_snd).const_mul u)

theorem map_mul_expMeasure {r l : ℝ} (hr : 0 < r) (hl : 0 < l) :
    (expMeasure r).map (fun x => l * x) = expMeasure (r / l) := by
  have h1 := isProbabilityMeasure_expMeasure hr
  have h2 := isProbabilityMeasure_expMeasure (div_pos hr hl)
  have m1 : Measurable fun x : ℝ => l * x := measurable_const.mul measurable_id
  have h3 : IsProbabilityMeasure ((expMeasure r).map fun x => l * x) :=
    (Measure.isProbabilityMeasure_map_iff m1.aemeasurable).2 h1
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x => ?_)
  have pre : (fun y => l * y) ⁻¹' Set.Iic x = Set.Iic (x / l) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic]
    rw [le_div_iff₀ hl, mul_comm]
  have e : cdf ((expMeasure r).map fun x => l * x) x = cdf (expMeasure r) (x / l) := by
    rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply m1 measurableSet_Iic, pre]
  have a : r * (x / l) = r / l * x := by ring
  have b : 0 ≤ x / l ↔ 0 ≤ x := by rw [le_div_iff₀ hl, zero_mul]
  rw [e, cdf_expMeasure_eq hr, cdf_expMeasure_eq (div_pos hr hl), a]
  simp only [b]

theorem measurePreserving_sscale {r₁ r₂ l u : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂) (hl : 0 < l)
    (hu : 0 < u) :
    MeasurePreserving (sscale (m := m) (n := n) l u) (stateLaw m n r₁ r₂)
      (stateLaw m n (r₁ / l) (r₂ / u)) := by
  have P1 := isProbabilityMeasure_expMeasure h1
  have P2 := isProbabilityMeasure_expMeasure h2
  have Q1 := isProbabilityMeasure_expMeasure (div_pos h1 hl)
  have Q2 := isProbabilityMeasure_expMeasure (div_pos h2 hu)
  have a : MeasurePreserving (fun (f : Fin m → ℝ) i => l * f i)
      (Measure.pi fun _ => expMeasure r₁) (Measure.pi fun _ => expMeasure (r₁ / l)) :=
    measurePreserving_pi _ _ fun _ =>
      ⟨measurable_const.mul measurable_id, map_mul_expMeasure h1 hl⟩
  have b : MeasurePreserving (fun (f : Fin n → ℝ) j => u * f j)
      (Measure.pi fun _ => expMeasure r₂) (Measure.pi fun _ => expMeasure (r₂ / u)) :=
    measurePreserving_pi _ _ fun _ =>
      ⟨measurable_const.mul measurable_id, map_mul_expMeasure h2 hu⟩
  exact a.prod b

/-- **Far exits.** The value with boundary increments `s` is at most the largest of the zero
boundary value plus the near boundary values, and the values with scaled increments minus the gain
far along the path. -/
theorem lppB_sval_le {b : ℕ → ℕ} (hb : Antitone b) {s : LState m n} (h1 : ∀ i, 0 ≤ s.1 i)
    (h2 : ∀ j, 0 ≤ s.2 j) {ω : ℕ → ℕ → ℝ} {l u l' u' c V g g' : ℝ} {iu ju iv jv : ℕ}
    (hc0 : 0 ≤ c) (hl : 1 ≤ l) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hl' : 0 ≤ l') (hl'1 : l' ≤ 1) (hu' : 1 ≤ u')
    (near : ∀ i j, i ≤ m → j ≤ n → OnPath b i j → i < iu → j < jv → sval s i j ≤ c)
    (farI : ∀ i j, i ≤ m → j ≤ n → OnPath b i j → iu ≤ i → j ≤ ju)
    (farJ : ∀ i j, i ≤ m → j ≤ n → OnPath b i j → jv ≤ j → i ≤ iv)
    (hg : g ≤ (l - 1) * sum₁ s iu - (1 - u) * sum₂ s ju)
    (hg' : g' ≤ (u' - 1) * sum₂ s jv - (1 - l') * sum₁ s iv)
    (hij : b m ≤ n) (hc : lppB b (fun _ _ => 0) ω m n + c < V)
    (hf : lppB b (sval (sscale l u s)) ω m n < V + g)
    (hf' : lppB b (sval (sscale l' u' s)) ω m n < V + g') :
    lppB b (sval s) ω m n < V := by
  set β : ℕ → ℕ → ℝ := fun i j => if i ≤ m ∧ j ≤ n then sval s i j else 0 with hβ
  have e : lppB b (sval s) ω m n = lppB b β ω m n :=
    lppB_congr b (fun i j hi hj => by rw [hβ]; exact (if_pos ⟨hi, hj⟩).symm)
      (fun _ _ _ _ => rfl) m n le_rfl le_rfl
  rw [e]
  set κ : Fin 2 → ℕ → ℕ → ℝ := fun k i j =>
    if k = 0 then sval (sscale l u s) i j - g else sval (sscale l' u' s) i j - g' with hκ
  have A : ∀ i, 0 ≤ sum₁ s i := sum₁_nonneg h1
  have B : ∀ j, 0 ≤ sum₂ s j := sum₂_nonneg h2
  have cover : ∀ i j, OnPath b i j → β i j ≤ (fun _ _ => c) i j
      ∨ ∃ k ∈ (Finset.univ : Finset (Fin 2)), β i j ≤ κ k i j
      ∨ β i j ≤ 0 := by
    intro i j hp
    by_cases box : i ≤ m ∧ j ≤ n
    swap
    · exact Or.inr ⟨0, Finset.mem_univ _, Or.inr (by simp only [hβ, if_neg box, le_refl])⟩
    have bv : β i j = sval s i j := by simp only [hβ, if_pos box]
    by_cases ci : iu ≤ i
    · refine Or.inr ⟨0, Finset.mem_univ _, Or.inl ?_⟩
      have hj := farI i j box.1 box.2 hp ci
      have mA := mul_le_mul_of_nonneg_left (sum₁_mono h1 ci) (sub_nonneg.2 hl)
      have mB := mul_le_mul_of_nonneg_left (sum₂_mono h2 hj) (sub_nonneg.2 hu1)
      simp only [bv, hκ, if_true, sval_sscale, sval_eq_sums]
      linarith
    by_cases cj : jv ≤ j
    · refine Or.inr ⟨1, Finset.mem_univ _, Or.inl ?_⟩
      have hi := farJ i j box.1 box.2 hp cj
      have mB := mul_le_mul_of_nonneg_left (sum₂_mono h2 cj) (sub_nonneg.2 hu')
      have mA := mul_le_mul_of_nonneg_left (sum₁_mono h1 hi) (sub_nonneg.2 hl'1)
      simp only [bv, hκ, if_neg (by decide : (1 : Fin 2) ≠ 0), sval_sscale, sval_eq_sums]
      linarith
    · refine Or.inl ?_
      rw [bv]
      exact near i j box.1 box.2 hp (not_le.1 ci) (not_le.1 cj)
  by_contra con
  have ge : V ≤ lppB b β ω m n := not_lt.1 con
  -- the three alternatives
  set β₁ : ℕ → ℕ → ℝ := fun i j => max (sval (sscale l u s) i j - g)
    (sval (sscale l' u' s) i j - g') with hβ₁
  have dom : ∀ i j, OnPath b i j → β i j ≤ max c (max (β₁ i j) 0) := by
    intro i j hp
    rcases cover i j hp with h | ⟨k, -, h | h⟩
    · exact h.trans (le_max_left _ _)
    · refine le_trans ?_ ((le_max_left _ 0).trans (le_max_right c _))
      simp only [hκ] at h
      split_ifs at h
      exacts [h.trans (le_max_left _ _), h.trans (le_max_right _ _)]
    · exact h.trans ((le_max_right _ _).trans (le_max_right c _))
  have step1 : lppB b β ω m n ≤ max (lppB b (fun _ _ => c) ω m n)
      (lppB b (fun i j => max (β₁ i j) 0) ω m n) :=
    lppB_le_max hb dom hij
  have vc : lppB b (fun _ _ => c) ω m n = lppB b (fun _ _ => 0) ω m n + c := by
    rw [← lppB_add_const]
    simp only [zero_add]
  have step2 : lppB b (fun i j => max (β₁ i j) 0) ω m n
      ≤ max (lppB b β₁ ω m n) (lppB b (fun _ _ => 0) ω m n) :=
    lppB_le_max hb (fun _ _ _ => le_rfl) hij
  have shift : ∀ (β' : ℕ → ℕ → ℝ) (d : ℝ),
      lppB b (fun i j => β' i j - d) ω m n = lppB b β' ω m n - d := by
    intro β' d
    simp only [sub_eq_add_neg]
    exact lppB_add_const b β' ω (-d) m n
  have step3 : lppB b β₁ ω m n ≤ max (lppB b (sval (sscale l u s)) ω m n - g)
      (lppB b (sval (sscale l' u' s)) ω m n - g') := by
    rw [← shift, ← shift]
    exact lppB_le_max hb (fun _ _ _ => le_rfl) hij
  have zeroc : lppB b (fun _ _ => 0) ω m n < V := by linarith
  have f1 : lppB b (sval (sscale l u s)) ω m n - g < V := by linarith
  have f2 : lppB b (sval (sscale l' u' s)) ω m n - g' < V := by linarith
  have all : lppB b β ω m n < V := by
    refine lt_of_le_of_lt step1 (max_lt (by rw [vc]; exact hc) ?_)
    exact lt_of_le_of_lt step2 (max_lt (lt_of_le_of_lt step3 (max_lt f1 f2)) zeroc)
  exact con all

set_option maxHeartbeats 1600000 in
/-- **Lower tail** of the value with zero boundary values, from the increments near one point of
the path. -/
theorem weight_lower_tail_far {w z : ℝ} (hz : 0 < z) (hzw : z < w) (hw : w < 1)
    {b : ℕ → ℕ} (hb : Antitone b) (hbn : ∀ i, b i ≤ n)
    {l u l' u' c V y y' : ℝ} {iu ju iv jv : ℕ} (hc0 : 0 ≤ c)
    (hl : 1 ≤ l) (hu : 0 < u) (hu1 : u ≤ 1) (hl' : 0 < l') (hl'1 : l' ≤ 1) (hu' : 1 ≤ u')
    (farI : ∀ i j, i ≤ m → j ≤ n → OnPath b i j → iu ≤ i → j ≤ ju)
    (farJ : ∀ i j, i ≤ m → j ≤ n → OnPath b i j → jv ≤ j → i ≤ iv)
    {w₁ z₁ w₂ z₂ : ℝ} (hz₁ : 0 < z₁) (hzw₁ : z₁ < w₁) (hw₁ : w₁ < 1)
    (hz₂ : 0 < z₂) (hzw₂ : z₂ < w₂) (hw₂ : w₂ < 1)
    (r1 : z / l = w₁) (r2 : (1 - w) / u = 1 - z₁)
    (r1' : z / l' = w₂) (r2' : (1 - w) / u' = 1 - z₂) :
    weightLaw m n {ω | lppB b (fun _ _ => 0) (wext ω) m n < V - c}
      ≤ ENNReal.ofReal ((z / w) ^ m * ((1 - w) / (1 - z)) ^ n * Real.exp ((w - z) * V))
        + stateLaw m n z (1 - w)
          {s | ∃ i j, i ≤ m ∧ j ≤ n ∧ OnPath b i j ∧ i < iu ∧ j < jv ∧ c < sval s i j}
        + ENNReal.ofReal ((w₁ / z₁) ^ m * ((1 - z₁) / (1 - w₁)) ^ n
            * Real.exp (-((w₁ - z₁) * (V + y))))
        + ENNReal.ofReal ((w₂ / z₂) ^ m * ((1 - z₂) / (1 - w₂)) ^ n
            * Real.exp (-((w₂ - z₂) * (V + y'))))
        + stateLaw m n z (1 - w) {s | (l - 1) * sum₁ s iu - (1 - u) * sum₂ s ju < y}
        + stateLaw m n z (1 - w) {s | (u' - 1) * sum₂ s jv - (1 - l') * sum₁ s iv < y'} := by
  have hw0 : 0 < w := hz.trans hzw
  have hz1 : 0 < 1 - z := by linarith
  have hw1 : 0 < 1 - w := by linarith
  have e1 : IsProbabilityMeasure (expMeasure z) := isProbabilityMeasure_expMeasure hz
  have e3 : IsProbabilityMeasure (expMeasure (1 - w)) := isProbabilityMeasure_expMeasure hw1
  have e5 : IsProbabilityMeasure (weightLaw m n) := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    unfold weightLaw; infer_instance
  have e6 : IsProbabilityMeasure (stateLaw m n z (1 - w)) := by unfold stateLaw; infer_instance
  set μ := weightLaw m n with hμ
  set ν := stateLaw m n z (1 - w) with hν
  set near : Set (LState m n) :=
    {s | ∃ i j, i ≤ m ∧ j ≤ n ∧ OnPath b i j ∧ i < iu ∧ j < jv ∧ c < sval s i j} with hnear
  set G1 : Set (LState m n) := {s | (l - 1) * sum₁ s iu - (1 - u) * sum₂ s ju < y} with hG1
  set G2 : Set (LState m n) := {s | (u' - 1) * sum₂ s jv - (1 - l') * sum₁ s iv < y'} with hG2
  set A : Set (LWeights m n) := {ω | lppB b (fun _ _ => 0) (wext ω) m n < V - c} with hA
  -- the three events on the product
  have Gm : Measurable fun p : LWeights m n × LState m n => lppValue b p.2 p.1 m n :=
    measurable_lppValue b m n
  set E0 : Set (LWeights m n × LState m n) := {p | lppValue b p.2 p.1 m n ≤ V} with hE0
  set Ef : ℝ → ℝ → ℝ → Set (LWeights m n × LState m n) := fun l u v =>
    {p | v ≤ lppValue b (sscale l u p.2) p.1 m n} with hEf
  set neg : Set (LState m n) := {s | ¬ ((∀ i, 0 ≤ s.1 i) ∧ ∀ j, 0 ≤ s.2 j)} with hneg
  have neg0 : ν neg = 0 := by
    have a : ∀ᵐ x ∂Measure.pi (fun _ : Fin m => expMeasure z), ∀ i, 0 ≤ x i :=
      ae_nonneg_pi hz m
    have b' : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => expMeasure (1 - w)), ∀ j, 0 ≤ x j :=
      ae_nonneg_pi hw1 n
    have : ∀ᵐ s ∂ν, (∀ i, 0 ≤ s.1 i) ∧ ∀ j, 0 ≤ s.2 j := by
      rw [hν]
      unfold stateLaw
      exact (Measure.quasiMeasurePreserving_fst.ae a).and
        (Measure.quasiMeasurePreserving_snd.ae b')
    exact ae_iff.1 this
  have sub : A ×ˢ (Set.univ : Set (LState m n))
      ⊆ E0 ∪ Set.univ ×ˢ near ∪ Ef l u (V + y) ∪ Ef l' u' (V + y') ∪ Set.univ ×ˢ G1
        ∪ Set.univ ×ˢ G2 ∪ Set.univ ×ˢ neg := by
    rintro ⟨ω, s⟩ ⟨h1, -⟩
    by_contra con
    simp only [Set.mem_union, not_or] at con
    obtain ⟨⟨⟨⟨⟨⟨c0, cn⟩, cf⟩, cf'⟩, cg⟩, cg'⟩, cneg⟩ := con
    have nonneg : (∀ i, 0 ≤ s.1 i) ∧ ∀ j, 0 ≤ s.2 j := by
      by_contra h
      exact cneg ⟨Set.mem_univ _, h⟩
    have key := lppB_sval_le (ω := wext ω) (l := l) (u := u) (l' := l') (u' := u') (c := c)
      (V := V) (g := y) (g' := y') (iu := iu) (ju := ju) (iv := iv) (jv := jv)
      hb nonneg.1 nonneg.2 hc0 hl hu.le hu1 hl'.le hl'1 hu'
      (fun i j hi hj hp h3 h4 => not_lt.1 fun h =>
        cn ⟨Set.mem_univ _, i, j, hi, hj, hp, h3, h4, h⟩)
      farI farJ
      (not_lt.1 fun h => cg ⟨Set.mem_univ _, h⟩)
      (not_lt.1 fun h => cg' ⟨Set.mem_univ _, h⟩)
      (hbn m) (by have : lppB b (fun _ _ => 0) (wext ω) m n < V - c := h1
                  linarith)
      (by rw [← lppValue_eq_lppB]; exact not_le.1 cf)
      (by rw [← lppValue_eq_lppB]; exact not_le.1 cf')
    rw [← lppValue_eq_lppB] at key
    exact c0 key.le
  have prodA : (μ.prod ν) (A ×ˢ Set.univ) = μ A := by
    rw [Measure.prod_prod, measure_univ, mul_one]
  have side : ∀ S : Set (LState m n), (μ.prod ν) (Set.univ ×ˢ S) = ν S := by
    intro S
    rw [Measure.prod_prod, measure_univ, one_mul]
  have low : (μ.prod ν) E0
      ≤ ENNReal.ofReal ((z / w) ^ m * ((1 - w) / (1 - z)) ^ n * Real.exp ((w - z) * V)) := by
    set F : LWeights m n × LState m n → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (Real.exp (-(w - z) * lppValue b p.2 p.1 m n)) with hF
    have Fm : Measurable F :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Gm.const_mul _))
    set a : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(w - z) * V)) with ha
    have a0 : a ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have atop : a ≠ ∞ := ENNReal.ofReal_ne_top
    have s0 : E0 ⊆ {p | a ≤ F p} := fun p hp =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (mul_le_mul_of_nonpos_left hp (by linarith)))
    have mk := mul_meas_ge_le_lintegral (μ := μ.prod ν) Fm a
    rw [lintegral_prod _ Fm.aemeasurable, lintegral_exp_neg_lppValue hz hzw hw hb hbn] at mk
    have e : ENNReal.ofReal ((z / w) ^ m * ((1 - w) / (1 - z)) ^ n * Real.exp ((w - z) * V))
        = ENNReal.ofReal ((z / w) ^ m * ((1 - w) / (1 - z)) ^ n) / a := by
      rw [ha, neg_mul, Real.exp_neg, ← ENNReal.ofReal_div_of_pos (inv_pos.2 (Real.exp_pos _)),
        div_inv_eq_mul]
    rw [e, ENNReal.le_div_iff_mul_le (Or.inl a0) (Or.inl atop), mul_comm]
    exact (mul_le_mul_right (measure_mono s0) a).trans mk
  have high : ∀ (l u w₁ z₁ v : ℝ), 0 < l → 0 < u → 0 < z₁ → z₁ < w₁ → w₁ < 1 →
      z / l = w₁ → (1 - w) / u = 1 - z₁ →
      (μ.prod ν) (Ef l u v) ≤ ENNReal.ofReal ((w₁ / z₁) ^ m * ((1 - z₁) / (1 - w₁)) ^ n
        * Real.exp (-((w₁ - z₁) * v))) := by
    intro l u w₁ z₁ v hl hu hz₁ hzw₁ hw₁ r1 r2
    have hw₁0 : 0 < w₁ := hz₁.trans hzw₁
    have hz₁1 : 0 < 1 - z₁ := by linarith
    have Q1 := isProbabilityMeasure_expMeasure hw₁0
    have Q2 := isProbabilityMeasure_expMeasure hz₁1
    have Q3 : IsProbabilityMeasure (stateLaw m n w₁ (1 - z₁)) := by
      unfold stateLaw; infer_instance
    have mp : MeasurePreserving (sscale (m := m) (n := n) l u) ν (stateLaw m n w₁ (1 - z₁)) := by
      have := measurePreserving_sscale (m := m) (n := n) hz hw1 hl hu
      rwa [r1, r2] at this
    have mp2 := (MeasurePreserving.id μ).prod mp
    set S : Set (LWeights m n × LState m n) := {p | v ≤ lppValue b p.2 p.1 m n} with hS
    have Sm : MeasurableSet S := measurableSet_le measurable_const Gm
    have pre : (Prod.map id (sscale l u)) ⁻¹' S = Ef l u v := rfl
    rw [← pre, mp2.measure_preimage Sm.nullMeasurableSet]
    set F : LWeights m n × LState m n → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (Real.exp ((w₁ - z₁) * lppValue b p.2 p.1 m n)) with hF
    have Fm : Measurable F :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Gm.const_mul _))
    set a : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((w₁ - z₁) * v)) with ha
    have a0 : a ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have atop : a ≠ ∞ := ENNReal.ofReal_ne_top
    have s0 : S ⊆ {p | a ≤ F p} := fun p hp =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left hp (by linarith)))
    have mk := mul_meas_ge_le_lintegral (μ := μ.prod (stateLaw m n w₁ (1 - z₁))) Fm a
    rw [lintegral_prod _ Fm.aemeasurable, lintegral_exp_lppValue hz₁ hzw₁ hw₁ hb hbn] at mk
    have e : ENNReal.ofReal ((w₁ / z₁) ^ m * ((1 - z₁) / (1 - w₁)) ^ n
          * Real.exp (-((w₁ - z₁) * v)))
        = ENNReal.ofReal ((w₁ / z₁) ^ m * ((1 - z₁) / (1 - w₁)) ^ n) / a := by
      rw [ha, Real.exp_neg, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
    rw [e, ENNReal.le_div_iff_mul_le (Or.inl a0) (Or.inl atop), mul_comm]
    exact (mul_le_mul_right (measure_mono s0) a).trans mk
  have h1 := high l u w₁ z₁ (V + y) (zero_lt_one.trans_le hl) hu hz₁ hzw₁ hw₁ r1 r2
  have h2 := high l' u' w₂ z₂ (V + y') hl' (zero_lt_one.trans_le hu') hz₂ hzw₂ hw₂ r1' r2'
  rw [← prodA]
  have U : ∀ (S T : Set (LWeights m n × LState m n)) (a b : ℝ≥0∞),
      (μ.prod ν) S ≤ a → (μ.prod ν) T ≤ b → (μ.prod ν) (S ∪ T) ≤ a + b :=
    fun S T a b hS hT => (measure_union_le S T).trans (add_le_add hS hT)
  have all := U _ _ _ _ (U _ _ _ _ (U _ _ _ _ (U _ _ _ _ (U _ _ _ _ (U _ _ _ _ low
    (side near).le) h1) h2) (side G1).le) (side G2).le) (side neg).le
  rw [neg0, add_zero] at all
  exact (measure_mono sub).trans all

end FiniteRangeExclusion.Tasep
