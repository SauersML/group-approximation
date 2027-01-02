/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Invariance
public import FiniteRangeExclusion.Tasep.Upper

/-!
# Walks of independent sites

A maximal inequality with exponential bounds for the height of independent sites, and the
existence of particles on the left.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Tasep

open FiniteRangeExclusion FiniteRangeExclusion.Donsker

/-- The `t`-th term, or zero beyond the end. -/
noncomputable def extF (f : Bool → ℝ) {n : ℕ} (s : Fin n → Bool) (t : ℕ) : ℝ :=
  if h : t < n then f (s ⟨t, h⟩) else 0

set_option maxHeartbeats 1600000 in
/-- **A maximal inequality** for independent terms. -/
theorem max_walk (ν : Measure Bool) [IsProbabilityMeasure ν] (f : Bool → ℝ) {θ M : ℝ}
    (hθ : 0 ≤ θ) (hM1 : 1 ≤ M)
    (hM : ν.real {true} * Real.exp (θ * f true) + ν.real {false} * Real.exp (θ * f false) ≤ M) :
    ∀ (n : ℕ) (x : ℝ), (Measure.pi fun _ : Fin n => ν) {s | ∃ k ≤ n, x ≤ ∑ t ∈ range k, extF f s t}
      ≤ ENNReal.ofReal (Real.exp (-θ * x) * M ^ n) := by
  intro n
  have M0 : 0 ≤ M := zero_le_one.trans hM1
  induction n with
  | zero =>
    intro x
    rcases le_or_gt x 0 with hx | hx
    · refine prob_le_one.trans ?_
      rw [ENNReal.one_le_ofReal, pow_zero, mul_one]
      exact Real.one_le_exp (by nlinarith)
    have : {s : Fin 0 → Bool | ∃ k ≤ 0, x ≤ ∑ t ∈ range k, extF f s t} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun s hs => ?_
      obtain ⟨k, hk, h⟩ := hs
      rw [Nat.le_zero.1 hk, range_zero, sum_empty] at h
      exact absurd h (not_le.2 hx)
    rw [this, measure_empty]
    exact zero_le
  | succ n ih =>
    intro x
    rcases le_or_gt x 0 with hx | hx
    · refine prob_le_one.trans ?_
      rw [ENNReal.one_le_ofReal]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by nlinarith)) (one_le_pow₀ hM1)
    set E : ∀ n : ℕ, ℝ → Set (Fin n → Bool) :=
      fun n x => {s | ∃ k ≤ n, x ≤ ∑ t ∈ range k, extF f s t} with hE
    have split := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm
    have hmem : ∀ (y : Bool) (s : Fin n → Bool),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Bool) 0).symm (y, s) ∈ E (n + 1) x
          → s ∈ E n (x - f y) := by
      intro y s h
      have e : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Bool) 0).symm (y, s)
          = Fin.cons y s := by
        funext i
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
      rw [e] at h
      obtain ⟨k, hk, h⟩ := h
      cases k with
      | zero =>
        rw [range_zero, sum_empty] at h
        exact absurd h (not_le.2 hx)
      | succ k =>
        refine ⟨k, Nat.succ_le_succ_iff.1 hk, ?_⟩
        rw [sum_range_succ'] at h
        have e0 : extF f (Fin.cons y s : Fin (n + 1) → Bool) 0 = f y := by
          simp [extF]
        have es : ∀ t, extF f (Fin.cons y s : Fin (n + 1) → Bool) (t + 1) = extF f s t := by
          intro t
          unfold extF
          by_cases ht : t < n
          · rw [dif_pos ht, dif_pos (Nat.succ_lt_succ ht)]
            exact congrArg f (Fin.cons_succ (α := fun _ => Bool) y s ⟨t, ht⟩)
          · rw [dif_neg ht, dif_neg (fun h => ht (Nat.succ_lt_succ_iff.1 h))]
        rw [e0] at h
        simp only [es] at h
        linarith
    have hmeas : MeasurableSet (E (n + 1) x) := (Set.toFinite _).measurableSet
    have hpre := split.measure_preimage hmeas.nullMeasurableSet
    have hmeas' : MeasurableSet
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Bool) 0).symm ⁻¹' E (n + 1) x) :=
      hmeas.preimage (MeasurableEquiv.measurable _)
    change (Measure.pi fun _ : Fin (n + 1) => ν) (E (n + 1) x) ≤ _
    rw [← hpre, Measure.prod_apply hmeas', lintegral_fintype, Fintype.sum_bool]
    have one : ∀ y : Bool, (Measure.pi fun _ : Fin n => ν)
          (Prod.mk y ⁻¹' ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Bool) 0).symm
            ⁻¹' E (n + 1) x)) * ν {y}
        ≤ ENNReal.ofReal (Real.exp (-θ * x) * M ^ n * (ν.real {y} * Real.exp (θ * f y))) := by
      intro y
      have a := (measure_mono (μ := Measure.pi fun _ : Fin n => ν)
        (t := E n (x - f y)) fun s hs => hmem y s hs).trans (ih (x - f y))
      have b : ν {y} = ENNReal.ofReal (ν.real {y}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
      refine (mul_le_mul' a b.le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e : Real.exp (-θ * (x - f y)) = Real.exp (-θ * x) * Real.exp (θ * f y) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [e]
      ring
    have p : ∀ y : Bool, 0 ≤ Real.exp (-θ * x) * M ^ n * (ν.real {y} * Real.exp (θ * f y)) :=
      fun y => mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg M0 _))
        (mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
    refine (add_le_add (one true) (one false)).trans ?_
    rw [← ENNReal.ofReal_add (p true) (p false), ← mul_add, pow_succ, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hM
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg M0 _)))

variable (ν : Measure Bool) [IsProbabilityMeasure ν]

theorem measurePreserving_sites {n : ℕ} (e : Fin n → ℤ) (he : Function.Injective e) :
    MeasurePreserving (fun (η : Config) i => η (e i)) (productLaw ν)
      (Measure.pi fun _ : Fin n => ν) := by
  have m : Measurable fun (η : Config) i => η (e i) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  refine ⟨m, ?_⟩
  refine (Measure.pi_eq fun a ha => ?_).symm.symm
  rw [Measure.map_apply m (MeasurableSet.univ_pi ha)]
  set b : ℤ → Set Bool := fun y => if h : ∃ i, e i = y then a h.choose else Set.univ with hb
  have bv : ∀ i, b (e i) = a i := by
    intro i
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [hb, dif_pos h]
    rw [he h.choose_spec]
  have pre : (fun (η : Config) i => η (e i)) ⁻¹' Set.pi Set.univ a
      = Set.pi (↑(Finset.univ.image e)) b := by
    ext η
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_pi, coe_image, coe_univ,
      Set.image_univ, Set.forall_mem_range, bv]
  rw [pre]
  unfold productLaw
  rw [Measure.infinitePi_pi (fun _ : ℤ => ν) (fun y hy => ?_), prod_image he.injOn]
  · exact prod_congr rfl fun i _ => by rw [bv]
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    rw [bv]
    exact ha i

/-- The mean step. -/
noncomputable def meanStep : ℝ := 1 - 2 * density ν

theorem abs_meanStep_le : |meanStep ν| ≤ 1 := by
  unfold meanStep
  have h0 := density_nonneg ν
  have h1 := density_le_one ν
  rw [abs_le]
  constructor <;> linarith

theorem density_false : ν.real {false} = 1 - density ν := by
  have e : ({false} : Set Bool) = {true}ᶜ := by
    ext b
    cases b <;> simp
  rw [e, probReal_compl_eq_one_sub (measurableSet_singleton true), density]

/-- The exponential moment of a centred step. -/
theorem mgf_step {θ σ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hσ : σ = 1 ∨ σ = -1) :
    ν.real {true} * Real.exp (θ * (σ * (-1 - meanStep ν)))
        + ν.real {false} * Real.exp (θ * (σ * (1 - meanStep ν)))
      ≤ Real.exp (θ ^ 2) := by
  set ρ := density ν with hρ
  have h0 := density_nonneg ν
  have h1 := density_le_one ν
  rw [← hρ] at h0 h1
  have t : ν.real {true} = ρ := rfl
  rw [t, density_false, ← hρ]
  unfold meanStep
  rw [← hρ]
  have s2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have sa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  set u : ℝ := θ * (σ * (-1 - (1 - 2 * ρ))) with hu
  set v : ℝ := θ * (σ * (1 - (1 - 2 * ρ))) with hv
  have au : |u| ≤ 1 := by
    rw [hu, abs_mul, abs_mul, sa, one_mul, abs_of_nonneg hθ]
    have : |-1 - (1 - 2 * ρ)| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (-1 - (1 - 2 * ρ))]
  have av : |v| ≤ 1 := by
    rw [hv, abs_mul, abs_mul, sa, one_mul, abs_of_nonneg hθ]
    have : |1 - (1 - 2 * ρ)| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (1 - (1 - 2 * ρ))]
  have eu := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le au)).2
  have ev := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le av)).2
  have m1 := mul_le_mul_of_nonneg_left (show Real.exp u ≤ 1 + u + u ^ 2 by linarith) h0
  have m2 := mul_le_mul_of_nonneg_left (show Real.exp v ≤ 1 + v + v ^ 2 by linarith)
    (show 0 ≤ 1 - ρ by linarith)
  have e : ρ * (1 + u + u ^ 2) + (1 - ρ) * (1 + v + v ^ 2)
      = 1 + θ ^ 2 * (4 * ρ * (1 - ρ)) * σ ^ 2 := by
    rw [hu, hv]
    ring
  rw [s2, mul_one] at e
  have q : 4 * ρ * (1 - ρ) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * ρ)]
  have := mul_le_mul_of_nonneg_left q (sq_nonneg θ)
  have := Real.add_one_le_exp (θ ^ 2)
  linarith

/-- The height of independent sites stays near its mean, along any sequence of distinct
sites. -/
theorem sites_dev {n : ℕ} (e : Fin n → ℤ) (he : Function.Injective e) {θ y : ℝ} (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / 2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (productLaw ν) {η | ∃ k ≤ n, y ≤ ∑ t ∈ range k,
        extF (fun b => σ * ((stepOf b : ℝ) - meanStep ν)) (fun i => η (e i)) t}
      ≤ ENNReal.ofReal (Real.exp (-θ * y + n * θ ^ 2)) := by
  have mp := measurePreserving_sites ν e he
  set f : Bool → ℝ := fun b => σ * ((stepOf b : ℝ) - meanStep ν) with hf
  set E : Set (Fin n → Bool) := {s | ∃ k ≤ n, y ≤ ∑ t ∈ range k, extF f s t} with hE
  have Em : MeasurableSet E := (Set.toFinite _).measurableSet
  have pre : {η : Config | ∃ k ≤ n, y ≤ ∑ t ∈ range k, extF f (fun i => η (e i)) t}
      = (fun (η : Config) i => η (e i)) ⁻¹' E := rfl
  rw [pre, mp.measure_preimage Em.nullMeasurableSet]
  have t1 : f true = σ * (-1 - meanStep ν) := by
    simp only [hf, stepOf, if_true]
    push_cast
    ring
  have t0 : f false = σ * (1 - meanStep ν) := by
    simp only [hf, stepOf, Bool.false_eq_true, if_false]
    push_cast
    ring
  have key := max_walk ν f hθ (M := Real.exp (θ ^ 2)) (Real.one_le_exp (sq_nonneg _))
    (by rw [t1, t0]; exact mgf_step ν hθ hθ1 hσ) n y
  refine key.trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]

/-- The centred number of holes minus particles on the `k` sites from `v`. -/
noncomputable def dev (η : Config) (v : ℤ) (k : ℕ) : ℝ :=
  ∑ t ∈ range k, ((stepOf (η (v + t)) : ℝ) - meanStep ν)

/-- The same on the `k` sites below `v`. -/
noncomputable def devBack (η : Config) (v : ℤ) (k : ℕ) : ℝ :=
  ∑ t ∈ range k, ((stepOf (η (v - 1 - t)) : ℝ) - meanStep ν)

theorem walk_right (v : ℤ) (n : ℕ) {θ y : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    (productLaw ν) {η | ∃ k ≤ n, y ≤ |dev ν η v k|}
      ≤ ENNReal.ofReal (2 * Real.exp (-θ * y + n * θ ^ 2)) := by
  set e : Fin n → ℤ := fun i => v + (i : ℕ) with he
  have inj : Function.Injective e := fun a b h => by
    simp only [he] at h
    exact Fin.ext (by omega)
  set E : ℝ → Set Config := fun σ => {η | ∃ k ≤ n, y ≤ ∑ t ∈ range k,
    extF (fun b => σ * ((stepOf b : ℝ) - meanStep ν)) (fun i => η (e i)) t} with hE
  have eq : ∀ (σ : ℝ) (η : Config), ∀ k ≤ n, ∑ t ∈ range k,
      extF (fun b => σ * ((stepOf b : ℝ) - meanStep ν)) (fun i => η (e i)) t = σ * dev ν η v k := by
    intro σ η k hk
    unfold dev
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have : t < n := lt_of_lt_of_le (mem_range.1 ht) hk
    unfold extF
    rw [dif_pos this]
  have sub : {η | ∃ k ≤ n, y ≤ |dev ν η v k|} ⊆ E 1 ∪ E (-1) := by
    rintro η ⟨k, hk, h⟩
    rcases le_abs.1 h with c | c
    · exact Or.inl ⟨k, hk, by rw [eq 1 η k hk, one_mul]; exact c⟩
    · exact Or.inr ⟨k, hk, by rw [eq (-1) η k hk, neg_one_mul]; exact c⟩
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add
    (sites_dev ν e inj hθ hθ1 (Or.inl rfl)) (sites_dev ν e inj hθ hθ1 (Or.inr rfl))))

theorem walk_left (v : ℤ) (n : ℕ) {θ y : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    (productLaw ν) {η | ∃ k ≤ n, y ≤ |devBack ν η v k|}
      ≤ ENNReal.ofReal (2 * Real.exp (-θ * y + n * θ ^ 2)) := by
  set e : Fin n → ℤ := fun i => v - 1 - (i : ℕ) with he
  have inj : Function.Injective e := fun a b h => by
    simp only [he] at h
    exact Fin.ext (by omega)
  set E : ℝ → Set Config := fun σ => {η | ∃ k ≤ n, y ≤ ∑ t ∈ range k,
    extF (fun b => σ * ((stepOf b : ℝ) - meanStep ν)) (fun i => η (e i)) t} with hE
  have eq : ∀ (σ : ℝ) (η : Config), ∀ k ≤ n, ∑ t ∈ range k,
      extF (fun b => σ * ((stepOf b : ℝ) - meanStep ν)) (fun i => η (e i)) t
        = σ * devBack ν η v k := by
    intro σ η k hk
    unfold devBack
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have : t < n := lt_of_lt_of_le (mem_range.1 ht) hk
    unfold extF
    rw [dif_pos this]
  have sub : {η | ∃ k ≤ n, y ≤ |devBack ν η v k|} ⊆ E 1 ∪ E (-1) := by
    rintro η ⟨k, hk, h⟩
    rcases le_abs.1 h with c | c
    · exact Or.inl ⟨k, hk, by rw [eq 1 η k hk, one_mul]; exact c⟩
    · exact Or.inr ⟨k, hk, by rw [eq (-1) η k hk, neg_one_mul]; exact c⟩
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add
    (sites_dev ν e inj hθ hθ1 (Or.inl rfl)) (sites_dev ν e inj hθ hθ1 (Or.inr rfl))))

/-- The height to the right of `v` is the walk with the mean step, plus the deviation. -/
theorem heightAt_right (a : ℤ) (η : Config) (v : ℤ) (k : ℕ) :
    (heightAt a (η, 0) (v + k) : ℝ) - heightAt a (η, 0) v = dev ν η v k + k * meanStep ν := by
  unfold dev
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_succ, ← add_assoc, heightAt_succ]
    push_cast
    push_cast at ih
    linarith

theorem heightAt_left (a : ℤ) (η : Config) (v : ℤ) (k : ℕ) :
    (heightAt a (η, 0) v : ℝ) - heightAt a (η, 0) (v - k) = devBack ν η v k + k * meanStep ν := by
  unfold devBack
  induction k with
  | zero => simp
  | succ k ih =>
    have s := heightAt_succ a (η, 0) (v - 1 - k)
    rw [show v - 1 - (k : ℤ) + 1 = v - k by ring] at s
    rw [sum_range_succ, Nat.cast_succ, show v - ((k : ℤ) + 1) = v - 1 - k by ring]
    rw [s] at ih
    push_cast at ih ⊢
    linarith

/-- The largest deviation of the walk within distance `R` of the origin. -/
noncomputable def walkSup (R : ℕ) (η : Config) : ℝ :=
  (range (R + 1)).sup' nonempty_range_add_one
    fun j => max |dev ν η 0 j| |devBack ν η 0 j|

theorem le_walkSup {R j : ℕ} (h : j ≤ R) (η : Config) :
    |dev ν η 0 j| ≤ walkSup ν R η ∧ |devBack ν η 0 j| ≤ walkSup ν R η := by
  have m : j ∈ range (R + 1) := mem_range.2 (Nat.lt_succ_of_le h)
  have := le_sup' (fun j => max |dev ν η 0 j| |devBack ν η 0 j|) m
  exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩

theorem walkSup_nonneg (R : ℕ) (η : Config) : 0 ≤ walkSup ν R η :=
  (abs_nonneg _).trans (le_walkSup ν (Nat.zero_le R) η).1

theorem walkSup_le (R : ℕ) (η : Config) : walkSup ν R η ≤ 2 * R := by
  have step : ∀ y : ℤ, |(stepOf (η y) : ℝ) - meanStep ν| ≤ 2 := by
    intro y
    have a := abs_le.1 (abs_meanStep_le ν)
    have b : |(stepOf (η y) : ℝ)| ≤ 1 := by
      unfold stepOf
      split_ifs <;> norm_num
    have b' := abs_le.1 b
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have sum : ∀ (f : ℕ → ℤ) (j : ℕ), j ≤ R →
      |∑ t ∈ range j, ((stepOf (η (f t)) : ℝ) - meanStep ν)| ≤ 2 * R := by
    intro f j hj
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t _ => step (f t)).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by norm_num)
  refine sup'_le _ _ fun j hj => ?_
  have h : j ≤ R := Nat.le_of_lt_succ (mem_range.1 hj)
  exact max_le (sum (fun t => 0 + (t : ℤ)) j h) (sum (fun t => 0 - 1 - (t : ℤ)) j h)

theorem measurable_walkSup (R : ℕ) : Measurable (walkSup ν R) := by
  have one : ∀ y : ℤ, Measurable fun η : Config => (stepOf (η y) : ℝ) - meanStep ν := by
    intro y
    have : Measurable fun b : Bool => (stepOf b : ℝ) - meanStep ν := measurable_of_finite _
    exact this.comp (measurable_pi_apply y)
  have e : walkSup ν R = (range (R + 1)).sup' nonempty_range_add_one
      (fun j η => max |dev ν η 0 j| |devBack ν η 0 j|) := by
    funext η
    rw [sup'_apply]
    rfl
  rw [e]
  refine measurable_sup' _ fun j _ => ?_
  refine Measurable.max ?_ ?_
  · exact (Finset.measurable_sum _ fun t _ => one _).abs
  · exact (Finset.measurable_sum _ fun t _ => one _).abs

theorem walkSup_tail (R : ℕ) {θ y : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) :
    (productLaw ν).real {η | y ≤ walkSup ν R η} ≤ 4 * Real.exp (-θ * y + R * θ ^ 2) := by
  have sub : {η | y ≤ walkSup ν R η}
      ⊆ {η | ∃ k ≤ R, y ≤ |dev ν η 0 k|} ∪ {η | ∃ k ≤ R, y ≤ |devBack ν η 0 k|} := by
    intro η h
    obtain ⟨j, hj, c⟩ := (le_sup'_iff _).1 h
    have h' : j ≤ R := Nat.le_of_lt_succ (mem_range.1 hj)
    rcases le_max_iff.1 c with c | c
    · exact Or.inl ⟨j, h', c⟩
    · exact Or.inr ⟨j, h', c⟩
  have b := (measure_mono (μ := productLaw ν) sub).trans ((measure_union_le _ _).trans
    (add_le_add (walk_right ν 0 R (y := y) hθ hθ1) (walk_left ν 0 R (y := y) hθ hθ1)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at b
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (b.trans_eq ?_)
  congr 1
  ring

theorem integrable_walkSup (R : ℕ) : Integrable (walkSup ν R) (productLaw ν) :=
  Integrable.of_bound (measurable_walkSup ν R).aestronglyMeasurable (2 * R)
    (ae_of_all _ fun η => by
      rw [Real.norm_of_nonneg (walkSup_nonneg ν R η)]
      exact walkSup_le ν R η)

theorem integral_walkSup_le (R : ℕ) :
    ∫ η, walkSup ν R η ∂(productLaw ν) ≤ 12 * (Real.sqrt R + 1) := by
  set r : ℝ := Real.sqrt R with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  set θ : ℝ := 1 / (2 * (r + 1)) with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ ≤ 1 / 2 := by
    rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have sq : (R : ℝ) * θ ^ 2 ≤ 1 / 4 := by
    have e : (R : ℝ) = r ^ 2 := by
      rw [hr, Real.sq_sqrt (Nat.cast_nonneg R)]
    have a : r ^ 2 ≤ (r + 1) ^ 2 := pow_le_pow_left₀ r0 (by linarith) 2
    have b := mul_le_mul_of_nonneg_right a (sq_nonneg θ)
    have c : (r + 1) ^ 2 * θ ^ 2 = 1 / 4 := by
      rw [hθ]
      field_simp
      ring
    rw [e]
    linarith
  have tail : ∀ y : ℝ, (productLaw ν).real {η | y ≤ walkSup ν R η}
      ≤ 6 * Real.exp (-θ * y) := by
    intro y
    refine (walkSup_tail ν R θ0.le θ1).trans ?_
    rw [Real.exp_add]
    have a : Real.exp ((R : ℝ) * θ ^ 2) ≤ 3 / 2 := by
      refine (Real.exp_le_exp.2 sq).trans ?_
      have := Real.abs_exp_sub_one_sub_id_le (x := 1 / 4) (by norm_num)
      have := (abs_le.1 this).2
      norm_num at this ⊢
      linarith
    have := mul_le_mul_of_nonneg_left a (Real.exp_pos (-θ * y)).le
    linarith
  have neg : -θ < 0 := by linarith
  have int : IntegrableOn (fun y => 6 * Real.exp (-θ * y)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi neg 0).const_mul 6
  rw [(integrable_walkSup ν R).integral_eq_integral_meas_le
    (ae_of_all _ fun η => walkSup_nonneg ν R η)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun y => measureReal_nonneg) int
    (ae_of_all _ tail)).trans ?_
  rw [integral_const_mul, integral_exp_mul_Ioi neg 0, mul_zero, Real.exp_zero]
  have e : 6 * (-1 / -θ) = 12 * (r + 1) := by
    rw [neg_div_neg_eq, hθ]
    field_simp
    ring
  exact e.le

/-- Almost surely there are `k` particles in a bounded stretch below `v`. -/
theorem ae_exists_parts (hm : |meanStep ν| ≤ 1 / 2) (v : ℤ) {k : ℕ} (hk : 0 < k) :
    ∀ᵐ η ∂(productLaw ν), ∃ y < v, parts η y v = k := by
  have main : ∀ᵐ η ∂(productLaw ν), ∃ N : ℕ, k ≤ parts η (v - N) v := by
    rw [ae_iff]
    have bound : ∀ N : ℕ, (productLaw ν) {η | ¬ ∃ N : ℕ, k ≤ parts η (v - N) v}
        ≤ ENNReal.ofReal (2 * Real.exp (k / 2) * Real.exp (-(1 / 16)) ^ N) := by
      intro N
      have sub : {η : Config | ¬ ∃ N : ℕ, k ≤ parts η (v - N) v}
          ⊆ {η | ∃ j ≤ N, (N : ℝ) / 2 - 2 * k ≤ |devBack ν η v j|} := by
        intro η h
        refine ⟨N, le_rfl, ?_⟩
        have p : parts η (v - N) v < k := not_le.1 fun c => h ⟨N, c⟩
        have le : v - (N : ℤ) ≤ v := by omega
        have d := heightAt_sub 0 (η, 0) le
        have tot := parts_add_holes η le
        have l := heightAt_left ν 0 η v N
        have dz : (heightAt 0 (η, 0) v : ℝ) - heightAt 0 (η, 0) (v - N)
            = N - 2 * parts η (v - N) v := by
          have : heightAt 0 (η, 0) v - heightAt 0 (η, 0) (v - N)
              = (N : ℤ) - 2 * parts η (v - N) v := by
            change _ = (holes η (v - N) v : ℤ) - parts η (v - N) v at d
            omega
          exact_mod_cast this
        have pr : (parts η (v - N) v : ℝ) ≤ k := by exact_mod_cast p.le
        have mm := mul_le_mul_of_nonneg_left (abs_le.1 hm).2 (Nat.cast_nonneg (α := ℝ) N)
        refine le_trans ?_ (le_abs_self _)
        linarith
      refine (measure_mono sub).trans ((walk_left ν v N (θ := 1 / 4) (by norm_num)
        (by norm_num)).trans_eq ?_)
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 3
      ring
    have lim : Filter.Tendsto (fun N : ℕ =>
        ENNReal.ofReal (2 * Real.exp (k / 2) * Real.exp (-(1 / 16)) ^ N)) Filter.atTop
        (nhds (ENNReal.ofReal 0)) := by
      refine ENNReal.tendsto_ofReal ?_
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-(1 / 16))).le
        (Real.exp_lt_one_iff.2 (by norm_num))).const_mul (2 * Real.exp (k / 2))
      rwa [mul_zero] at this
    rw [ENNReal.ofReal_zero] at lim
    exact le_antisymm (ge_of_tendsto' lim bound) zero_le
  filter_upwards [main] with η h
  obtain ⟨N, hN⟩ := h
  obtain ⟨y, hy, hb⟩ := Int.exists_greatest_of_bdd (P := fun y => y < v ∧ k ≤ parts η y v)
    ⟨v, fun z hz => hz.1.le⟩ ⟨v - N, by
      refine ⟨?_, hN⟩
      rcases Nat.eq_zero_or_pos N with c | c
      · subst c
        simp [parts] at hN
        omega
      · omega, hN⟩
  refine ⟨y, hy.1, le_antisymm ?_ hy.2⟩
  have step : parts η y v = parts η y (y + 1) + parts η (y + 1) v :=
    parts_split η (by omega) (by omega)
  have one : parts η y (y + 1) ≤ 1 := by
    have := parts_le η (show y ≤ y + 1 by omega)
    omega
  have next : parts η (y + 1) v < k := by
    by_contra c
    rw [not_lt] at c
    rcases eq_or_lt_of_le (show y + 1 ≤ v by omega) with h | h
    · rw [h] at c
      simp [parts] at c
      omega
    · have := hb (y + 1) ⟨h, c⟩
      omega
  omega

end FiniteRangeExclusion.Tasep
