/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Chapter 4, §7: a sum of many independent terms is spread out

The proof of Theorem 7.1 needs the bound `P(|S| ≤ K) ≤ C max(K, ρ/v) / √(kv)` for a sum `S` of `k`
independent terms with the same law, of variance `v` and third absolute central moment `ρ`. It
follows from the decay of the characteristic function, without the theorem of Berry and Esseen.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Real

namespace ProximityRoutesKPZ
namespace Ch4

/-- The cubic bound for the cosine. -/
lemma cos_le_cubic (y : ℝ) : cos y ≤ 1 - y ^ 2 / 2 + |y| ^ 3 / 6 := by
  have key : ∀ y : ℝ, 0 ≤ y → cos y ≤ 1 - y ^ 2 / 2 + y ^ 3 / 6 := by
    have d2 : ∀ y : ℝ, HasDerivAt (fun y => -y + y ^ 2 / 2 + sin y) (-1 + y + cos y) y := by
      intro y
      have h := (((hasDerivAt_id y).neg).add ((hasDerivAt_pow 2 y).div_const 2)).add
        (hasDerivAt_sin y)
      refine h.congr_deriv ?_
      norm_num
    have m2 : MonotoneOn (fun y : ℝ => -y + y ^ 2 / 2 + sin y) (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x _ => (d2 x).continuousAt.continuousWithinAt)
        (fun x _ => (d2 x).hasDerivWithinAt) fun y hy => ?_
      rw [interior_Ici] at hy
      have p : 0 ≤ y := le_of_lt hy
      have h := lipschitzWith_cos.dist_le_mul 0 y
      rw [cos_zero, dist_eq, dist_eq, NNReal.coe_one, one_mul, zero_sub, abs_neg,
        abs_of_nonneg p] at h
      have h1 := (le_abs_self _).trans h
      linarith
    intro y hy
    have d1 : ∀ y : ℝ, HasDerivAt (fun y => 1 - y ^ 2 / 2 + y ^ 3 / 6 - cos y)
        (-y + y ^ 2 / 2 + sin y) y := by
      intro y
      have h := ((((hasDerivAt_const y (1 : ℝ))).sub ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 3 y).div_const 6)).sub (hasDerivAt_cos y)
      refine h.congr_deriv ?_
      norm_num
      ring
    have m1 : MonotoneOn (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 3 / 6 - cos y) (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x _ => (d1 x).continuousAt.continuousWithinAt)
        (fun x _ => (d1 x).hasDerivWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      have k := m2 self_mem_Ici (le_of_lt hx : (0 : ℝ) ≤ x) (le_of_lt hx)
      simp only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        add_zero, sin_zero] at k
      exact k
    have k := m1 self_mem_Ici hy hy
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      add_zero, cos_zero, sub_self] at k
    linarith
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
    exact key y h
  · have k := key (-y) (neg_nonneg.2 h)
    rw [cos_neg, neg_sq] at k
    rwa [abs_of_nonpos h]

section

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]

lemma integrable_cos_comp {X : α → ℝ} (hX : Measurable X) : Integrable (fun a => cos (X a)) ν :=
  Integrable.of_bound (continuous_cos.measurable.comp hX).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun a => by
      rw [norm_eq_abs]
      exact abs_cos_le_one _)

lemma integrable_sin_comp {X : α → ℝ} (hX : Measurable X) : Integrable (fun a => sin (X a)) ν :=
  Integrable.of_bound (continuous_sin.measurable.comp hX).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun a => by
      rw [norm_eq_abs]
      exact abs_sin_le_one _)

/-- The mean of the cosine of a difference is a sum of squares. -/
lemma cos_diff {X : α → ℝ} (hX : Measurable X) (t : ℝ) :
    ∫ p, cos (t * (X p.1 - X p.2)) ∂(ν.prod ν)
      = (∫ a, cos (t * X a) ∂ν) ^ 2 + (∫ a, sin (t * X a) ∂ν) ^ 2 := by
  have c := integrable_cos_comp (ν := ν) (hX.const_mul t)
  have s := integrable_sin_comp (ν := ν) (hX.const_mul t)
  have e : ∀ p : α × α, cos (t * (X p.1 - X p.2))
      = cos (t * X p.1) * cos (t * X p.2) + sin (t * X p.1) * sin (t * X p.2) := by
    intro p
    rw [mul_sub, cos_sub]
  simp only [e]
  rw [integral_add (c.mul_prod c) (s.mul_prod s),
    integral_prod_mul (fun a => cos (t * X a)) (fun a => cos (t * X a)),
    integral_prod_mul (fun a => sin (t * X a)) (fun a => sin (t * X a)), sq, sq]

end

/-- The uniform law on the unit interval. -/
noncomputable def unif : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unif :=
  ⟨by rw [unif, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

/-- The kernel, which is nonnegative with a nonnegative transform. -/
noncomputable def kern (x : ℝ) : ℝ := ∫ p, cos (x * (p.1 - p.2)) ∂(unif.prod unif)

lemma kern_nonneg (x : ℝ) : 0 ≤ kern x := by
  unfold kern
  rw [cos_diff (ν := unif) (X := fun a => a) measurable_id]
  positivity

lemma half_le_kern {x : ℝ} (hx : |x| ≤ 1) : 1 / 2 ≤ kern x := by
  have m : ∀ᵐ a ∂unif, a ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have m2 : ∀ᵐ p ∂(unif.prod unif), p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
    have a := (Measure.quasiMeasurePreserving_fst (μ := unif) (ν := unif)).ae m
    have b := (Measure.quasiMeasurePreserving_snd (μ := unif) (ν := unif)).ae m
    filter_upwards [a, b] with p h1 h2
    exact ⟨h1, h2⟩
  have i : Integrable (fun p : ℝ × ℝ => cos (x * (p.1 - p.2))) (unif.prod unif) :=
    integrable_cos_comp (by fun_prop)
  have le : ∫ _p : ℝ × ℝ, (1 / 2 : ℝ) ∂(unif.prod unif) ≤ kern x := by
    refine integral_mono_ae (integrable_const _) i ?_
    filter_upwards [m2] with p hp
    have d : |p.1 - p.2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    have y : |x * (p.1 - p.2)| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ hx (abs_nonneg _) d
    have k := one_sub_sq_div_two_le_cos (x := x * (p.1 - p.2))
    have s : (x * (p.1 - p.2)) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 y
    linarith
  simpa using le

section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {k : ℕ}

/-- The sum of the terms. -/
noncomputable def total (x : Fin k → ℝ) : ℝ := ∑ i, x i

lemma measurable_total : Measurable (total (k := k)) :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply i

/-- The transform of the sum is at most a power of that of one term. -/
lemma cos_total_le (t : ℝ) :
    ∫ x, cos (t * total x) ∂(Measure.pi fun _ : Fin k => ν)
      ≤ √((∫ a, cos (t * a) ∂ν) ^ 2 + (∫ a, sin (t * a) ∂ν) ^ 2) ^ k := by
  set Pm : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => ν with hPm
  set f : ℝ → ℂ := fun a => Complex.exp ((t * a : ℝ) * Complex.I) with hf
  have nf : ∀ y : ℝ, ‖Complex.exp ((y : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have fi : Integrable f ν := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun a => ?_)
    exact (nf _).le
  have Fi : Integrable (fun x : Fin k → ℝ => ∏ i, f (x i)) Pm := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
    · refine Measurable.aestronglyMeasurable (Finset.measurable_prod _ fun i _ => ?_)
      have : Measurable f := by fun_prop
      exact this.comp (measurable_pi_apply i)
    · rw [norm_prod]
      refine le_of_eq (Finset.prod_eq_one fun i _ => nf _)
  have prod : ∀ x : Fin k → ℝ, ∏ i, f (x i)
      = Complex.exp ((t * total x : ℝ) * Complex.I) := by
    intro x
    simp only [hf]
    rw [← Complex.exp_sum, ← Finset.sum_mul]
    unfold total
    push_cast
    rw [Finset.mul_sum]
  have re : ∫ x, cos (t * total x) ∂Pm = (∫ x, ∏ i, f (x i) ∂Pm).re := by
    have h := integral_re Fi
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [prod, Complex.exp_ofReal_mul_I_re]
  have pw : ∫ x, ∏ i, f (x i) ∂Pm = (∫ a, f a ∂ν) ^ k := by
    have h := integral_fintype_prod_eq_pow (ι := Fin k) (μ := ν) f
    rw [Fintype.card_fin] at h
    exact h
  have re1 : (∫ a, f a ∂ν).re = ∫ a, cos (t * a) ∂ν := by
    have h := integral_re fi
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    simp only [hf, Complex.exp_ofReal_mul_I_re]
  have im1 : (∫ a, f a ∂ν).im = ∫ a, sin (t * a) ∂ν := by
    have h := integral_im fi
    simp only [RCLike.im_to_complex] at h
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    simp only [hf, Complex.exp_ofReal_mul_I_im]
  rw [re, pw]
  refine (Complex.re_le_norm _).trans (le_of_eq ?_)
  rw [norm_pow, Complex.norm_def, Complex.normSq_apply, re1, im1, sq, sq]

/-- The decay of the transform of one term near zero. -/
lemma transform_sq_le {m v ρ : ℝ} (h3 : Integrable (fun a => |a - m| ^ 3) ν)
    (hm : ∫ a, a ∂ν = m) (hv : ∫ a, (a - m) ^ 2 ∂ν = v) (hρ : ∫ a, |a - m| ^ 3 ∂ν = ρ)
    (t : ℝ) :
    (∫ a, cos (t * a) ∂ν) ^ 2 + (∫ a, sin (t * a) ∂ν) ^ 2
      ≤ 1 - t ^ 2 * v + 4 / 3 * |t| ^ 3 * ρ := by
  have bound : ∀ a : ℝ, |a - m| ≤ 1 + |a - m| ^ 3 ∧ (a - m) ^ 2 ≤ 1 + |a - m| ^ 3 := by
    intro a
    have y := abs_nonneg (a - m)
    rw [← sq_abs (a - m)]
    rcases le_total |a - m| 1 with h | h
    · exact ⟨by linarith [pow_nonneg y 3],
        by linarith [pow_le_one₀ (n := 2) y h, pow_nonneg y 3]⟩
    · have a1 := le_self_pow₀ h (show (3 : ℕ) ≠ 0 by norm_num)
      have a2 := pow_le_pow_right₀ h (show 2 ≤ 3 by norm_num)
      exact ⟨by linarith, by linarith⟩
  have i0 : Integrable (fun a : ℝ => 1 + |a - m| ^ 3) ν := (integrable_const 1).add h3
  have i1 : Integrable (fun a : ℝ => a - m) ν := by
    refine i0.mono' (by fun_prop) (Filter.Eventually.of_forall fun a => ?_)
    rw [norm_eq_abs]
    exact (bound a).1
  have i2 : Integrable (fun a : ℝ => (a - m) ^ 2) ν := by
    refine i0.mono' (by fun_prop) (Filter.Eventually.of_forall fun a => ?_)
    rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (bound a).2
  have z : ∫ a, (a - m) ∂ν = 0 := by
    have ia : Integrable (fun a : ℝ => a) ν := by
      refine (i1.add (integrable_const m)).congr (Filter.Eventually.of_forall fun a => ?_)
      simp
    rw [integral_sub ia (integrable_const m), hm, integral_const, probReal_univ, one_smul,
      sub_self]
  set Pm := ν.prod ν with hPm
  have q1 : Integrable (fun p : ℝ × ℝ => (p.1 - m) ^ 2) Pm := i2.comp_fst ν
  have q2 : Integrable (fun p : ℝ × ℝ => (p.2 - m) ^ 2) Pm := i2.comp_snd ν
  have q3 : Integrable (fun p : ℝ × ℝ => (p.1 - m) * (p.2 - m)) Pm := i1.mul_prod i1
  have r1 : Integrable (fun p : ℝ × ℝ => |p.1 - m| ^ 3) Pm := h3.comp_fst ν
  have r2 : Integrable (fun p : ℝ × ℝ => |p.2 - m| ^ 3) Pm := h3.comp_snd ν
  have c0 : Integrable (fun p : ℝ × ℝ => cos (t * (p.1 - p.2))) Pm :=
    integrable_cos_comp (by fun_prop)
  set G : ℝ × ℝ → ℝ := fun p => 1
    - t ^ 2 / 2 * ((p.1 - m) ^ 2 + (p.2 - m) ^ 2 - 2 * ((p.1 - m) * (p.2 - m)))
    + |t| ^ 3 * (2 / 3) * (|p.1 - m| ^ 3 + |p.2 - m| ^ 3) with hG
  have qq : Integrable (fun p : ℝ × ℝ =>
      (p.1 - m) ^ 2 + (p.2 - m) ^ 2 - 2 * ((p.1 - m) * (p.2 - m))) Pm :=
    (q1.add q2).sub (q3.const_mul 2)
  have Gi1 : Integrable (fun p : ℝ × ℝ => 1
      - t ^ 2 / 2 * ((p.1 - m) ^ 2 + (p.2 - m) ^ 2 - 2 * ((p.1 - m) * (p.2 - m)))) Pm :=
    (integrable_const 1).sub (qq.const_mul _)
  have Gi2 : Integrable (fun p : ℝ × ℝ =>
      |t| ^ 3 * (2 / 3) * (|p.1 - m| ^ 3 + |p.2 - m| ^ 3)) Pm := (r1.add r2).const_mul _
  have Gi : Integrable G Pm := Gi1.add Gi2
  have le : ∀ p : ℝ × ℝ, cos (t * (p.1 - p.2)) ≤ G p := by
    intro p
    have k := cos_le_cubic (t * (p.1 - p.2))
    have e : p.1 - p.2 = (p.1 - m) - (p.2 - m) := by ring
    have c : |p.1 - p.2| ^ 3 ≤ 4 * (|p.1 - m| ^ 3 + |p.2 - m| ^ 3) := by
      have a0 := abs_nonneg (p.1 - m)
      have b0 := abs_nonneg (p.2 - m)
      have tri : |p.1 - p.2| ≤ |p.1 - m| + |p.2 - m| := by
        rw [e]
        exact abs_sub _ _
      refine (pow_le_pow_left₀ (abs_nonneg _) tri 3).trans ?_
      nlinarith [mul_nonneg (add_nonneg a0 b0) (sq_nonneg (|p.1 - m| - |p.2 - m|))]
    have c' := mul_le_mul_of_nonneg_left c (pow_nonneg (abs_nonneg t) 3)
    have sqe : (t * (p.1 - p.2)) ^ 2
        = t ^ 2 * ((p.1 - m) ^ 2 + (p.2 - m) ^ 2 - 2 * ((p.1 - m) * (p.2 - m))) := by
      rw [e]
      ring
    rw [abs_mul, mul_pow |t|, sqe] at k
    rw [hG]
    dsimp only
    linarith
  have mono := integral_mono c0 Gi le
  rw [cos_diff (ν := ν) (X := fun a => a) measurable_id] at mono
  refine mono.trans (le_of_eq ?_)
  have e1 : ∫ p, (p.1 - m) ^ 2 ∂Pm = v := by
    rw [hPm, integral_fun_fst (fun a : ℝ => (a - m) ^ 2), probReal_univ, one_smul, hv]
  have e2 : ∫ p, (p.2 - m) ^ 2 ∂Pm = v := by
    rw [hPm, integral_fun_snd (fun a : ℝ => (a - m) ^ 2), probReal_univ, one_smul, hv]
  have e3 : ∫ p, (p.1 - m) * (p.2 - m) ∂Pm = 0 := by
    rw [hPm, integral_prod_mul (fun a : ℝ => a - m) (fun a : ℝ => a - m), z, mul_zero]
  have e4 : ∫ p, |p.1 - m| ^ 3 ∂Pm = ρ := by
    rw [hPm, integral_fun_fst (fun a : ℝ => |a - m| ^ 3), probReal_univ, one_smul, hρ]
  have e5 : ∫ p, |p.2 - m| ^ 3 ∂Pm = ρ := by
    rw [hPm, integral_fun_snd (fun a : ℝ => |a - m| ^ 3), probReal_univ, one_smul, hρ]
  have q12 : Integrable (fun p : ℝ × ℝ => (p.1 - m) ^ 2 + (p.2 - m) ^ 2) Pm := q1.add q2
  have q32 : Integrable (fun p : ℝ × ℝ => 2 * ((p.1 - m) * (p.2 - m))) Pm := q3.const_mul 2
  rw [hG]
  rw [integral_add Gi1 Gi2, integral_sub (integrable_const 1) (qq.const_mul _),
    integral_const_mul, integral_const_mul, integral_sub q12 q32, integral_add q1 q2,
    integral_const_mul, integral_add r1 r2, e1, e2, e3, e4, e5, integral_const, probReal_univ,
    one_smul]
  ring

/-- **A sum of independent terms is spread out.** -/
theorem spread {m v ρ K : ℝ} (h3 : Integrable (fun a => |a - m| ^ 3) ν)
    (hm : ∫ a, a ∂ν = m) (hv : ∫ a, (a - m) ^ 2 ∂ν = v) (hρ : ∫ a, |a - m| ^ 3 ∂ν = ρ)
    (v0 : 0 < v) (ρ0 : 0 < ρ) (k0 : 0 < k) :
    (Measure.pi fun _ : Fin k => ν).real {x | |total x| ≤ K}
      ≤ 4 * √π * max K (8 * ρ / (3 * v)) / √(k * v) := by
  set Pm : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => ν with hPm
  set w : ℝ := max K (8 * ρ / (3 * v)) with hw
  have w0 : 0 < w := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have kR : (0 : ℝ) < k := by exact_mod_cast k0
  set c : ℝ := k * v / (4 * w ^ 2) with hc
  have c0 : 0 < c := by positivity
  have mt := measurable_total (k := k)
  set U := unif.prod unif with hU
  set H : (Fin k → ℝ) × (ℝ × ℝ) → ℝ := fun z => cos (total z.1 / w * (z.2.1 - z.2.2)) with hH
  have Hm : Measurable H := by
    refine continuous_cos.measurable.comp (((mt.comp measurable_fst).div_const w).mul ?_)
    exact (measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)
  have Hi : Integrable H (Pm.prod U) := integrable_cos_comp (by
    refine ((mt.comp measurable_fst).div_const w).mul ?_
    exact (measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd))
  have gi : Integrable (fun x => kern (total x / w)) Pm := Hi.integral_prod_left
  -- the probability is at most twice the mean of the kernel
  have step1 : Pm.real {x | |total x| ≤ K} ≤ 2 * ∫ x, kern (total x / w) ∂Pm := by
    have S : MeasurableSet {x : Fin k → ℝ | |total x| ≤ K} :=
      measurableSet_le mt.abs measurable_const
    have le : ∫ x, Set.indicator {x : Fin k → ℝ | |total x| ≤ K} (fun _ => (1 / 2 : ℝ)) x ∂Pm
        ≤ ∫ x, kern (total x / w) ∂Pm := by
      refine integral_mono ((integrable_const _).indicator S) gi fun x => ?_
      by_cases h : x ∈ {x : Fin k → ℝ | |total x| ≤ K}
      · rw [indicator_of_mem h]
        refine half_le_kern ?_
        rw [abs_div, abs_of_pos w0, div_le_one w0]
        exact le_trans h (le_max_left _ _)
      · rw [indicator_of_notMem h]
        exact kern_nonneg _
    rw [integral_indicator_const _ S, smul_eq_mul] at le
    linarith
  -- the mean of the kernel
  have step2 : ∫ x, kern (total x / w) ∂Pm ≤ √(π / c) := by
    have swap : ∫ x, kern (total x / w) ∂Pm = ∫ p, ∫ x, H (x, p) ∂Pm ∂U :=
      integral_integral_swap (f := fun x p => H (x, p)) Hi
    have inner : ∀ p : ℝ × ℝ, ∫ x, H (x, p) ∂Pm
        ≤ (if |p.1 - p.2| ≤ 1 then exp (-c * (p.2 - p.1) ^ 2) else 1) := by
      intro p
      split
      swap
      · have le : ∫ x, H (x, p) ∂Pm ≤ ∫ _x, (1 : ℝ) ∂Pm := by
          refine integral_mono ?_ (integrable_const _) fun x => cos_le_one _
          exact integrable_cos_comp (X := fun x => total x / w * (p.1 - p.2))
            ((mt.div_const w).mul_const _)
        simpa using le
      rename_i d
      set t : ℝ := (p.1 - p.2) / w with ht
      have e : ∀ x : Fin k → ℝ, H (x, p) = cos (t * total x) := by
        intro x
        rw [hH, ht]
        dsimp only
        congr 1
        ring
      simp only [e]
      refine (cos_total_le t).trans ?_
      have tT : |t| ≤ 3 * v / (8 * ρ) := by
        have a : |t| ≤ 1 / w := by
          rw [ht, abs_div, abs_of_pos w0]
          exact div_le_div_of_nonneg_right d w0.le
        have b : 1 / w ≤ 1 / (8 * ρ / (3 * v)) :=
          one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
        rw [one_div_div] at b
        exact a.trans b
      have dec := transform_sq_le (ν := ν) h3 hm hv hρ t
      have cub : 4 / 3 * |t| ^ 3 * ρ ≤ t ^ 2 * v / 2 := by
        have a := mul_le_mul_of_nonneg_left tT (show 0 ≤ 4 / 3 * ρ * t ^ 2 by positivity)
        have e1 : 4 / 3 * ρ * t ^ 2 * (3 * v / (8 * ρ)) = t ^ 2 * v / 2 := by
          field_simp
          ring
        have e2 : 4 / 3 * |t| ^ 3 * ρ = 4 / 3 * ρ * t ^ 2 * |t| := by
          rw [← sq_abs t]
          ring
        linarith
      have sq : (∫ a, cos (t * a) ∂ν) ^ 2 + (∫ a, sin (t * a) ∂ν) ^ 2
          ≤ exp (-(t ^ 2 * v / 2)) := by
        have x := add_one_le_exp (-(t ^ 2 * v / 2))
        linarith
      have root : √((∫ a, cos (t * a) ∂ν) ^ 2 + (∫ a, sin (t * a) ∂ν) ^ 2)
          ≤ exp (-(t ^ 2 * v / 4)) := by
        refine (sqrt_le_sqrt sq).trans (le_of_eq ?_)
        rw [← exp_half]
        congr 1
        ring
      refine (pow_le_pow_left₀ (sqrt_nonneg _) root k).trans (le_of_eq ?_)
      rw [← exp_nat_mul]
      congr 1
      rw [ht, hc]
      field_simp
      ring
    have m : ∀ᵐ a ∂unif, a ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    have gauss : Integrable (fun p : ℝ × ℝ => exp (-c * (p.2 - p.1) ^ 2)) U := by
      refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff, neg_mul, neg_nonpos]
      positivity
    have i1 : Integrable (fun p => ∫ x, H (x, p) ∂Pm) U := Hi.integral_prod_right
    rw [swap]
    have le : ∫ p, ∫ x, H (x, p) ∂Pm ∂U ≤ ∫ p, exp (-c * (p.2 - p.1) ^ 2) ∂U := by
      refine integral_mono_ae i1 gauss ?_
      have a := (Measure.quasiMeasurePreserving_fst (μ := unif) (ν := unif)).ae m
      have b := (Measure.quasiMeasurePreserving_snd (μ := unif) (ν := unif)).ae m
      filter_upwards [a, b] with p h1 h2
      have d : |p.1 - p.2| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have := inner p
      rwa [if_pos d] at this
    refine le.trans ?_
    rw [hU, integral_prod _ gauss]
    have each : ∀ a : ℝ, ∫ b, exp (-c * (b - a) ^ 2) ∂unif ≤ √(π / c) := by
      intro a
      have int : Integrable (fun b => exp (-c * (b - a) ^ 2)) volume :=
        (integrable_exp_neg_mul_sq c0).comp_sub_right a
      have le := setIntegral_le_integral (s := Icc (0 : ℝ) 1) int
        (Filter.Eventually.of_forall fun b => (exp_pos _).le)
      refine le.trans (le_of_eq ?_)
      rw [integral_sub_right_eq_self (fun b => exp (-c * b ^ 2)) a, integral_gaussian]
    have fin : ∫ a, ∫ b, exp (-c * (b - a) ^ 2) ∂unif ∂unif ≤ ∫ _a : ℝ, √(π / c) ∂unif :=
      integral_mono gauss.integral_prod_left (integrable_const _) each
    simpa using fin
  have value : √(π / c) = 2 * √π * w / √(k * v) := by
    have e : π / c = (2 * w) ^ 2 * π / (k * v) := by
      rw [hc]
      field_simp
      ring
    rw [e, sqrt_div (by positivity), sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
    ring
  have e : 4 * √π * w / √(k * v) = 2 * (2 * √π * w / √(k * v)) := by ring
  rw [e, ← value]
  exact step1.trans (mul_le_mul_of_nonneg_left step2 zero_le_two)

end

end Ch4
end ProximityRoutesKPZ
