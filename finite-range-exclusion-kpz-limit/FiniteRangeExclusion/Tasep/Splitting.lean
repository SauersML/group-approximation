/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.ShiftAdjoint
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Splitting Brownian scattering at an intermediate time

For a Gaussian walk started from Lebesgue measure, with barriers before and after the time `0`,
the scattering operator splits at the time `0`: the part before is reversed.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace FiniteRangeExclusion.Tasep

theorem integrable_exp_neg_abs_half' : Integrable fun a : ℝ => Real.exp (-|a| / 2) := by
  have h1 : IntegrableOn (fun a : ℝ => Real.exp (-|a| / 2)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic (a := 1 / 2) (by norm_num) 0).congr_fun (fun a ha => ?_)
      measurableSet_Iic
    simp only [abs_of_nonpos (mem_Iic.1 ha)]
    congr 1
    ring
  have h2 : IntegrableOn (fun a : ℝ => Real.exp (-|a| / 2)) (Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 (b := 1 / 2) (by norm_num)).congr_fun (fun a ha => ?_)
      measurableSet_Ioi
    simp only [abs_of_pos (mem_Ioi.1 ha)]
    congr 1
    ring
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h1.union h2

theorem abs_Afun_eq {r : ℝ} (hr : 0 < r) (t : ℝ) (m : ℕ) (x : ℤ) :
    |Afun t m x| = ‖core (m + 1) (-x - (m + 1 : ℕ)) t r‖ := by
  rw [← Afun_eq_core hr t m x, Complex.norm_real, Real.norm_eq_abs]

/-- At most exponential growth. -/
structure ExpGrowth (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  bound : ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ v, |f v| ≤ C * Real.exp (M * |v|)

/-- Exponential growth at most, and smaller than every exponential on the left. -/
structure LeftSmall (f : ℝ → ℝ) : Prop extends ExpGrowth f where
  left : ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, ∀ v ≤ 0, |f v| ≤ C * Real.exp (K * v)

/-- Smaller than every exponential on both sides. -/
structure ExpSmall (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  bound : ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧ ∀ v, |f v| ≤ C * Real.exp (-(K * |v|))

theorem ExpSmall.expGrowth {f : ℝ → ℝ} (hf : ExpSmall f) : ExpGrowth f := by
  obtain ⟨C, hC, h⟩ := hf.bound 0 le_rfl
  refine ⟨hf.measurable, C, 0, hC, le_rfl, fun v => ?_⟩
  simpa using h v

theorem ExpSmall.add {f g : ℝ → ℝ} (hf : ExpSmall f) (hg : ExpSmall g) :
    ExpSmall fun v => f v + g v := by
  refine ⟨hf.measurable.add hg.measurable, fun K hK => ?_⟩
  obtain ⟨C, hC, h⟩ := hf.bound K hK
  obtain ⟨D, hD, h'⟩ := hg.bound K hK
  refine ⟨C + D, add_nonneg hC hD, fun v => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h v) (h' v))

theorem ExpGrowth.indicator {f : ℝ → ℝ} (hf : ExpGrowth f) {s : Set ℝ} (hs : MeasurableSet s) :
    ExpGrowth (s.indicator f) := by
  obtain ⟨C, M, hC, hM, h⟩ := hf.bound
  refine ⟨hf.measurable.indicator hs, C, M, hC, hM, fun v => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_indicator_le_norm_self _ _).trans (h v)

theorem LeftSmall.indicator {f : ℝ → ℝ} (hf : LeftSmall f) {s : Set ℝ} (hs : MeasurableSet s) :
    LeftSmall (s.indicator f) := by
  refine ⟨hf.toExpGrowth.indicator hs, fun K hK => ?_⟩
  obtain ⟨C, h⟩ := hf.left K hK
  refine ⟨C, fun v hv => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_indicator_le_norm_self _ _).trans (h v hv)

theorem ExpSmall.indicator {f : ℝ → ℝ} (hf : ExpSmall f) {s : Set ℝ} (hs : MeasurableSet s) :
    ExpSmall (s.indicator f) := by
  refine ⟨hf.measurable.indicator hs, fun K hK => ?_⟩
  obtain ⟨C, hC, h⟩ := hf.bound K hK
  refine ⟨C, hC, fun v => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_indicator_le_norm_self _ _).trans (h v)

/-- A function that is small on the left, cut off above a barrier, is small. -/
theorem LeftSmall.indicator_Iic {f : ℝ → ℝ} (hf : LeftSmall f) (b : ℝ) :
    ExpSmall ((Iic b).indicator f) := by
  refine ⟨hf.measurable.indicator measurableSet_Iic, fun K hK => ?_⟩
  obtain ⟨C, h⟩ := hf.left K hK
  obtain ⟨D, M, hD, hM, h'⟩ := hf.bound
  set E : ℝ := D * Real.exp ((M + K) * |b|) with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨max C 0 + E, add_nonneg (le_max_right _ _) hE0, fun v => ?_⟩
  have hpos : 0 ≤ (max C 0 + E) * Real.exp (-(K * |v|)) :=
    mul_nonneg (add_nonneg (le_max_right _ _) hE0) (Real.exp_nonneg _)
  by_cases hv : v ∈ Iic b
  swap
  · rwa [indicator_of_notMem hv, abs_zero]
  rw [indicator_of_mem hv]
  rcases le_or_gt v 0 with h0 | h0
  · have e : K * v = -(K * |v|) := by rw [abs_of_nonpos h0]; ring
    refine (h v h0).trans ?_
    rw [e]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_add_of_nonneg_right hE0))
      (Real.exp_nonneg _)
  · have hvb : |v| ≤ |b| := by
      rw [abs_of_pos h0]
      exact le_trans hv (le_abs_self b)
    have h1 : |f v| ≤ E * Real.exp (-(K * |v|)) := by
      refine (h' v).trans ?_
      rw [hE, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD
      have := mul_le_mul_of_nonneg_left hvb (add_nonneg hM hK)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (le_max_right _ _))
      (Real.exp_nonneg _))

section Shift

variable (s : ℝ≥0) (c : ℝ)

/-- One step of the walk. -/
noncomputable def shift (f : ℝ → ℝ) (v : ℝ) : ℝ := ∫ z, f (v + c * z) ∂(gaussianReal 0 s)

theorem integrable_exp_abs_gaussianReal (M : ℝ) :
    Integrable (fun z => Real.exp (M * |z|)) (gaussianReal 0 s) := by
  refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := s) |M|).add
    (integrable_exp_mul_gaussianReal (μ := 0) (v := s) (-|M|))).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, Pi.add_apply]
  have h1 : M * |z| ≤ |M| * |z| := mul_le_mul_of_nonneg_right (le_abs_self M) (abs_nonneg z)
  rcases abs_cases z with ⟨e, _⟩ | ⟨e, _⟩
  · refine le_trans (Real.exp_le_exp.2 (h1.trans_eq (by rw [e]))) ?_
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · refine le_trans (Real.exp_le_exp.2 (h1.trans_eq (by rw [e]; ring : _ = -|M| * z))) ?_
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

variable {s c}

theorem ExpGrowth.integrable_shift {f : ℝ → ℝ} (hf : ExpGrowth f) (v : ℝ) :
    Integrable (fun z => f (v + c * z)) (gaussianReal 0 s) := by
  obtain ⟨C, M, hC, hM, h⟩ := hf.bound
  refine ((integrable_exp_abs_gaussianReal s (M * |c|)).const_mul (C * Real.exp (M * |v|))).mono'
    (hf.measurable.comp (measurable_const.add
      (measurable_const.mul measurable_id))).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  refine (h _).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have := mul_le_mul_of_nonneg_left (abs_add_le v (c * z)) hM
  rw [abs_mul] at this
  linarith

theorem measurable_shift {f : ℝ → ℝ} (hf : Measurable f) : Measurable (shift s c f) := by
  have h : Measurable fun p : ℝ × ℝ => f (p.1 + c * p.2) :=
    hf.comp (measurable_fst.add (measurable_const.mul measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 s)).measurable

/-- The basic estimate for a step. -/
theorem abs_shift_le {f : ℝ → ℝ} {v B N : ℝ}
    (h : ∀ z, |f (v + c * z)| ≤ B * Real.exp (N * |z|)) :
    |shift s c f v| ≤ B * ∫ z, Real.exp (N * |z|) ∂(gaussianReal 0 s) := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ((integrable_exp_abs_gaussianReal s N).const_mul B)
    (ae_of_all _ fun z => h z)

theorem ExpGrowth.shift {f : ℝ → ℝ} (hf : ExpGrowth f) : ExpGrowth (shift s c f) := by
  obtain ⟨C, M, hC, hM, h⟩ := hf.bound
  refine ⟨measurable_shift hf.measurable,
    C * ∫ z, Real.exp (M * |c| * |z|) ∂(gaussianReal 0 s), M,
    mul_nonneg hC (integral_nonneg fun _ => Real.exp_nonneg _), hM, fun v => ?_⟩
  rw [mul_right_comm]
  refine abs_shift_le fun z => (h _).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have := mul_le_mul_of_nonneg_left (abs_add_le v (c * z)) hM
  rw [abs_mul] at this
  linarith

theorem ExpSmall.shift {f : ℝ → ℝ} (hf : ExpSmall f) : ExpSmall (shift s c f) := by
  refine ⟨measurable_shift hf.measurable, fun K hK => ?_⟩
  obtain ⟨C, hC, h⟩ := hf.bound K hK
  refine ⟨C * ∫ z, Real.exp (K * |c| * |z|) ∂(gaussianReal 0 s),
    mul_nonneg hC (integral_nonneg fun _ => Real.exp_nonneg _), fun v => ?_⟩
  rw [mul_right_comm]
  refine abs_shift_le fun z => (h _).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have h1 : |v| - |c * z| ≤ |v + c * z| := by
    have := abs_sub_abs_le_abs_add v (c * z)
    linarith
  have := mul_le_mul_of_nonneg_left h1 hK
  rw [abs_mul] at this
  linarith

theorem LeftSmall.shift {f : ℝ → ℝ} (hf : LeftSmall f) : LeftSmall (shift s c f) := by
  refine ⟨hf.toExpGrowth.shift, fun K hK => ?_⟩
  obtain ⟨C, h⟩ := hf.left K hK
  obtain ⟨D, M, hD, hM, h'⟩ := hf.bound
  set M' : ℝ := max M K with hM'
  have hK' : K ≤ M' := le_max_right _ _
  have hMM : M ≤ M' := le_max_left _ _
  set B : ℝ := max C D with hB
  have hB0 : 0 ≤ B := hD.trans (le_max_right _ _)
  have hall : ∀ x, |f x| ≤ B * (Real.exp (K * x) + Real.exp (M' * x)) := by
    intro x
    rcases le_or_gt x 0 with hx | hx
    · refine (h x hx).trans (mul_le_mul (le_max_left _ _) ?_ (Real.exp_nonneg _) hB0)
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · refine (h' x).trans (mul_le_mul (le_max_right _ _) ?_ (Real.exp_nonneg _) hB0)
      refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_left (Real.exp_nonneg _))
      rw [abs_of_pos hx]
      exact mul_le_mul_of_nonneg_right hMM hx.le
  set I : ℝ := ∫ z, Real.exp (M' * |c| * |z|) ∂(gaussianReal 0 s) with hI
  refine ⟨2 * B * I, fun v hv => ?_⟩
  have e : 2 * B * I * Real.exp (K * v) = (2 * B * Real.exp (K * v)) * I := by ring
  rw [e]
  refine abs_shift_le fun z => (hall _).trans ?_
  have key : ∀ N, K ≤ N → N ≤ M' →
      Real.exp (N * (v + c * z)) ≤ Real.exp (K * v) * Real.exp (M' * |c| * |z|) := by
    intro N h1 h2
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : N * v ≤ K * v := mul_le_mul_of_nonpos_right h1 hv
    have h4 : N * (c * z) ≤ M' * |c| * |z| := by
      rw [mul_assoc, ← abs_mul]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (hK.trans h1)).trans
        (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    rw [mul_add]
    exact add_le_add h3 h4
  have := mul_le_mul_of_nonneg_left (add_le_add (key K le_rfl hK') (key M' hK' le_rfl)) hB0
  exact this.trans_eq (by ring)

theorem ExpSmall.integrable_mul {f g : ℝ → ℝ} (hf : ExpSmall f) (hg : ExpGrowth g) :
    Integrable fun v => f v * g v := by
  obtain ⟨D, M, hD, hM, h'⟩ := hg.bound
  obtain ⟨C, hC, h⟩ := hf.bound (M + 1) (by linarith)
  have hI : Integrable fun v : ℝ => Real.exp (-|v|) := by
    have h1 := (integrable_exp_neg_abs_half'.const_mul (1 : ℝ))
    refine h1.mono' (Real.continuous_exp.comp continuous_abs.neg).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, one_mul]
    exact Real.exp_le_exp.2 (by linarith [abs_nonneg v])
  refine (hI.const_mul (C * D)).mono' (hf.measurable.mul hg.measurable).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_mul (h v) (h' v) (abs_nonneg _) (mul_nonneg hC (Real.exp_nonneg _))).trans_eq ?_
  have e : Real.exp (-((M + 1) * |v|)) * Real.exp (M * |v|) = Real.exp (-|v|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linear_combination (C * D) * e

/-- The step is symmetric, if one of the two functions is small. -/
theorem integral_mul_shift {f g : ℝ → ℝ} (hf : ExpGrowth f) (hg : ExpGrowth g)
    (h : ExpSmall f ∨ ExpSmall g) :
    ∫ v, f v * shift s c g v = ∫ w, shift s c f w * g w := by
  have hI : Integrable fun v : ℝ => Real.exp (-|v|) := by
    refine integrable_exp_neg_abs_half'.mono'
      (Real.continuous_exp.comp continuous_abs.neg).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.2 (by linarith [abs_nonneg v])
  -- both products are dominated by `exp (-|v|) exp (N |z|)`
  have dom : ∀ (F : ℝ × ℝ → ℝ), Measurable F →
      (∃ B N : ℝ, ∀ p : ℝ × ℝ, |F p| ≤ B * (Real.exp (-|p.1|) * Real.exp (N * |p.2|))) →
      Integrable F (volume.prod (gaussianReal 0 s)) := by
    rintro F hF ⟨B, N, hb⟩
    refine ((hI.mul_prod (integrable_exp_abs_gaussianReal s N)).const_mul B).mono'
      hF.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    exact hb p
  have bd : ∀ (a b : ℝ → ℝ), ExpGrowth a → ExpGrowth b → ExpSmall a ∨ ExpSmall b →
      ∀ d : ℝ, ∃ B N : ℝ, ∀ x z : ℝ,
        |a x * b (x + d * z)| ≤ B * (Real.exp (-|x|) * Real.exp (N * |z|)) := by
    intro a b ha hb hab d
    have key : ∀ x z : ℝ, |x| - |d| * |z| ≤ |x + d * z| ∧ |x + d * z| ≤ |x| + |d| * |z| := by
      intro x z
      rw [← abs_mul]
      refine ⟨?_, abs_add_le _ _⟩
      have := abs_sub_abs_le_abs_add x (d * z)
      linarith
    rcases hab with hs | hs
    · obtain ⟨D, M, hD, hM, h'⟩ := hb.bound
      obtain ⟨C, hC, h''⟩ := hs.bound (M + 1) (by linarith)
      refine ⟨C * D, M * |d|, fun x z => ?_⟩
      rw [abs_mul]
      refine (mul_le_mul (h'' x) (h' _) (abs_nonneg _)
        (mul_nonneg hC (Real.exp_nonneg _))).trans ?_
      have e : Real.exp (-((M + 1) * |x|)) * Real.exp (M * |x + d * z|)
          ≤ Real.exp (-|x|) * Real.exp (M * |d| * |z|) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left (key x z).2 hM
        linarith
      have := mul_le_mul_of_nonneg_left e (mul_nonneg hC hD)
      exact le_trans (le_of_eq (by ring)) this
    · obtain ⟨D, M, hD, hM, h'⟩ := ha.bound
      obtain ⟨C, hC, h''⟩ := hs.bound (M + 1) (by linarith)
      refine ⟨D * C, (M + 1) * |d|, fun x z => ?_⟩
      rw [abs_mul]
      refine (mul_le_mul (h' x) (h'' _) (abs_nonneg _)
        (mul_nonneg hD (Real.exp_nonneg _))).trans ?_
      have e : Real.exp (M * |x|) * Real.exp (-((M + 1) * |x + d * z|))
          ≤ Real.exp (-|x|) * Real.exp ((M + 1) * |d| * |z|) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left (key x z).1 (by linarith : 0 ≤ M + 1)
        linarith
      have := mul_le_mul_of_nonneg_left e (mul_nonneg hD hC)
      exact le_trans (le_of_eq (by ring)) this
  refine integral_mul_gaussianShift s c f g ?_ ?_
  · obtain ⟨B, N, hb⟩ := bd f g hf hg h c
    exact dom _ ((hf.measurable.comp measurable_fst).mul (hg.measurable.comp
      (measurable_fst.add (measurable_const.mul measurable_snd)))) ⟨B, N, fun p => hb p.1 p.2⟩
  · obtain ⟨B, N, hb⟩ := bd g f hg hf h.symm (-c)
    refine dom _ ((hf.measurable.comp (measurable_fst.sub (measurable_const.mul
      measurable_snd))).mul (hg.measurable.comp measurable_fst)) ⟨B, N, fun p => ?_⟩
    have := hb p.1 p.2
    rwa [neg_mul, ← sub_eq_add_neg, mul_comm] at this

variable (s c)

/-- The walk is scattered at the first step `j, j+1, …, j+n` at which it is below the barrier `b`,
with the value `B` of that step. -/
noncomputable def scatter (b : ℕ → ℝ) (B : ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, j => (Iic (b j)).indicator (B j)
  | n + 1, j => fun v => (Iic (b j)).indicator (B j) v
      + (Ioi (b j)).indicator (shift s c (scatter b B n (j + 1))) v

/-- The weight that survives the barriers `d i, …, d 1` on the way to the time `0`. -/
noncomputable def survive (d : ℕ → ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, a => a
  | i + 1, a => survive d i (shift s c ((Ioi (d (i + 1))).indicator a))

/-- The weight that hit one of the barriers, carried to the time `0`. -/
noncomputable def absorbed (d : ℕ → ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, _ => 0
  | i + 1, a => fun w => (shift s c)^[i + 1] ((Iic (d (i + 1))).indicator a) w
      + absorbed d i (shift s c ((Ioi (d (i + 1))).indicator a)) w

/-- Scattering with barriers `d i` at the times `-i` and `b j` at the times `j`, the values being
those of the martingale that is `B₀` at the time `0`. -/
noncomputable def scatterLeft (d b : ℕ → ℝ) (B₀ : ℝ → ℝ) (M : ℕ) : ℕ → ℝ → ℝ
  | 0 => scatter s c b (fun j => (shift s c)^[0] B₀) M 0
  | i + 1 => fun v => (Iic (d (i + 1))).indicator ((shift s c)^[i + 1] B₀) v
      + (Ioi (d (i + 1))).indicator (shift s c (scatterLeft d b B₀ M i)) v

variable {s c}

theorem LeftSmall.iterate_shift {f : ℝ → ℝ} (hf : LeftSmall f) (k : ℕ) :
    LeftSmall ((Tasep.shift s c)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ', Function.comp_apply]
    exact ih.shift

theorem ExpSmall.iterate_shift {f : ℝ → ℝ} (hf : ExpSmall f) (k : ℕ) :
    ExpSmall ((Tasep.shift s c)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ', Function.comp_apply]
    exact ih.shift

theorem expSmall_scatter {b : ℕ → ℝ} {B : ℕ → ℝ → ℝ} (hB : ∀ j, LeftSmall (B j)) (n j : ℕ) :
    ExpSmall (scatter s c b B n j) := by
  induction n generalizing j with
  | zero => exact (hB j).indicator_Iic _
  | succ n ih => exact ((hB j).indicator_Iic _).add ((ih (j + 1)).shift.indicator measurableSet_Ioi)

theorem expSmall_absorbed (d : ℕ → ℝ) (i : ℕ) {a : ℝ → ℝ} (ha : LeftSmall a) :
    ExpSmall (absorbed s c d i a) := by
  induction i generalizing a with
  | zero => exact ⟨measurable_const, fun K _ => ⟨0, le_rfl, fun v => by simp [absorbed]⟩⟩
  | succ i ih =>
    exact ((ha.indicator_Iic _).iterate_shift (i + 1)).add
      (ih (ha.indicator measurableSet_Ioi).shift)

theorem leftSmall_survive (d : ℕ → ℝ) (i : ℕ) {a : ℝ → ℝ} (ha : LeftSmall a) :
    LeftSmall (survive s c d i a) := by
  induction i generalizing a with
  | zero => exact ha
  | succ i ih => exact ih (ha.indicator measurableSet_Ioi).shift

theorem expSmall_scatterLeft (d b : ℕ → ℝ) {B₀ : ℝ → ℝ} (hB : LeftSmall B₀) (M i : ℕ) :
    ExpSmall (scatterLeft s c d b B₀ M i) := by
  induction i with
  | zero => exact expSmall_scatter (fun _ => hB) _ _
  | succ i ih =>
    exact ((hB.iterate_shift (i + 1)).indicator_Iic _).add (ih.shift.indicator measurableSet_Ioi)

theorem integral_mul_iterate_shift {f g : ℝ → ℝ} (hf : ExpSmall f) (hg : ExpGrowth g) (k : ℕ) :
    ∫ v, f v * (shift s c)^[k] g v = ∫ w, (shift s c)^[k] f w * g w := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih hg.shift,
      integral_mul_shift (hf.iterate_shift k).expGrowth hg (Or.inl (hf.iterate_shift k)),
      Function.iterate_succ_apply' (shift s c) k f]

theorem integral_mul_indicator_comm (a f : ℝ → ℝ) (t : Set ℝ) :
    ∫ v, a v * t.indicator f v = ∫ v, t.indicator a v * f v := by
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  by_cases h : v ∈ t <;> simp [h]

/-- **Splitting at the time `0`.** The part before `0` is reversed. -/
theorem integral_mul_scatterLeft (d b : ℕ → ℝ) {B₀ : ℝ → ℝ} (hB : LeftSmall B₀) (M i : ℕ)
    {a : ℝ → ℝ} (ha : LeftSmall a) :
    ∫ v, a v * scatterLeft s c d b B₀ M i v
      = (∫ w, absorbed s c d i a w * B₀ w)
        + ∫ w, survive s c d i a w * scatter s c b (fun _ => B₀) M 0 w := by
  induction i generalizing a with
  | zero => simp [scatterLeft, absorbed, survive]
  | succ i ih =>
    have hS := expSmall_scatterLeft (s := s) (c := c) d b hB M i
    have ha1 : LeftSmall (shift s c ((Ioi (d (i + 1))).indicator a)) :=
      (ha.indicator measurableSet_Ioi).shift
    have ha2 : ExpSmall ((Iic (d (i + 1))).indicator a) := ha.indicator_Iic _
    have hQ : ExpSmall ((Iic (d (i + 1))).indicator ((shift s c)^[i + 1] B₀)) :=
      (hB.iterate_shift (i + 1)).indicator_Iic _
    have i1 : Integrable fun v => a v * (Iic (d (i + 1))).indicator ((shift s c)^[i + 1] B₀) v :=
      (hQ.integrable_mul ha.toExpGrowth).congr (ae_of_all _ fun v => mul_comm _ _)
    have i2 : Integrable fun v => a v
        * (Ioi (d (i + 1))).indicator (shift s c (scatterLeft s c d b B₀ M i)) v :=
      ((hS.shift.indicator measurableSet_Ioi).integrable_mul ha.toExpGrowth).congr
        (ae_of_all _ fun v => mul_comm _ _)
    have i3 : Integrable fun w => (shift s c)^[i + 1] ((Iic (d (i + 1))).indicator a) w * B₀ w :=
      (ha2.iterate_shift (i + 1)).integrable_mul hB.toExpGrowth
    have i4 : Integrable fun w =>
        absorbed s c d i (shift s c ((Ioi (d (i + 1))).indicator a)) w * B₀ w :=
      (expSmall_absorbed d i ha1).integrable_mul hB.toExpGrowth
    have e1 : ∫ v, a v * (Iic (d (i + 1))).indicator ((shift s c)^[i + 1] B₀) v
        = ∫ w, (shift s c)^[i + 1] ((Iic (d (i + 1))).indicator a) w * B₀ w := by
      rw [integral_mul_indicator_comm]
      exact integral_mul_iterate_shift ha2 hB.toExpGrowth (i + 1)
    have e2 : ∫ v, a v * (Ioi (d (i + 1))).indicator (shift s c (scatterLeft s c d b B₀ M i)) v
        = ∫ v, shift s c ((Ioi (d (i + 1))).indicator a) v * scatterLeft s c d b B₀ M i v := by
      rw [integral_mul_indicator_comm]
      exact integral_mul_shift (ha.toExpGrowth.indicator measurableSet_Ioi) hS.expGrowth
        (Or.inr hS)
    have e3 : ∫ v, a v * scatterLeft s c d b B₀ M (i + 1) v
        = (∫ v, a v * (Iic (d (i + 1))).indicator ((shift s c)^[i + 1] B₀) v)
          + ∫ v, a v
            * (Ioi (d (i + 1))).indicator (shift s c (scatterLeft s c d b B₀ M i)) v := by
      rw [← integral_add i1 i2]
      exact integral_congr_ae (ae_of_all _ fun v => mul_add _ _ _)
    have e4 : ∫ w, absorbed s c d (i + 1) a w * B₀ w
        = (∫ w, (shift s c)^[i + 1] ((Iic (d (i + 1))).indicator a) w * B₀ w)
          + ∫ w, absorbed s c d i (shift s c ((Ioi (d (i + 1))).indicator a)) w * B₀ w := by
      rw [← integral_add i3 i4]
      exact integral_congr_ae (ae_of_all _ fun w => add_mul _ _ _)
    rw [e3, e1, e2, ih ha1, e4, add_assoc]
    rfl

end Shift

end FiniteRangeExclusion.Tasep
