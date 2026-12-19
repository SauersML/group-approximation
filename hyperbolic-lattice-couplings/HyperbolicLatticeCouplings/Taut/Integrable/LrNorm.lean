/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# The `L ^ r` seminorm of bounded functions, with a weight

`lrNorm μ r ε f = (ε⁻¹ * ∫ |f| ^ r) ^ (1 / r)` for bounded measurable functions `f` on a finite
measure space. The weight `ε⁻¹` keeps track of functions that live on sets of measure about `ε`.
The file collects the usual rules, with real values.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace HyperbolicLatticeCouplings.Lib.Taut.Integrable

variable {X : Type*} [MeasurableSpace X]

/-- A bounded measurable real function. -/
structure IsBdd (f : X → ℝ) : Prop where
  measurable : Measurable f
  bound : ∃ C, ∀ x, |f x| ≤ C

namespace IsBdd

variable {f g : X → ℝ}

theorem const (t : ℝ) : IsBdd fun _ : X => t :=
  ⟨measurable_const, |t|, fun _ => le_rfl⟩

theorem add (hf : IsBdd f) (hg : IsBdd g) : IsBdd fun x => f x + g x := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨D, hD⟩ := hg.bound
  exact ⟨hf.measurable.add hg.measurable, C + D, fun x =>
    (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem mul (hf : IsBdd f) (hg : IsBdd g) : IsBdd fun x => f x * g x := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨D, hD⟩ := hg.bound
  refine ⟨hf.measurable.mul hg.measurable, C * D, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

theorem const_mul (hf : IsBdd f) (t : ℝ) : IsBdd fun x => t * f x :=
  (const t).mul hf

theorem sub (hf : IsBdd f) (hg : IsBdd g) : IsBdd fun x => f x - g x := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨D, hD⟩ := hg.bound
  exact ⟨hf.measurable.sub hg.measurable, C + D, fun x =>
    (abs_sub _ _).trans (add_le_add (hC x) (hD x))⟩

theorem abs (hf : IsBdd f) : IsBdd fun x => |f x| := by
  obtain ⟨C, hC⟩ := hf.bound
  exact ⟨hf.measurable.abs, C, fun x => by rw [abs_abs]; exact hC x⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, IsBdd (f i)) :
    IsBdd fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem comp {Y : Type*} [MeasurableSpace Y] (hf : IsBdd f) {φ : Y → X} (hφ : Measurable φ) :
    IsBdd fun y => f (φ y) := by
  obtain ⟨C, hC⟩ := hf.bound
  exact ⟨hf.measurable.comp hφ, C, fun y => hC (φ y)⟩

theorem abs_rpow (hf : IsBdd f) {r : ℝ} (hr : 0 ≤ r) : IsBdd fun x => |f x| ^ r := by
  obtain ⟨C, hC⟩ := hf.bound
  refine ⟨hf.measurable.abs.pow_const r, C ^ r, fun x => ?_⟩
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
  exact Real.rpow_le_rpow (abs_nonneg _) (hC x) hr

theorem integrable (hf : IsBdd f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.bound
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable C (ae_of_all μ hC)

theorem memLp (hf : IsBdd f) (μ : Measure X) [IsFiniteMeasure μ] (p : ENNReal) :
    MemLp f p μ := by
  obtain ⟨C, hC⟩ := hf.bound
  exact MemLp.of_bound hf.measurable.aestronglyMeasurable C (ae_of_all μ hC)

end IsBdd

/-- The weighted `L ^ r` seminorm. -/
noncomputable def lrNorm (μ : Measure X) (r ε : ℝ) (f : X → ℝ) : ℝ :=
  (ε⁻¹ * ∫ x, |f x| ^ r ∂μ) ^ r⁻¹

section Lr

variable {μ : Measure X} {r ε : ℝ} {f g : X → ℝ}

theorem weighted_integral_nonneg (hε : 0 < ε) : 0 ≤ ε⁻¹ * ∫ x, |f x| ^ r ∂μ :=
  mul_nonneg (inv_nonneg.2 hε.le) (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) r)

theorem lrNorm_nonneg (hε : 0 < ε) : 0 ≤ lrNorm μ r ε f :=
  Real.rpow_nonneg (weighted_integral_nonneg hε) _

theorem lrNorm_rpow (hr : 0 < r) (hε : 0 < ε) :
    lrNorm μ r ε f ^ r = ε⁻¹ * ∫ x, |f x| ^ r ∂μ :=
  Real.rpow_inv_rpow (weighted_integral_nonneg hε) hr.ne'

theorem lrNorm_mono [IsFiniteMeasure μ] (hr : 0 < r) (hε : 0 < ε) (hg : IsBdd g)
    (h : ∀ x, |f x| ≤ |g x|) : lrNorm μ r ε f ≤ lrNorm μ r ε g := by
  refine Real.rpow_le_rpow (weighted_integral_nonneg hε) ?_ (inv_nonneg.2 hr.le)
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hε.le)
  refine integral_mono_of_nonneg (ae_of_all μ fun x => Real.rpow_nonneg (abs_nonneg _) r)
    ((hg.abs_rpow hr.le).integrable μ) (ae_of_all μ fun x => ?_)
  exact Real.rpow_le_rpow (abs_nonneg _) (h x) hr.le

theorem lrNorm_abs : lrNorm μ r ε (fun x => |f x|) = lrNorm μ r ε f := by
  simp only [lrNorm, abs_abs]

theorem lrNorm_const_mul (hr : 0 < r) (hε : 0 < ε) (t : ℝ) :
    lrNorm μ r ε (fun x => t * f x) = |t| * lrNorm μ r ε f := by
  have h1 : ∀ x, |t * f x| ^ r = |t| ^ r * |f x| ^ r := fun x => by
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  simp only [lrNorm, h1]
  rw [integral_const_mul, mul_left_comm, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) r)
    (weighted_integral_nonneg hε), Real.rpow_rpow_inv (abs_nonneg _) hr.ne']

theorem lrNorm_eq_eLpNorm [IsFiniteMeasure μ] (hr : 0 < r) (hε : 0 < ε) (hf : IsBdd f) :
    lrNorm μ r ε f = ε⁻¹ ^ r⁻¹ * (eLpNorm f (ENNReal.ofReal r) μ).toReal := by
  have h0 : ENNReal.ofReal r ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hr
  have h1 : 0 ≤ ∫ x, |f x| ^ r ∂μ :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) r
  rw [(hf.memLp μ _).eLpNorm_eq_integral_rpow_norm h0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal]
  · rw [lrNorm, Real.mul_rpow (inv_nonneg.2 hε.le) h1]
    rfl
  · exact Real.rpow_nonneg h1 _

/-- Minkowski's inequality. -/
theorem lrNorm_add_le [IsFiniteMeasure μ] (hr : 1 ≤ r) (hε : 0 < ε) (hf : IsBdd f)
    (hg : IsBdd g) : lrNorm μ r ε (fun x => f x + g x) ≤ lrNorm μ r ε f + lrNorm μ r ε g := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  rw [lrNorm_eq_eLpNorm hr0 hε (hf.add hg), lrNorm_eq_eLpNorm hr0 hε hf,
    lrNorm_eq_eLpNorm hr0 hε hg, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (inv_nonneg.2 hε.le) _)
  have hf' := (hf.memLp μ (ENNReal.ofReal r)).eLpNorm_lt_top.ne
  have hg' := (hg.memLp μ (ENNReal.ofReal r)).eLpNorm_lt_top.ne
  rw [← ENNReal.toReal_add hf' hg']
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf', hg'⟩) ?_
  exact eLpNorm_add_le hf.measurable.aestronglyMeasurable hg.measurable.aestronglyMeasurable
    (ENNReal.one_le_ofReal.2 hr)

theorem lrNorm_sum_le [IsFiniteMeasure μ] (hr : 1 ≤ r) (hε : 0 < ε) {ι : Type*} (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, IsBdd (f i)) :
    lrNorm μ r ε (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, lrNorm μ r ε (f i) := by
  classical
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, lrNorm, abs_zero, Real.zero_rpow hr0.ne', integral_zero, mul_zero]
    rw [Real.zero_rpow (inv_ne_zero hr0.ne')]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 : ∀ j ∈ s, IsBdd (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact (lrNorm_add_le hr hε (hf i (Finset.mem_insert_self i s)) (IsBdd.sum s h1)).trans
      (add_le_add le_rfl (ih h1))

/-- Invariance under a measure preserving action. -/
theorem lrNorm_smul {G : Type*} [Group G] [MulAction G X] [MeasurableConstSMul G X]
    [SMulInvariantMeasure G X μ] (g : G) :
    lrNorm μ r ε (fun x => f (g • x)) = lrNorm μ r ε f := by
  simp only [lrNorm]
  rw [integral_smul_eq_self (fun x => |f x| ^ r)]

/-- Markov's inequality. -/
theorem measureReal_lt_abs_le [IsFiniteMeasure μ] (hr : 0 < r) (hε : 0 < ε) (hf : IsBdd f) {t : ℝ}
    (ht : 0 < t) : μ.real {x | t < |f x|} ≤ (t ^ r)⁻¹ * lrNorm μ r ε f ^ r * ε := by
  have h1 := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun x => Real.rpow_nonneg (abs_nonneg (f x)) r)
    ((hf.abs_rpow hr.le).integrable μ) (t ^ r)
  have h2 : μ.real {x | t < |f x|} ≤ μ.real {x | t ^ r ≤ |f x| ^ r} := by
    refine measureReal_mono fun x hx => ?_
    exact Real.rpow_le_rpow ht.le (le_of_lt hx) hr.le
  have h3 : 0 < t ^ r := Real.rpow_pos_of_pos ht r
  rw [lrNorm_rpow hr hε]
  have h4 : (t ^ r)⁻¹ * (ε⁻¹ * ∫ x, |f x| ^ r ∂μ) * ε = (t ^ r)⁻¹ * ∫ x, |f x| ^ r ∂μ := by
    field_simp
  rw [h4]
  refine h2.trans ?_
  rw [← div_eq_inv_mul, le_div_iff₀ h3, mul_comm]
  exact h1

/-- `P ^ r + Q ^ r` against `(2 A + 2 C) ^ r`, for nonnegative numbers. -/
theorem two_mul_add_rpow_le (hr : 1 ≤ r) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2 * a + 2 * b) ^ r ≤ 2 ^ (2 * r - 1) * (a ^ r + b ^ r) := by
  have h4a : 4 * a ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by linarith)
  have h4b : 4 * b ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by linarith)
  have h1 := (convexOn_rpow hr).2 h4a h4b (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  simp only [smul_eq_mul] at h1
  have h2 : (2⁻¹ : ℝ) * (4 * a) + 2⁻¹ * (4 * b) = 2 * a + 2 * b := by ring
  have h3 : (2 : ℝ) ^ (2 * r - 1) = 4 ^ r / 2 := by
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
      rw [Real.rpow_two]
      norm_num
    rw [Real.rpow_sub_one (by norm_num), Real.rpow_mul (by norm_num), h4]
  rw [h2, Real.mul_rpow (by norm_num) ha, Real.mul_rpow (by norm_num) hb] at h1
  rw [h3]
  linarith

/-- Clarkson's inequality for the squares: if `P + Q ≤ 2 A + 2 C + e`, then the `r`-th powers of the
seminorms satisfy the inequality below. -/
theorem lrNorm_clarkson [IsFiniteMeasure μ] (hr : 1 ≤ r) (hε : 0 < ε) {P Q A C e : X → ℝ}
    (hP : IsBdd P) (hQ : IsBdd Q) (hA : IsBdd A) (hC : IsBdd C) (he : IsBdd e)
    (h : ∀ x, |P x| + |Q x| ≤ 2 * |A x| + 2 * |C x| + e x) :
    lrNorm μ r ε P ^ r + lrNorm μ r ε Q ^ r ≤
      ((2 ^ (2 * r - 1) * (lrNorm μ r ε A ^ r + lrNorm μ r ε C ^ r)) ^ r⁻¹ +
        lrNorm μ r ε e) ^ r := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hε' : 0 ≤ ε⁻¹ := inv_nonneg.2 hε.le
  let U : X → ℝ := fun x => 2 * |A x| + 2 * |C x|
  have hU : IsBdd U := (hA.abs.const_mul 2).add (hC.abs.const_mul 2)
  have hU0 : ∀ x, 0 ≤ U x := fun x => by positivity
  have hW : IsBdd fun x => |P x| + |Q x| := hP.abs.add hQ.abs
  have h1 : lrNorm μ r ε P ^ r + lrNorm μ r ε Q ^ r ≤
      lrNorm μ r ε (fun x => |P x| + |Q x|) ^ r := by
    rw [lrNorm_rpow hr0 hε, lrNorm_rpow hr0 hε, lrNorm_rpow hr0 hε, ← mul_add,
      ← integral_add ((hP.abs_rpow hr0.le).integrable μ) ((hQ.abs_rpow hr0.le).integrable μ)]
    refine mul_le_mul_of_nonneg_left ?_ hε'
    refine integral_mono (((hP.abs_rpow hr0.le).add (hQ.abs_rpow hr0.le)).integrable μ)
      ((hW.abs_rpow hr0.le).integrable μ) fun x => ?_
    have h2 := Real.add_rpow_le_rpow_add (abs_nonneg (P x)) (abs_nonneg (Q x)) hr
    have h3 : |(|P x| + |Q x|)| = |P x| + |Q x| := abs_of_nonneg (by positivity)
    simp only [h3]
    exact h2
  have h2 : lrNorm μ r ε (fun x => |P x| + |Q x|) ≤ lrNorm μ r ε U + lrNorm μ r ε e := by
    refine (lrNorm_mono hr0 hε (hU.add he) fun x => ?_).trans (lrNorm_add_le hr hε hU he)
    rw [abs_of_nonneg (by positivity)]
    exact (h x).trans (le_abs_self _)
  have h3 : lrNorm μ r ε U ≤
      (2 ^ (2 * r - 1) * (lrNorm μ r ε A ^ r + lrNorm μ r ε C ^ r)) ^ r⁻¹ := by
    rw [lrNorm_rpow hr0 hε, lrNorm_rpow hr0 hε, ← mul_add, mul_left_comm, lrNorm]
    refine Real.rpow_le_rpow (weighted_integral_nonneg hε) ?_ (inv_nonneg.2 hr0.le)
    refine mul_le_mul_of_nonneg_left ?_ hε'
    rw [← integral_add ((hA.abs_rpow hr0.le).integrable μ) ((hC.abs_rpow hr0.le).integrable μ),
      ← integral_const_mul]
    refine integral_mono ((hU.abs_rpow hr0.le).integrable μ)
      ((((hA.abs_rpow hr0.le).add (hC.abs_rpow hr0.le)).const_mul _).integrable μ) fun x => ?_
    simp only [abs_of_nonneg (hU0 x)]
    exact two_mul_add_rpow_le hr (abs_nonneg _) (abs_nonneg _)
  exact h1.trans (Real.rpow_le_rpow (lrNorm_nonneg hε)
    (h2.trans (add_le_add h3 le_rfl)) hr0.le)

end Lr

end HyperbolicLatticeCouplings.Lib.Taut.Integrable
