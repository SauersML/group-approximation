/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Splitting
public import FiniteRangeExclusion.Donsker.Brownian

/-!
# The scattering functional as an expectation over Brownian motion on a grid
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace FiniteRangeExclusion.Tasep

open Donsker

variable (s : ℝ≥0) (c : ℝ) (b : ℕ → ℝ) (B : ℕ → ℝ → ℝ)

/-- The value along the walk with start `v` and steps `c z i`, at the first time below `b`. -/
noncomputable def pathVal : (n : ℕ) → ℕ → ℝ → (Fin n → ℝ) → ℝ
  | 0, j, v, _ => (Iic (b j)).indicator (B j) v
  | n + 1, j, v, z => if v ≤ b j then B j v
      else pathVal n (j + 1) (v + c * z 0) (Fin.tail z)

variable {b B}

theorem measurable_pathVal (hB : ∀ j, Measurable (B j)) (n j : ℕ) :
    Measurable fun p : ℝ × (Fin n → ℝ) => pathVal c b B n j p.1 p.2 := by
  induction n generalizing j with
  | zero => exact ((hB j).indicator measurableSet_Iic).comp measurable_fst
  | succ n ih =>
    have h : Measurable fun p : ℝ × (Fin (n + 1) → ℝ) => (p.1 + c * p.2 0, Fin.tail p.2) := by
      refine (measurable_fst.add (measurable_const.mul
        ((measurable_pi_apply 0).comp measurable_snd))).prodMk ?_
      exact measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp measurable_snd
    exact Measurable.ite (measurable_fst measurableSet_Iic) ((hB j).comp measurable_fst)
      ((ih (j + 1)).comp h)

theorem abs_pathVal_le {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) {N : ℕ}
    (hB : ∀ j ≤ N, ∀ v, |B j v| ≤ C * Real.exp (M * |v|)) (n j : ℕ) (hj : j + n ≤ N) (v : ℝ)
    (z : Fin n → ℝ) :
    |pathVal c b B n j v z| ≤ C * Real.exp (M * (|v| + |c| * ∑ i, |z i|)) := by
  have hz : ∀ (n : ℕ) (v : ℝ) (z : Fin n → ℝ), C * Real.exp (M * |v|)
      ≤ C * Real.exp (M * (|v| + |c| * ∑ i, |z i|)) := by
    intro n v z
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hM)) hC
    exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  induction n generalizing j v with
  | zero =>
    refine le_trans ?_ (hz 0 v z)
    unfold pathVal
    rw [← Real.norm_eq_abs]
    exact (norm_indicator_le_norm_self _ _).trans (hB j (by omega) v)
  | succ n ih =>
    unfold pathVal
    split_ifs
    · exact (hB j (by omega) v).trans (hz _ v z)
    · refine (ih (j + 1) (by omega) _ _).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hM)) hC)
      have h1 := abs_add_le v (c * z 0)
      rw [abs_mul] at h1
      have e : ∑ i, |z i| = |z 0| + ∑ i, |Fin.tail z i| := by
        rw [Fin.sum_univ_succ]
        rfl
      rw [e, mul_add]
      linarith

theorem integrable_exp_sum_abs (n : ℕ) (M : ℝ) :
    Integrable (fun z : Fin n → ℝ => Real.exp (M * ∑ i, |z i|))
      (Measure.pi fun _ => gaussianReal 0 s) := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin n => gaussianReal 0 s)
    (f := fun _ z => Real.exp (M * |z|)) fun _ => integrable_exp_abs_gaussianReal s M
  refine h.congr (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← Real.exp_sum, Finset.mul_sum]

theorem integrable_pathVal (hB : ∀ j, ExpGrowth (B j)) (n j : ℕ) (v : ℝ) :
    Integrable (pathVal c b B n j v) (Measure.pi fun _ : Fin n => gaussianReal 0 s) := by
  choose C M hC hM h using fun j => (hB j).bound
  set C' : ℝ := ∑ k ∈ Finset.range (j + n + 1), C k with hC'
  set M' : ℝ := ∑ k ∈ Finset.range (j + n + 1), M k with hM'
  have hC0 : 0 ≤ C' := Finset.sum_nonneg fun k _ => hC k
  have hM0 : 0 ≤ M' := Finset.sum_nonneg fun k _ => hM k
  have hall : ∀ k ≤ j + n, ∀ w, |B k w| ≤ C' * Real.exp (M' * |w|) := by
    intro k hk w
    have hk' : k ∈ Finset.range (j + n + 1) := Finset.mem_range.2 (by omega)
    refine (h k w).trans (mul_le_mul (Finset.single_le_sum (fun i _ => hC i) hk')
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun i _ => hM i) hk') (abs_nonneg _))) (Real.exp_nonneg _) hC0)
  refine ((integrable_exp_sum_abs s n (M' * |c|)).const_mul
    (C' * Real.exp (M' * |v|))).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact ((measurable_pathVal c (fun j => (hB j).measurable) n j).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    refine (abs_pathVal_le c hC0 hM0 hall n j le_rfl v z).trans_eq ?_
    rw [mul_add, Real.exp_add]
    ring_nf

theorem scatter_eq_integral_pi (hB : ∀ j, ExpGrowth (B j)) (n j : ℕ) (v : ℝ) :
    scatter s c b B n j v
      = ∫ z, pathVal c b B n j v z ∂(Measure.pi fun _ : Fin n => gaussianReal 0 s) := by
  induction n generalizing j v with
  | zero => simp [scatter, pathVal]
  | succ n ih =>
    have mp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => gaussianReal 0 s) 0).symm
    have hi := integrable_pathVal s c (b := b) hB (n + 1) j v
    have hi' := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hi
    rw [← mp.integral_comp' (g := pathVal c b B (n + 1) j v), integral_prod _ hi']
    have e : ∀ (a : ℝ) (t : Fin n → ℝ), pathVal c b B (n + 1) j v
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (a, t))
        = if v ≤ b j then B j v else pathVal c b B n (j + 1) (v + c * a) t := by
      intro a t
      have h1 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (a, t)
          = Fin.cons a t := by
        change Fin.insertNth 0 a t = Fin.cons a t
        rw [Fin.insertNth_zero']
      rw [h1]
      simp only [pathVal, Fin.cons_zero, Fin.tail_cons]
    simp only [e, scatter]
    by_cases hv : v ≤ b j
    · rw [indicator_of_mem (mem_Iic.2 hv), indicator_of_notMem (notMem_Ioi.2 hv), add_zero]
      simp [if_pos hv]
    · rw [indicator_of_notMem (mt mem_Iic.1 hv), indicator_of_mem (mem_Ioi.2 (not_le.1 hv)),
        zero_add]
      simp only [if_neg hv, Tasep.shift]
      exact integral_congr_ae (ae_of_all _ fun a => ih (j + 1) (v + c * a))

/-- The increments of Brownian motion on a grid are independent Gaussians. -/
theorem map_increments {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : StandardBM P W) (n : ℕ) :
    P.map (fun ω (i : Fin n) => W (((i : ℕ) + 1 : ℕ) * s) ω - W ((i : ℕ) * s) ω)
      = Measure.pi fun _ : Fin n => gaussianReal 0 s := by
  set τ : Fin (n + 1) → ℝ≥0 := fun i => ((i : ℕ) : ℝ≥0) * s with hτ
  have mono : Monotone τ := fun i j h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) zero_le
  set D : Fin n → Ω → ℝ := fun i ω => W (τ i.succ) ω - W (τ i.castSucc) ω with hD
  have mD : ∀ i, Measurable (D i) := fun i => (hW.measurable _).sub (hW.measurable _)
  have hind : iIndepFun D P := hW.pre.hasIndepIncrements n τ mono
  have law : ∀ i, P.map (D i) = gaussianReal 0 s := by
    intro i
    have := (hW.pre.hasLaw_sub (τ i.succ) (τ i.castSucc)).map_eq
    have e : nnDist (τ i.succ).val (τ i.castSucc).val = s := by
      refine NNReal.eq ?_
      rw [coe_nnDist, Real.dist_eq]
      change |((τ i.succ : ℝ≥0) : ℝ) - (τ i.castSucc : ℝ)| = s
      simp only [hτ, Fin.val_succ, Fin.val_castSucc]
      push_cast
      rw [add_mul, one_mul, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg s)]
    rw [e] at this
    exact this
  have h := (iIndepFun_iff_map_fun_eq_pi_map fun i => (mD i).aemeasurable).1 hind
  rw [funext law] at h
  have e : (fun ω (i : Fin n) => W (((i : ℕ) + 1 : ℕ) * s) ω - W ((i : ℕ) * s) ω)
      = fun ω i => D i ω := by
    funext ω i
    simp only [hD, hτ, Fin.val_succ, Fin.val_castSucc]
  rw [e]
  exact h

/-- **The scattering functional** is an expectation over Brownian motion on the grid. -/
theorem scatter_eq_integral_bm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : StandardBM P W) (hB : ∀ j, ExpGrowth (B j))
    (n j : ℕ) (v : ℝ) :
    scatter s c b B n j v
      = ∫ ω, pathVal c b B n j v
          (fun i => W (((i : ℕ) + 1 : ℕ) * s) ω - W ((i : ℕ) * s) ω) ∂P := by
  have m : Measurable fun ω (i : Fin n) => W (((i : ℕ) + 1 : ℕ) * s) ω - W ((i : ℕ) * s) ω :=
    measurable_pi_lambda _ fun i => (hW.measurable _).sub (hW.measurable _)
  have hm : AEStronglyMeasurable (pathVal c b B n j v)
      (P.map fun ω (i : Fin n) => W (((i : ℕ) + 1 : ℕ) * s) ω - W ((i : ℕ) * s) ω) := by
    rw [map_increments s hW n]
    exact (integrable_pathVal s c hB n j v).aestronglyMeasurable
  rw [scatter_eq_integral_pi s c hB, ← map_increments s hW n, integral_map m.aemeasurable hm]

end FiniteRangeExclusion.Tasep
