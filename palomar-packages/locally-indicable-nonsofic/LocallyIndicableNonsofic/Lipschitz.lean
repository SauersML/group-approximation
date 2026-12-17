/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LocallyIndicableNonsofic.Ridge

/-!
# The score is Lipschitz in the inputs, whatever the smallest weight

Aligned inputs in a ball are joined by a segment. One step along it costs a first order term
that does not see the weights, and a second order term that does. Subdividing the segment
makes the second order term disappear. No fullness or symmetry of the inputs is used.
-/

@[expose] public section


namespace LocallyIndicableNonsofic

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

variable {k h c ι : Type*} [Fintype k] [Fintype h] [Fintype c] [Fintype ι] [DecidableEq h]

omit [DecidableEq h] in
theorem quad_eq_fsq (G : Matrix k h ℂ) (D : Matrix h c ℂ) :
    (trace (G * (D * Dᴴ) * Gᴴ)).re = fsq (G * D) := by
  rw [fsq_eq_ip, ip_eq_trace', conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq h] in
theorem ip_sub_right (A B C : Matrix k h ℂ) : ip A (B - C) = ip A B - ip A C := by
  simp [ip, Matrix.mul_sub, trace_sub]

theorem score_le_fsq {R : ι → Matrix k h ℂ} {a : ι → ℝ} (hR : ∑ i, (R i)ᴴ * R i = 1)
    (ha : ∀ i, 0 < a i) (D : Matrix h c ℂ) : score R a (D * Dᴴ) ≤ fsq D := by
  refine (score_le (posSemidef_self_mul_conjTranspose D) ha (fun _ => 0)).trans_eq ?_
  simp only [rcost, sub_zero, quad_eq_fsq, fsq_zero, mul_zero, add_zero]
  exact sum_fsq_mul_left R hR D

/-- The bound that does not see the weights. -/
theorem residual_bound {R F : ι → Matrix k h ℂ} {a : ι → ℝ} (hR : ∑ i, (R i)ᴴ * R i = 1)
    (ha : ∀ i, 0 < a i) {D : Matrix h c ℂ}
    (hF : ∀ i, (R i - F i) * (D * Dᴴ) = (a i : ℂ) • F i) :
    fsq ((∑ i, (R i - F i)ᴴ * (R i - F i)) * D) ≤ ∑ i, fsq ((R i - F i) * D) := by
  set P := ∑ i, (R i - F i)ᴴ * (R i - F i) with hP
  have hPpsd : P.PosSemidef := posSemidef_sum _ fun i _ => posSemidef_conjTranspose_mul_self _
  have h1 : fsq (P * D) = ∑ i, ip ((R i - F i) * D) ((R i - F i) * (P * D)) := by
    have e : P * D = ∑ i, (R i - F i)ᴴ * ((R i - F i) * D) := by
      rw [hP, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Matrix.mul_assoc _ _ _
    calc fsq (P * D) = ip (P * D) (P * D) := fsq_eq_ip _
      _ = ip (P * D) (∑ i, (R i - F i)ᴴ * ((R i - F i) * D)) := by rw [← e]
      _ = ∑ i, ip (P * D) ((R i - F i)ᴴ * ((R i - F i) * D)) := ip_sum_right _ _
      _ = _ := Finset.sum_congr rfl fun i _ => by
          rw [← ip_mul_left, ip_comm]
  have h2 : ∀ i, 0 ≤ ip ((R i - F i) * D) (F i * (P * D)) := fun i => by
    have e : F i * (P * D) * ((R i - F i) * D)ᴴ = (a i : ℂ) • (F i * P * (F i)ᴴ) := by
      have e1 : D * ((R i - F i) * D)ᴴ = ((R i - F i) * (D * Dᴴ))ᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      calc F i * (P * D) * ((R i - F i) * D)ᴴ = F i * P * (D * ((R i - F i) * D)ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [e1, hF, conjTranspose_smul, Matrix.mul_smul]
            simp
    rw [ip_eq_trace', e, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_nonneg (ha i).le (trace_quad_nonneg hPpsd _)
  have h3 : 2 * fsq (P * D) ≤ ∑ i, fsq ((R i - F i) * D) + fsq (P * D) := by
    calc 2 * fsq (P * D) ≤ ∑ i, 2 * ip ((R i - F i) * D) (R i * (P * D)) := by
          rw [h1, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Matrix.sub_mul (R i) (F i) (P * D), ip_sub_right]
          linarith [h2 i]
      _ ≤ ∑ i, (fsq ((R i - F i) * D) + fsq (R i * (P * D))) :=
          Finset.sum_le_sum fun i _ => two_ip_le _ _
      _ = _ := by rw [Finset.sum_add_distrib, sum_fsq_mul_left R hR]
  linarith

/-- one step along the segment; the second order term sees the weights -/
theorem score_step {R : ι → Matrix k h ℂ} {a : ι → ℝ} (hR : ∑ i, (R i)ᴴ * R i = 1)
    (ha : ∀ i, 0 < a i) {n : ℝ} {D : Matrix h c ℂ} (hD : fsq D ≤ n) (E : Matrix h c ℂ) :
    score R a ((D + E) * (D + E)ᴴ) ≤ score R a (D * Dᴴ) + 2 * √n * √(fsq E)
      + (∑ i, (2 * fsq (R i) + 2 * (n / a i))) * fsq E := by
  set F := fun i => rfit (R i) (D * Dᴴ) (a i) with hFdef
  have hpsd := posSemidef_self_mul_conjTranspose D
  have hF : ∀ i, (R i - F i) * (D * Dᴴ) = (a i : ℂ) • F i := fun i => rfit_normal hpsd (ha i)
  set P := ∑ i, (R i - F i)ᴴ * (R i - F i) with hP
  have hscore : score R a (D * Dᴴ) = ∑ i, (fsq ((R i - F i) * D) + a i * fsq (F i)) := by
    rw [score_eq hpsd ha hF]
    simp only [rcost, quad_eq_fsq]
  have hle := (score_le_fsq hR ha D).trans hD
  have hterm : ∀ i, fsq ((R i - F i) * D) + a i * fsq (F i) ≤ n := fun i => by
    refine le_trans ?_ hle
    rw [hscore]
    exact Finset.single_le_sum (f := fun i => fsq ((R i - F i) * D) + a i * fsq (F i))
      (fun j _ => add_nonneg (fsq_nonneg _) (mul_nonneg (ha j).le (fsq_nonneg _)))
      (Finset.mem_univ i)
  have hres : fsq (P * D) ≤ n := by
    refine (residual_bound hR ha hF).trans (le_trans ?_ hle)
    rw [hscore]
    exact Finset.sum_le_sum fun i _ =>
      le_add_of_nonneg_right (mul_nonneg (ha i).le (fsq_nonneg _))
  have hcross : ∑ i, ip ((R i - F i) * D) ((R i - F i) * E) ≤ √n * √(fsq E) := by
    have e : ∑ i, ip ((R i - F i) * D) ((R i - F i) * E) = ip E (P * D) := by
      rw [hP, Matrix.sum_mul, ip_sum_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_assoc, ← ip_mul_left, ip_comm]
    rw [e, ip_comm]
    exact (ip_le _ _).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hres) (Real.sqrt_nonneg _))
  have hsecond : ∀ i, fsq ((R i - F i) * E) ≤ (2 * fsq (R i) + 2 * (n / a i)) * fsq E := fun i => by
    refine (fsq_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (fsq_nonneg _))
    have h1 : fsq (F i) ≤ n / a i := by
      rw [le_div_iff₀ (ha i)]
      linarith [hterm i, fsq_nonneg ((R i - F i) * D)]
    linarith [fsq_sub_le (R i) (F i)]
  calc score R a ((D + E) * (D + E)ᴴ)
      ≤ ∑ i, rcost (R i) ((D + E) * (D + E)ᴴ) (a i) (F i) :=
        score_le (posSemidef_self_mul_conjTranspose _) ha F
    _ = ∑ i, ((fsq ((R i - F i) * D) + a i * fsq (F i))
          + 2 * ip ((R i - F i) * D) ((R i - F i) * E) + fsq ((R i - F i) * E)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [rcost, quad_eq_fsq, Matrix.mul_add, fsq_add]
        ring
    _ = score R a (D * Dᴴ) + 2 * ∑ i, ip ((R i - F i) * D) ((R i - F i) * E)
          + ∑ i, fsq ((R i - F i) * E) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hscore, Finset.mul_sum]
    _ ≤ _ := by
        rw [Finset.sum_mul]
        have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsecond i
        linarith

theorem fsq_segment (E B : Matrix h c ℂ) (s : ℝ) :
    fsq (E + (s : ℂ) • B) = (1 - s) * fsq E + s * fsq (E + B) - s * (1 - s) * fsq B := by
  have h1 : fsq ((s : ℂ) • B) = s ^ 2 * fsq B := by
    rw [fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [fsq_add, fsq_add, ip_smul_right, h1]
  ring

/-- The score is Lipschitz with a constant that does not depend on the weights. -/
theorem score_lip {R : ι → Matrix k h ℂ} {a : ι → ℝ} (hR : ∑ i, (R i)ᴴ * R i = 1)
    (ha : ∀ i, 0 < a i) {n : ℝ} {D E : Matrix h c ℂ} (hD : fsq D ≤ n) (hE : fsq E ≤ n) :
    score R a (D * Dᴴ) ≤ score R a (E * Eᴴ) + 2 * √n * √(fsq (D - E)) := by
  set B := D - E with hB
  set M := ∑ i, (2 * fsq (R i) + 2 * (n / a i)) with hM
  have hn : 0 ≤ n := (fsq_nonneg D).trans hD
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => by
    have := div_nonneg hn (ha i).le
    linarith [fsq_nonneg (R i)]
  have hEB : E + B = D := by rw [hB]; abel
  have key : ∀ q : ℕ, 0 < q →
      score R a (D * Dᴴ) ≤ score R a (E * Eᴴ) + 2 * √n * √(fsq B) + M * fsq B / q := by
    intro q hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hstep : ∀ j : ℕ, j ≤ q →
        score R a ((E + ((j / q : ℝ) : ℂ) • B) * (E + ((j / q : ℝ) : ℂ) • B)ᴴ)
          ≤ score R a (E * Eᴴ) + j * (2 * √n * (√(fsq B) / q) + M * (fsq B / q ^ 2)) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hj' : j ≤ q := by omega
        have hs0 : (0 : ℝ) ≤ j / q := by positivity
        have hs1 : (j / q : ℝ) ≤ 1 := by
          rw [div_le_one hq']; exact_mod_cast hj'
        have hball : fsq (E + ((j / q : ℝ) : ℂ) • B) ≤ n := by
          rw [fsq_segment, hEB]
          have h1 : 0 ≤ (j / q : ℝ) * (1 - j / q) * fsq B :=
            mul_nonneg (mul_nonneg hs0 (by linarith)) (fsq_nonneg _)
          have h2 := mul_le_mul_of_nonneg_left hE (by linarith : (0 : ℝ) ≤ 1 - j / q)
          have h3 := mul_le_mul_of_nonneg_left hD hs0
          linarith
        have e1 : E + (((j + 1 : ℕ) / q : ℝ) : ℂ) • B
            = (E + ((j / q : ℝ) : ℂ) • B) + ((1 / q : ℝ) : ℂ) • B := by
          rw [add_assoc, ← add_smul]
          congr 2
          push_cast
          ring
        have e2 : fsq (((1 / q : ℝ) : ℂ) • B) = fsq B / q ^ 2 := by
          rw [fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          ring
        have e3 : √(fsq B / (q : ℝ) ^ 2) = √(fsq B) / q := by
          rw [Real.sqrt_div (fsq_nonneg _), Real.sqrt_sq hq'.le]
        have h4 := score_step hR ha hball (((1 / q : ℝ) : ℂ) • B)
        rw [← e1, e2, e3, ← hM] at h4
        have h5 := ih hj'
        have h6 : ((j + 1 : ℕ) : ℝ) * (2 * √n * (√(fsq B) / q) + M * (fsq B / q ^ 2))
            = j * (2 * √n * (√(fsq B) / q) + M * (fsq B / q ^ 2))
              + (2 * √n * (√(fsq B) / q) + M * (fsq B / q ^ 2)) := by
          push_cast
          ring
        rw [h6]
        linarith
    have h6 := hstep q le_rfl
    rw [div_self hq'.ne', Complex.ofReal_one, one_smul, hEB] at h6
    have h7 : (q : ℝ) * (2 * √n * (√(fsq B) / q) + M * (fsq B / q ^ 2))
        = 2 * √n * √(fsq B) + M * fsq B / q := by
      have h8 : (q : ℝ) * (q : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hq'.ne'
      have e1 : (q : ℝ) * (√(fsq B) / q) = √(fsq B) := by
        rw [div_eq_mul_inv, mul_left_comm, h8, mul_one]
      have e2 : (q : ℝ) * (fsq B / q ^ 2) = fsq B / q := by
        calc (q : ℝ) * (fsq B / q ^ 2) = (q * (q : ℝ)⁻¹) * (fsq B * (q : ℝ)⁻¹) := by
              rw [div_eq_mul_inv, ← inv_pow]; ring
          _ = fsq B / q := by rw [h8, one_mul, ← div_eq_mul_inv]
      calc (q : ℝ) * (2 * √n * (√(fsq B) / q) + M * (fsq B / q ^ 2))
          = 2 * √n * (q * (√(fsq B) / q)) + M * (q * (fsq B / q ^ 2)) := by ring
        _ = 2 * √n * √(fsq B) + M * fsq B / q := by rw [e1, e2, mul_div_assoc]
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hC : 0 ≤ M * fsq B := mul_nonneg hM0 (fsq_nonneg _)
  obtain ⟨q, hq⟩ := exists_nat_gt (M * fsq B / ε)
  have hq0 : (0 : ℝ) < q := (div_nonneg hC hε.le).trans_lt hq
  have h8 : M * fsq B / q ≤ ε := by
    rw [div_le_iff₀ hq0]
    rw [div_lt_iff₀ hε] at hq
    linarith
  have h9 := key q (by exact_mod_cast hq0)
  linarith

end

end LocallyIndicableNonsofic
