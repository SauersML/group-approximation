import GroupApproximation.TwoTapes.Frob
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Semicontinuity.Basic

/-!
# One penalised least squares problem per output

`R` is what we want to predict, `Δ` the covariance of the inputs, `a` the price of the predictor.
-/

namespace GroupApproximation.TwoTapes

open Matrix
open scoped ComplexOrder

noncomputable section

variable {k h ι : Type*} [Fintype k] [Fintype h] [Fintype ι]

/-- the price of the predictor `F` -/
def rcost (R : Matrix k h ℂ) (Δ : Matrix h h ℂ) (a : ℝ) (F : Matrix k h ℂ) : ℝ :=
  (trace ((R - F) * Δ * (R - F)ᴴ)).re + a * fsq F

/-- the best predictor -/
def rfit [DecidableEq h] (R : Matrix k h ℂ) (Δ : Matrix h h ℂ) (a : ℝ) : Matrix k h ℂ :=
  R * Δ * (Δ + (a : ℂ) • (1 : Matrix h h ℂ))⁻¹

omit [Fintype k] in
theorem rfit_normal [DecidableEq h] {R : Matrix k h ℂ} {Δ : Matrix h h ℂ} {a : ℝ}
    (hΔ : Δ.PosSemidef) (ha : 0 < a) :
    (R - rfit R Δ a) * Δ = (a : ℂ) • rfit R Δ a := by
  have hpd : (Δ + (a : ℂ) • (1 : Matrix h h ℂ)).PosDef :=
    PosDef.posSemidef_add hΔ (PosDef.one.smul (by exact_mod_cast ha))
  have hdet : IsUnit (Δ + (a : ℂ) • (1 : Matrix h h ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hpd.isUnit
  have h1 : rfit R Δ a * (Δ + (a : ℂ) • (1 : Matrix h h ℂ)) = R * Δ := by
    rw [rfit, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h1
  rw [Matrix.sub_mul, ← h1]
  abel

theorem ip_eq_trace' (A B : Matrix k h ℂ) : ip A B = (trace (B * Aᴴ)).re := by
  rw [ip, trace_mul_comm]

/-- completing the square around a solution of the normal equation -/
theorem rcost_add {R : Matrix k h ℂ} {Δ : Matrix h h ℂ} {a : ℝ} {F : Matrix k h ℂ}
    (hΔ : Δ.IsHermitian) (hF : (R - F) * Δ = (a : ℂ) • F) (J : Matrix k h ℂ) :
    rcost R Δ a (F + J) = rcost R Δ a F + (trace (J * Δ * Jᴴ)).re + a * fsq J := by
  have h1 : (trace ((R - F) * Δ * Jᴴ)).re = a * ip F J := by
    rw [hF, ip_comm, ip_eq_trace', Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have h2 : (trace (J * Δ * (R - F)ᴴ)).re = a * ip F J := by
    have h3 : J * Δ * (R - F)ᴴ = ((R - F) * Δ * Jᴴ)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hΔ.eq,
        Matrix.mul_assoc]
    rw [h3, trace_conjTranspose, ← h1]
    simp
  have h4 : R - (F + J) = (R - F) - J := by abel
  have h5 : ∀ X : Matrix k h ℂ, (X - J) * Δ * (X - J)ᴴ =
      X * Δ * Xᴴ - X * Δ * Jᴴ - J * Δ * Xᴴ + J * Δ * Jᴴ := fun X => by
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [rcost, rcost, h4, h5 (R - F), fsq_add]
  simp only [trace_add, trace_sub, Complex.add_re, Complex.sub_re]
  rw [h1, h2]
  ring

theorem rcost_value {R : Matrix k h ℂ} {Δ : Matrix h h ℂ} {a : ℝ} {F : Matrix k h ℂ}
    (hΔ : Δ.IsHermitian) (hF : (R - F) * Δ = (a : ℂ) • F) :
    rcost R Δ a F = (trace (R * Δ * (R - F)ᴴ)).re := by
  have h1 : F * Δ * (R - F)ᴴ = (a : ℂ) • (F * Fᴴ) := by
    have h2 : Δ * (R - F)ᴴ = ((R - F) * Δ)ᴴ := by rw [conjTranspose_mul, hΔ.eq]
    rw [Matrix.mul_assoc, h2, hF, conjTranspose_smul, Matrix.mul_smul]
    simp
  have h3 : (trace (F * Δ * (R - F)ᴴ)).re = a * fsq F := by
    rw [h1, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, fsq_eq_ip, ip_eq_trace']
  rw [rcost, Matrix.sub_mul R F, Matrix.sub_mul, trace_sub, Complex.sub_re, h3]
  ring

theorem trace_quad_nonneg {Δ : Matrix h h ℂ} (hΔ : Δ.PosSemidef) (J : Matrix k h ℂ) :
    0 ≤ (trace (J * Δ * Jᴴ)).re :=
  (Complex.le_def.1 (hΔ.mul_mul_conjTranspose_same J).trace_nonneg).1

theorem rcost_nonneg {R : Matrix k h ℂ} {Δ : Matrix h h ℂ} {a : ℝ} (hΔ : Δ.PosSemidef)
    (ha : 0 ≤ a) (F : Matrix k h ℂ) : 0 ≤ rcost R Δ a F :=
  add_nonneg (trace_quad_nonneg hΔ _) (mul_nonneg ha (fsq_nonneg _))

theorem rcost_le_of_normal {R : Matrix k h ℂ} {Δ : Matrix h h ℂ} {a : ℝ} {F : Matrix k h ℂ}
    (hΔ : Δ.PosSemidef) (ha : 0 ≤ a) (hF : (R - F) * Δ = (a : ℂ) • F) (G : Matrix k h ℂ) :
    rcost R Δ a F ≤ rcost R Δ a G := by
  have h1 := rcost_add hΔ.isHermitian hF (G - F)
  rw [add_sub_cancel] at h1
  rw [h1]
  linarith [trace_quad_nonneg hΔ (G - F), mul_nonneg ha (fsq_nonneg (G - F))]

/-- the price of the best predictors, summed over all outputs -/
def score [DecidableEq h] (R : ι → Matrix k h ℂ) (a : ι → ℝ) (Δ : Matrix h h ℂ) : ℝ :=
  ∑ i, rcost (R i) Δ (a i) (rfit (R i) Δ (a i))

theorem score_le [DecidableEq h] {R : ι → Matrix k h ℂ} {a : ι → ℝ} {Δ : Matrix h h ℂ}
    (hΔ : Δ.PosSemidef) (ha : ∀ i, 0 < a i) (F : ι → Matrix k h ℂ) :
    score R a Δ ≤ ∑ i, rcost (R i) Δ (a i) (F i) :=
  Finset.sum_le_sum fun i _ => rcost_le_of_normal hΔ (ha i).le (rfit_normal hΔ (ha i)) _

theorem score_eq [DecidableEq h] {R : ι → Matrix k h ℂ} {a : ι → ℝ} {Δ : Matrix h h ℂ}
    (hΔ : Δ.PosSemidef) (ha : ∀ i, 0 < a i) {F : ι → Matrix k h ℂ}
    (hF : ∀ i, (R i - F i) * Δ = (a i : ℂ) • F i) :
    score R a Δ = ∑ i, rcost (R i) Δ (a i) (F i) :=
  le_antisymm (score_le hΔ ha F)
    (Finset.sum_le_sum fun i _ => rcost_le_of_normal hΔ (ha i).le (hF i) _)

theorem rcost_affine (R : Matrix k h ℂ) (Δ Δ' : Matrix h h ℂ) (a : ℝ) (F : Matrix k h ℂ)
    {s t : ℝ} (hst : s + t = 1) :
    rcost R (s • Δ + t • Δ') a F = s * rcost R Δ a F + t * rcost R Δ' a F := by
  have h1 : (R - F) * (s • Δ + t • Δ') * (R - F)ᴴ =
      s • ((R - F) * Δ * (R - F)ᴴ) + t • ((R - F) * Δ' * (R - F)ᴴ) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_mul]
  rw [rcost, rcost, rcost, h1, trace_add, trace_smul, trace_smul, Complex.add_re,
    Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  linear_combination (-(a * fsq F)) * hst

omit [Fintype h] in
theorem posSemidef_combo {Δ Δ' : Matrix h h ℂ} (hΔ : Δ.PosSemidef) (hΔ' : Δ'.PosSemidef)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : (s • Δ + t • Δ').PosSemidef := by
  have h1 : ∀ (r : ℝ) (M : Matrix h h ℂ), r • M = (r : ℂ) • M := fun r M => by
    ext i j; simp
  rw [h1, h1]
  exact (hΔ.smul (by exact_mod_cast hs)).add (hΔ'.smul (by exact_mod_cast ht))

theorem score_concave [DecidableEq h] {R : ι → Matrix k h ℂ} {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    ConcaveOn ℝ {Δ : Matrix h h ℂ | Δ.PosSemidef} (score R a) := by
  refine ⟨fun Δ hΔ Δ' hΔ' s t hs ht _ => posSemidef_combo hΔ hΔ' hs ht, ?_⟩
  intro Δ hΔ Δ' hΔ' s t hs ht hst
  set F := fun i => rfit (R i) (s • Δ + t • Δ') (a i)
  have h1 : score R a (s • Δ + t • Δ') =
      s * ∑ i, rcost (R i) Δ (a i) (F i) + t * ∑ i, rcost (R i) Δ' (a i) (F i) := by
    rw [score, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => rcost_affine _ _ _ _ _ hst
  rw [h1, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (score_le hΔ ha F) hs)
    (mul_le_mul_of_nonneg_left (score_le hΔ' ha F) ht)

theorem rcost_continuous (R : Matrix k h ℂ) (a : ℝ) (F : Matrix k h ℂ) :
    Continuous fun Δ : Matrix h h ℂ => rcost R Δ a F := by
  unfold rcost
  fun_prop

theorem score_usc [DecidableEq h] {R : ι → Matrix k h ℂ} {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    UpperSemicontinuousOn (score R a) {Δ : Matrix h h ℂ | Δ.PosSemidef} := by
  intro Δ hΔ y hy
  have hcont : Continuous fun Δ' : Matrix h h ℂ =>
      ∑ i, rcost (R i) Δ' (a i) (rfit (R i) Δ (a i)) :=
    continuous_finsetSum _ fun i _ => rcost_continuous _ _ _
  have h1 := (hcont.tendsto Δ).eventually (gt_mem_nhds hy)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with Δ' h2 h3
  exact (score_le h3 ha _).trans_lt h2

end

end GroupApproximation.TwoTapes
