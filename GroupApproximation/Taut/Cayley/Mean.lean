import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import GroupApproximation.Taut.Cayley.Map

set_option autoImplicit false

/-!
# Means over the unit vectors

Let `μ` be a probability measure on the unit vectors and `H` the mean of `u uᵀ`. Then `L H` is the
mean of `L (u uᵀ)` for every linear map `L`. So `H` is positive with trace 1, and
`(1 - H) + 7 T H` is the mean of `(1 - u uᵀ) + (P u - u uᵀ)`.
-/

namespace GroupApproximation.Taut.Cayley

open Matrix MeasureTheory

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem linear_eq_sum (L : Matrix n n ℝ →ₗ[ℝ] ℝ) (A : Matrix n n ℝ) :
    L A = ∑ a, ∑ b, A a b * L (single a b 1) := by
  conv_lhs => rw [matrix_eq_sum_single A]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

variable {μ : Measure (n → ℝ)} [IsProbabilityMeasure μ]

omit [DecidableEq n] in
theorem integrable_mul (hμ : ∀ᵐ u ∂μ, u ⬝ᵥ u = 1) (a b : n) :
    Integrable (fun u => u a * u b) μ := by
  refine Integrable.of_bound ?_ 1 ?_
  · exact ((measurable_pi_apply a).mul (measurable_pi_apply b)).aestronglyMeasurable
  · filter_upwards [hμ] with u hu
    have h : ∀ c, u c * u c ≤ 1 := fun c => by
      rw [← hu]
      exact Finset.single_le_sum (f := fun i => u i * u i) (fun i _ => mul_self_nonneg (u i))
        (Finset.mem_univ c)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [h a, h b, mul_self_nonneg (u a + u b)]
    · linarith [h a, h b, mul_self_nonneg (u a - u b)]

theorem linear_vecMulVec (L : Matrix n n ℝ →ₗ[ℝ] ℝ) :
    (fun u : n → ℝ => L (vecMulVec u u)) =
      fun u => ∑ a, ∑ b, u a * u b * L (single a b 1) :=
  funext fun u => linear_eq_sum L (vecMulVec u u)

omit [DecidableEq n] in
theorem integrable_linear (hμ : ∀ᵐ u ∂μ, u ⬝ᵥ u = 1) (L : Matrix n n ℝ →ₗ[ℝ] ℝ) :
    Integrable (fun u => L (vecMulVec u u)) μ := by
  classical
  rw [linear_vecMulVec]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (integrable_mul hμ a b).mul_const _

omit [DecidableEq n] in
/-- A linear map of the mean is the mean of the linear map. -/
theorem linear_mean (hμ : ∀ᵐ u ∂μ, u ⬝ᵥ u = 1) {H : Matrix n n ℝ}
    (hH : ∀ a b, H a b = ∫ u, u a * u b ∂μ) (L : Matrix n n ℝ →ₗ[ℝ] ℝ) :
    L H = ∫ u, L (vecMulVec u u) ∂μ := by
  classical
  rw [linear_vecMulVec, linear_eq_sum L H, integral_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun b _ => (integrable_mul hμ a b).mul_const _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (integrable_mul hμ a b).mul_const _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_mul_const, hH]

omit [DecidableEq n] in
theorem trace_mean (hμ : ∀ᵐ u ∂μ, u ⬝ᵥ u = 1) {H : Matrix n n ℝ}
    (hH : ∀ a b, H a b = ∫ u, u a * u b ∂μ) : trace H = 1 := by
  have h := linear_mean hμ hH (traceLinearMap n ℝ ℝ)
  have h1 : ∫ u, traceLinearMap n ℝ ℝ (vecMulVec u u) ∂μ = ∫ _u, (1 : ℝ) ∂μ :=
    integral_congr_ae (by
      filter_upwards [hμ] with u hu
      exact (trace_vecMulVec u u).trans hu)
  rw [h1, integral_const, probReal_univ, one_smul] at h
  exact h

omit [DecidableEq n] in
theorem posSemidef_mean (hμ : ∀ᵐ u ∂μ, u ⬝ᵥ u = 1) {H : Matrix n n ℝ}
    (hH : ∀ a b, H a b = ∫ u, u a * u b ∂μ) : H.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (IsHermitian.ext fun a b => ?_) fun x => ?_
  · rw [star_trivial, hH, hH]
    simp only [mul_comm]
  · rw [star_trivial]
    let L : Matrix n n ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun A => x ⬝ᵥ A *ᵥ x
        map_add' := fun A B => by simp only [add_mulVec, dotProduct_add]
        map_smul' := fun c A => by
          simp only [smul_mulVec, dotProduct_smul, RingHom.id_apply] }
    have h : x ⬝ᵥ H *ᵥ x = ∫ u, x ⬝ᵥ vecMulVec u u *ᵥ x ∂μ := linear_mean hμ hH L
    rw [h]
    refine integral_nonneg fun u => ?_
    change 0 ≤ x ⬝ᵥ vecMulVec u u *ᵥ x
    rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_comm u x, smul_eq_mul]
    exact mul_self_nonneg _

/-- The mean of the Hessians is `(1 - H) + 7 T H`. -/
theorem mean_hessian {ι : Type*} [Fintype ι] (S : ι → Matrix n n ℝ)
    (hμ : ∀ᵐ u ∂μ, u ⬝ᵥ u = 1) {H K : Matrix n n ℝ} (hH : ∀ a b, H a b = ∫ u, u a * u b ∂μ)
    (hK : ∀ a b, K a b =
      ∫ u, ((1 - vecMulVec u u) + (lineProj S u - vecMulVec u u)) a b ∂μ) :
    K = (1 - H) + (7 : ℝ) • cayleyMap S H := by
  ext a b
  let L : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    (entryLinearMap (R := ℝ) (α := ℝ) a b).comp ((7 : ℝ) • cayleyMap S - LinearMap.id)
  have hL : ∀ A, L A = ((7 : ℝ) • cayleyMap S A - A) a b := fun A => rfl
  have h1 : ∫ u, ((1 - vecMulVec u u) + (lineProj S u - vecMulVec u u)) a b ∂μ =
      ∫ u, ((1 : Matrix n n ℝ) a b + L (vecMulVec u u)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hμ] with u hu
    have h7 : (7 : ℝ) • cayleyMap S (vecMulVec u u) = lineProj S u - vecMulVec u u := by
      rw [cayleyMap_vecMulVec S hu, smul_smul]
      norm_num
    rw [hL, h7]
    simp only [Matrix.add_apply, Matrix.sub_apply]
    ring
  rw [hK, h1, integral_add (integrable_const _) (integrable_linear hμ L), ← linear_mean hμ hH L,
    integral_const, probReal_univ, one_smul, hL]
  simp only [Matrix.add_apply, Matrix.sub_apply]
  ring

end GroupApproximation.Taut.Cayley
