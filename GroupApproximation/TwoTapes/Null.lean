import GroupApproximation.TwoTapes.Ideal
import GroupApproximation.TwoTapes.Collapse

/-!
# The two classical ideals

Families tending to zero along a filter, in operator norm (`opNull`) and in normalised
Hilbert--Schmidt norm (`hsNull`), are two-sided star ideals of the bounded families.
-/

namespace GroupApproximation
namespace TwoTapes

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

section Norms

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem frobSq_star (A : Matrix n n ℂ) : frobSq (star A) = frobSq A := by
  unfold frobSq
  rw [Finset.sum_comm]
  simp only [Matrix.star_apply, norm_star]

/-- The ideal inequality, left factor. -/
theorem frobSq_mul_le_left (A B : Matrix n n ℂ) : frobSq (A * B) ≤ ‖A‖ ^ 2 * frobSq B := by
  unfold frobSq
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j ↦ ‖B i j‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 fun i ↦ B i j)
  have h1 : ∑ i, ‖(A * B) i j‖ ^ 2 =
      ‖(EuclideanSpace.equiv n ℂ).symm (A.mulVec fun i ↦ B i j)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have h2 : ∑ i, ‖B i j‖ ^ 2 = ‖(WithLp.toLp 2 fun i ↦ B i j : EuclideanSpace ℂ n)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [h1, h2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The ideal inequality, right factor. -/
theorem frobSq_mul_le_right (A B : Matrix n n ℂ) : frobSq (A * B) ≤ ‖B‖ ^ 2 * frobSq A := by
  rw [← frobSq_star (A * B), star_mul, ← frobSq_star A]
  refine (frobSq_mul_le_left (star B) (star A)).trans_eq ?_
  rw [Matrix.star_eq_conjTranspose B, Matrix.l2_opNorm_conjTranspose]

omit [DecidableEq n] in
theorem hsSq_star (A : Matrix n n ℂ) : hsSq (star A) = hsSq A := by
  unfold hsSq; rw [frobSq_star]

theorem hsSq_mul_le_left {C : ℝ} {A : Matrix n n ℂ} (hA : ‖A‖ ≤ C) (B : Matrix n n ℂ) :
    hsSq (A * B) ≤ C ^ 2 * hsSq B := by
  unfold hsSq
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((frobSq_mul_le_left A B).trans ?_) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA 2) (frobSq_nonneg B)

theorem hsSq_mul_le_right {C : ℝ} {B : Matrix n n ℂ} (hB : ‖B‖ ≤ C) (A : Matrix n n ℂ) :
    hsSq (A * B) ≤ C ^ 2 * hsSq A := by
  unfold hsSq
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((frobSq_mul_le_right A B).trans ?_) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hB 2) (frobSq_nonneg A)

end Norms

variable {I : Type*} (n : I → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (l : Filter I)

/-- The bounded families which tend to zero in operator norm along `l`. -/
def opNull : StarIdeal (BoundedFamilies n) where
  toIdeal :=
    { carrier := {x | Tendsto (fun i ↦ ‖x.1 i‖) l (𝓝 0)}
      zero_mem' := by
        show Tendsto (fun i ↦ ‖(0 : Matrix (n i) (n i) ℂ)‖) l (𝓝 0)
        simp only [norm_zero]
        exact tendsto_const_nhds
      add_mem' := by
        intro x y hx hy
        have h := Tendsto.add hx hy
        rw [add_zero] at h
        exact tendsto_zero_of_le (fun i ↦ norm_nonneg _) (fun i ↦ norm_add_le (x.1 i) (y.1 i)) h
      smul_mem' := by
        rintro ⟨c, C, hC⟩ x hx
        have h := Tendsto.const_mul C hx
        rw [mul_zero] at h
        refine tendsto_zero_of_le (fun i ↦ norm_nonneg _) (fun i ↦ ?_) h
        exact (norm_mul_le (c i) (x.1 i)).trans
          (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _)) }
  isTwoSided := ⟨by
    rintro x ⟨c, C, hC⟩ hx
    have h := Tendsto.const_mul C (show Tendsto (fun i ↦ ‖x.1 i‖) l (𝓝 0) from hx)
    rw [mul_zero] at h
    refine tendsto_zero_of_le (fun i ↦ norm_nonneg _) (fun i ↦ ?_) h
    refine (norm_mul_le (x.1 i) (c i)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _)⟩
  star_mem := by
    intro x hx
    refine Tendsto.congr (fun i ↦ ?_) (show Tendsto (fun i ↦ ‖x.1 i‖) l (𝓝 0) from hx)
    show ‖x.1 i‖ = ‖star (x.1 i)‖
    rw [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]

variable {n} {l} in
theorem mem_opNull {x : BoundedFamilies n} :
    x ∈ (opNull n l).toIdeal ↔ Tendsto (fun i ↦ ‖x.1 i‖) l (𝓝 0) := Iff.rfl

/-- The bounded families which tend to zero in normalised Hilbert--Schmidt norm along `l`. -/
def hsNull : StarIdeal (BoundedFamilies n) where
  toIdeal :=
    { carrier := {x | Tendsto (fun i ↦ hsSq (x.1 i)) l (𝓝 0)}
      zero_mem' := by
        show Tendsto (fun i ↦ hsSq (0 : Matrix (n i) (n i) ℂ)) l (𝓝 0)
        simp only [hsSq_zero]
        exact tendsto_const_nhds
      add_mem' := by
        intro x y hx hy
        have h := (Tendsto.const_mul 2 hx).add (Tendsto.const_mul 2 hy)
        rw [mul_zero, add_zero] at h
        exact tendsto_zero_of_le (fun i ↦ hsSq_nonneg _) (fun i ↦ hsSq_add_le (x.1 i) (y.1 i)) h
      smul_mem' := by
        rintro ⟨c, C, hC⟩ x hx
        have h := Tendsto.const_mul (C ^ 2) hx
        rw [mul_zero] at h
        exact tendsto_zero_of_le (fun i ↦ hsSq_nonneg _)
          (fun i ↦ hsSq_mul_le_left (hC i) (x.1 i)) h }
  isTwoSided := ⟨by
    rintro x ⟨c, C, hC⟩ hx
    have h := Tendsto.const_mul (C ^ 2) (show Tendsto (fun i ↦ hsSq (x.1 i)) l (𝓝 0) from hx)
    rw [mul_zero] at h
    exact tendsto_zero_of_le (fun i ↦ hsSq_nonneg _)
      (fun i ↦ hsSq_mul_le_right (hC i) (x.1 i)) h⟩
  star_mem := by
    intro x hx
    exact Tendsto.congr (fun i ↦ (hsSq_star (x.1 i)).symm)
      (show Tendsto (fun i ↦ hsSq (x.1 i)) l (𝓝 0) from hx)

variable {n} {l} in
theorem mem_hsNull {x : BoundedFamilies n} :
    x ∈ (hsNull n l).toIdeal ↔ Tendsto (fun i ↦ hsSq (x.1 i)) l (𝓝 0) := Iff.rfl

/-- A family of unitary matrices is a bounded family. -/
def unitaryFamily {n : I → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (U : ∀ i, Matrix.unitaryGroup (n i) ℂ) : BoundedFamilies n :=
  ⟨fun i ↦ (U i).1, 1, fun i ↦ norm_unitary_le (U i).2⟩

theorem unitaryFamily_sub_one_apply {n : I → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (U : ∀ i, Matrix.unitaryGroup (n i) ℂ) (i : I) :
    (unitaryFamily U - 1 : BoundedFamilies n).1 i = (U i : Matrix (n i) (n i) ℂ) - 1 := by
  show coord i (unitaryFamily U - 1) = _
  rw [map_sub, map_one]
  rfl

theorem star_unitaryFamily_mul {n : I → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (U : ∀ i, Matrix.unitaryGroup (n i) ℂ) : star (unitaryFamily U) * unitaryFamily U = 1 :=
  bounded_ext fun i ↦ Matrix.mem_unitaryGroup_iff'.mp (U i).2

theorem unitaryFamily_mul_star {n : I → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (U : ∀ i, Matrix.unitaryGroup (n i) ℂ) : unitaryFamily U * star (unitaryFamily U) = 1 :=
  bounded_ext fun i ↦ Matrix.mem_unitaryGroup_iff.mp (U i).2

end

end TwoTapes
end GroupApproximation
