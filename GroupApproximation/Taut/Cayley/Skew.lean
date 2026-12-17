import GroupApproximation.Taut.Cayley.Map
import GroupApproximation.Taut.Det.Instances

set_option autoImplicit false

/-!
# The lines of the complex and quaternionic hyperbolic spaces

For anticommuting complex structures `J i` that are isometries, one for a complex space and three
for a quaternionic space, the line through the unit vector `u` is the span of `u` and the `J i u`.
The projection `P u` to it has rank `δ`, where `δ - 1` is the number of the `J i`, and the mean `T`
of `J A Jᵀ` satisfies `T (u uᵀ) = (P u - u uᵀ) / (δ - 1)`. So `T` is the map of the general
inequality in `GroupApproximation.Taut.Det`, as the one for nine involutions is for the Cayley plane.
-/

namespace GroupApproximation.Taut.Cayley

open Matrix

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- Anticommuting complex structures that are isometries. One of them is the structure of a complex
space; three of them, with `J 0 * J 1 = J 2`, are the structure of a quaternionic space. -/
structure IsSkewSystem (J : ι → Matrix n n ℝ) : Prop where
  skew : ∀ i, (J i)ᵀ = -J i
  sq : ∀ i, J i * J i = -1
  anti : ∀ i j, i ≠ j → J i * J j + J j * J i = 0

variable [Fintype ι]

section

omit [DecidableEq n]

/-- The projection to the complex or quaternionic line through the unit vector `u`. -/
def skewProj (J : ι → Matrix n n ℝ) (u : n → ℝ) : Matrix n n ℝ :=
  vecMulVec u u + ∑ i, vecMulVec (J i *ᵥ u) (J i *ᵥ u)

/-- `T (u uᵀ) = (P u - u uᵀ) / (δ - 1)`. -/
theorem meanConj_vecMulVec (J : ι → Matrix n n ℝ) (u : n → ℝ) :
    Det.meanConj J (vecMulVec u u) =
      (1 / Fintype.card ι : ℝ) • (skewProj J u - vecMulVec u u) := by
  rw [Det.meanConj_apply, skewProj, add_sub_cancel_left]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Det.conj_vecMulVec (J i) u

end

variable {J : ι → Matrix n n ℝ}

namespace IsSkewSystem

variable (hJ : IsSkewSystem J)
include hJ

omit [Fintype ι] in
theorem transpose_mul_self (i : ι) : (J i)ᵀ * J i = 1 := by
  rw [hJ.skew, Matrix.neg_mul, hJ.sq, neg_neg]

omit [Fintype ι] in
theorem length (i : ι) (u : n → ℝ) : (J i *ᵥ u) ⬝ᵥ (J i *ᵥ u) = u ⬝ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hJ.transpose_mul_self, one_mulVec]

omit [Fintype ι] in
theorem orth (i : ι) (u : n → ℝ) : u ⬝ᵥ J i *ᵥ u = 0 := by
  have h := dotProduct_transpose_mulVec (J i) u
  rw [hJ.skew, neg_mulVec, dotProduct_neg] at h
  linarith

omit [Fintype ι] in
theorem orth_ne {i j : ι} (hij : i ≠ j) (u : n → ℝ) :
    (J i *ᵥ u) ⬝ᵥ (J j *ᵥ u) = 0 := by
  have h1 : ∀ k l, (J k *ᵥ u) ⬝ᵥ (J l *ᵥ u) = -(u ⬝ᵥ (J k * J l) *ᵥ u) := by
    intro k l
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hJ.skew, neg_mulVec,
      mulVec_mulVec, neg_dotProduct, dotProduct_comm]
  have h2 : u ⬝ᵥ (J i * J j + J j * J i) *ᵥ u = 0 := by
    rw [hJ.anti i j hij, zero_mulVec, dotProduct_zero]
  rw [add_mulVec, dotProduct_add] at h2
  have h3 := h1 i j
  have h4 := h1 j i
  rw [dotProduct_comm] at h4
  linarith

/-- `P u` is a projection of rank `δ` that fixes the unit vector `u`. -/
theorem isLineProj {u : n → ℝ} (hu : u ⬝ᵥ u = 1) :
    IsLineProj (skewProj J u) u (Fintype.card ι + 1) := by
  have hf : skewProj J u *ᵥ u = u := by
    rw [skewProj, add_mulVec, vecMulVec_mulVec, hu, op_smul_eq_smul, one_smul, sum_mulVec,
      Finset.sum_eq_zero, add_zero]
    intro i _
    rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_comm, hJ.orth, zero_smul]
  have hfi : ∀ i, skewProj J u *ᵥ J i *ᵥ u = J i *ᵥ u := by
    intro i
    rw [skewProj, add_mulVec, vecMulVec_mulVec, hJ.orth, op_smul_eq_smul, zero_smul,
      zero_add, sum_mulVec, Finset.sum_eq_single i]
    · rw [vecMulVec_mulVec, op_smul_eq_smul, hJ.length, hu, one_smul]
    · intro j _ hj
      rw [vecMulVec_mulVec, op_smul_eq_smul, hJ.orth_ne hj, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hP : skewProj J u * skewProj J u = skewProj J u := by
    have h : skewProj J u * (vecMulVec u u + ∑ i, vecMulVec (J i *ᵥ u) (J i *ᵥ u)) =
        vecMulVec u u + ∑ i, vecMulVec (J i *ᵥ u) (J i *ᵥ u) := by
      rw [Matrix.mul_add, Matrix.mul_sum, mul_vecMulVec, hf]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [mul_vecMulVec, hfi]
    exact h
  refine ⟨?_, hP, hf, rank_eq_of_trace hP ?_⟩
  · simp only [skewProj, transpose_add, transpose_sum, transpose_vecMulVec]
  · rw [skewProj, trace_add, trace_sum, trace_vecMulVec, hu,
      Finset.sum_congr rfl fun i _ => (trace_vecMulVec _ _).trans
        ((hJ.length i u).trans hu),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_add,
      Nat.cast_one, add_comm]

/-- The mean of `J A Jᵀ` preserves the identity, the trace and positivity. -/
theorem bistochastic [Nonempty ι] : Det.Bistochastic (Det.meanConj J) :=
  Det.bistochastic_meanConj hJ.transpose_mul_self

end IsSkewSystem

end GroupApproximation.Taut.Cayley
