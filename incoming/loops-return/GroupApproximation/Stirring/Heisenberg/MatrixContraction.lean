import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul

/-!
# Matrices with row and column sums at most one

The one-turn matrices of the walk in a fixed environment are means of partial permutation matrices:
they have nonnegative entries, and each row and each column has a sum of at most one.  Such a matrix
does not enlarge the sum of squares (`contraction`, formula (4.14) of the source), and
`two_ends` is the inequality (7.6) for the loss of the quadratic form over a product `B * M * A`.

The mathematics is from OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet*,
24 September 2026, Sections 4 and 7.  This file is a port of `KilledContractions.lean` in the Lean
proof that OpenAI published with it (github.com/openai/math, commit d8a83e95, Apache-2.0).  Names
and proofs are theirs; changed are the imports, the comments, repeated `open` lines and names that
differ in Mathlib v4.32.
-/

set_option autoImplicit false

open scoped Classical

noncomputable section

namespace OAI

namespace Heisenberg.MatrixContraction

variable {V : Type*} [Fintype V]

/-- Nonnegative entries, and all row sums and column sums at most one. -/
structure DoublySubstochastic (U : Matrix V V ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ U i j
  row : ∀ i, ∑ j, U i j ≤ 1
  col : ∀ j, ∑ i, U i j ≤ 1

lemma DoublySubstochastic.transpose {U : Matrix V V ℝ} (hU : DoublySubstochastic U) :
    DoublySubstochastic U.transpose := ⟨fun i j => hU.nonneg j i, hU.col, hU.row⟩

lemma DoublySubstochastic.mul {U W : Matrix V V ℝ}
    (hU : DoublySubstochastic U) (hW : DoublySubstochastic W) :
    DoublySubstochastic (U * W) := by
  constructor
  · intro i j
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hU.nonneg i k) (hW.nonneg k j))
  · intro i
    change (∑ j, ∑ k, U i k * W k j) ≤ 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact (Finset.sum_le_sum (fun k _ =>
      mul_le_of_le_one_right (hU.nonneg i k) (hW.row k))).trans (hU.row i)
  · intro j
    change (∑ i, ∑ k, U i k * W k j) ≤ 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    exact (Finset.sum_le_sum (fun k _ =>
      mul_le_of_le_one_left (hW.nonneg k j) (hU.col k))).trans (hW.col j)

lemma weighted_square (w f : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * f i) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * f i)
  simpa only [← mul_assoc, Real.mul_self_sqrt (hw _), mul_pow,
    Real.sq_sqrt (hw _)] using h

/-- Formula (4.14): such a matrix does not enlarge the sum of squares. -/
theorem contraction {U : Matrix V V ℝ} (hU : DoublySubstochastic U) (f : V → ℝ) :
    ∑ i, ((U.mulVec f) i) ^ 2 ≤ ∑ i, (f i) ^ 2 := by
  calc
    _ ≤ ∑ i, (∑ j, U i j) * (∑ j, U i j * f j ^ 2) := by
      exact Finset.sum_le_sum (fun i _ => weighted_square (U i) f (hU.nonneg i))
    _ ≤ ∑ i, ∑ j, U i j * f j ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_of_le_one_left
        (Finset.sum_nonneg (fun j _ => mul_nonneg (hU.nonneg i j) (sq_nonneg _))) (hU.row i)
    _ = ∑ j, (∑ i, U i j) * f j ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum (fun j _ => mul_le_of_le_one_left (sq_nonneg _) (hU.col j))

/-- The matrix of a partial permutation has row and column sums at most one. -/
theorem of_partial_permutation (p : V → Option V)
    (hp : ∀ i j a, p i = some a → p j = some a → i = j) :
    DoublySubstochastic (fun i j => if p j = some i then 1 else 0) := by
  constructor
  · intro i j; split_ifs <;> norm_num
  · intro i
    have hc : (Finset.univ.filter fun j => p j = some i).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro j hj k hk
      exact hp j k i (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2
    simpa only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.cast_le_one] using (show ((Finset.univ.filter fun j => p j = some i).card : ℝ) ≤ 1 by
        exact_mod_cast hc)
  · intro j
    cases hj : p j with
    | none => simp
    | some i => simp

/-- A mean of such matrices is such a matrix. -/
theorem weighted_average {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hs : ∑ a, w a = 1) (U : I → Matrix V V ℝ)
    (hU : ∀ a, DoublySubstochastic (U a)) :
    DoublySubstochastic (fun i j => ∑ a, w a * U a i j) := by
  constructor
  · intro i j
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (hw a) ((hU a).nonneg i j))
  · intro i
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ a, w a := Finset.sum_le_sum (fun a _ =>
        mul_le_of_le_one_right (hw a) ((hU a).row i))
      _ = 1 := hs
  · intro j
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ a, w a := Finset.sum_le_sum (fun a _ =>
        mul_le_of_le_one_right (hw a) ((hU a).col j))
      _ = 1 := hs

/-- The sum of squares. -/
def squareNorm (f : V → ℝ) : ℝ := ∑ i, f i ^ 2

/-- The sum of products. -/
def dot (f g : V → ℝ) : ℝ := ∑ i, f i * g i

lemma dot_half (f g : V → ℝ) :
    2 * dot f g ≤ squareNorm f + squareNorm g := by
  have h : 0 ≤ ∑ i, (f i - g i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have he : (∑ i, (f i - g i) ^ 2) = squareNorm f + squareNorm g - 2 * dot f g := by
    unfold squareNorm dot
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    ring_nf
  linarith

lemma dot_transpose (B : Matrix V V ℝ) (f g : V → ℝ) :
    dot f (B.mulVec g) = dot (B.transpose.mulVec f) g := by
  simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Formula (7.6): the quadratic form of `1 - B * M * A` is at least half of what is lost
at the two ends. -/
theorem two_ends (A M B : Matrix V V ℝ) (hM : DoublySubstochastic M) (f : V → ℝ) :
    squareNorm f - dot f ((B * M * A).mulVec f) ≥
      ((squareNorm f - squareNorm (A.mulVec f)) +
       (squareNorm f - squareNorm (B.transpose.mulVec f))) / 2 := by
  have he : (B * M * A).mulVec f = B.mulVec (M.mulVec (A.mulVec f)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [he, dot_transpose]
  have h := dot_half (B.transpose.mulVec f) (M.mulVec (A.mulVec f))
  have hc := contraction hM (A.mulVec f)
  change squareNorm (M.mulVec (A.mulVec f)) ≤ squareNorm (A.mulVec f) at hc
  linarith

end Heisenberg.MatrixContraction

end OAI
