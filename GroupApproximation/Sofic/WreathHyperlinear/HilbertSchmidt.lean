import GroupApproximation.Sofic.HyperlinearScalar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The normalized Hilbert--Schmidt norm, with square roots

`Sofic.HyperlinearScalar` works with the squared norm `hsNormSq`.  The wreath
product argument adds up many small errors, so here the norm itself is used:
`nrm A = √(hsq A)`, with the triangle inequality, invariance under unitaries,
contraction by projections, and multiplicativity under Kronecker products.
-/

namespace GroupApproximation.WreathHyp

open Matrix
open scoped Kronecker

/-- A finite nonempty type regarded as a finite model. -/
abbrev asModel (I : Type) [Fintype I] [DecidableEq I] : FiniteModel :=
  ⟨I, inferInstance, inferInstance⟩

section Norm

variable {I : Type} [Fintype I]

/-- The squared normalized Hilbert--Schmidt norm on matrices over any finite type. -/
noncomputable def hsq (A : Matrix I I ℂ) : ℝ :=
  (∑ i, ∑ j, Complex.normSq (A i j)) / Fintype.card I

/-- The normalized Hilbert--Schmidt norm. -/
noncomputable def nrm (A : Matrix I I ℂ) : ℝ := Real.sqrt (hsq A)

/-- The squared distance of `Sofic.Hyperlinear` is the squared norm of the difference. -/
theorem hsq_sub_eq (Y : FiniteModel) (A B : Matrix Y Y ℂ) :
    hsq (A - B) = hsDistSq Y A B := rfl

theorem hsq_nonneg (A : Matrix I I ℂ) : 0 ≤ hsq A :=
  div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Complex.normSq_nonneg _)
    (Nat.cast_nonneg _)

theorem nrm_nonneg (A : Matrix I I ℂ) : 0 ≤ nrm A := Real.sqrt_nonneg _

theorem nrm_sq (A : Matrix I I ℂ) : nrm A ^ 2 = hsq A := Real.sq_sqrt (hsq_nonneg A)

theorem nrm_le_of_hsq_le {A : Matrix I I ℂ} {b : ℝ} (hb : 0 ≤ b)
    (h : hsq A ≤ b ^ 2) : nrm A ≤ b :=
  Real.sqrt_le_iff.mpr ⟨hb, h⟩

theorem le_nrm_of_le_hsq {A : Matrix I I ℂ} {b : ℝ} (hb : 0 < b)
    (h : b ^ 2 ≤ hsq A) : b ≤ nrm A :=
  (Real.le_sqrt' hb).mpr h

/-- The entries of a matrix as a vector of a Euclidean space. -/
noncomputable def entryVec (A : Matrix I I ℂ) : EuclideanSpace ℂ (I × I) :=
  WithLp.toLp 2 (fun p : I × I ↦ A p.1 p.2)

theorem nrm_eq (A : Matrix I I ℂ) :
    nrm A = ‖entryVec A‖ / Real.sqrt (Fintype.card I) := by
  have h : (∑ i, ∑ j, Complex.normSq (A i j))
      = ∑ p : I × I, ‖entryVec A p‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact Complex.normSq_eq_norm_sq (A i j)
  rw [nrm, hsq, h, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    EuclideanSpace.norm_eq]

omit [Fintype I] in
theorem entryVec_add (A B : Matrix I I ℂ) :
    entryVec (A + B) = entryVec A + entryVec B := rfl

theorem nrm_add_le (A B : Matrix I I ℂ) : nrm (A + B) ≤ nrm A + nrm B := by
  rw [nrm_eq, nrm_eq, nrm_eq, entryVec_add, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

@[simp] theorem nrm_zero : nrm (0 : Matrix I I ℂ) = 0 := by
  simp [nrm, hsq]

@[simp] theorem nrm_neg (A : Matrix I I ℂ) : nrm (-A) = nrm A := by
  simp [nrm, hsq]

theorem nrm_sub_le (A B : Matrix I I ℂ) : nrm (A - B) ≤ nrm A + nrm B := by
  rw [sub_eq_add_neg]
  exact (nrm_add_le _ _).trans_eq (by rw [nrm_neg])

theorem nrm_sub_comm (A B : Matrix I I ℂ) : nrm (A - B) = nrm (B - A) := by
  rw [← nrm_neg (A - B), neg_sub]

theorem nrm_sub_le_sub_add_sub (A B C : Matrix I I ℂ) :
    nrm (A - C) ≤ nrm (A - B) + nrm (B - C) := by
  have h : A - C = (A - B) + (B - C) := (sub_add_sub_cancel A B C).symm
  rw [h]
  exact nrm_add_le _ _

theorem nrm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix I I ℂ) :
    nrm (∑ x ∈ s, f x) ≤ ∑ x ∈ s, nrm (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nrm_add_le _ _).trans (add_le_add le_rfl ih)

/-- A sum of at most `#s` terms, each at most `b`. -/
theorem nrm_sum_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → Matrix I I ℂ)
    {b : ℝ} (h : ∀ x ∈ s, nrm (f x) ≤ b) :
    nrm (∑ x ∈ s, f x) ≤ (s.card : ℝ) * b := by
  refine (nrm_sum_le s f).trans ?_
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]

end Norm

section Unitary

variable {I : Type} [Fintype I] [DecidableEq I]

theorem mul_conjTranspose_of_mem {U : Matrix I I ℂ}
    (hU : U ∈ Matrix.unitaryGroup I ℂ) : U * Uᴴ = 1 := by
  have h := hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at h
  exact h

theorem conjTranspose_mul_of_mem {U : Matrix I I ℂ}
    (hU : U ∈ Matrix.unitaryGroup I ℂ) : Uᴴ * U = 1 := by
  have h := hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h
  exact h

theorem mem_of_mul_conjTranspose {U : Matrix I I ℂ} (h : U * Uᴴ = 1) :
    U ∈ Matrix.unitaryGroup I ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact h

theorem mem_of_conjTranspose_mul {U : Matrix I I ℂ} (h : Uᴴ * U = 1) :
    U ∈ Matrix.unitaryGroup I ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  exact h

theorem conjTranspose_mem {U : Matrix I I ℂ}
    (hU : U ∈ Matrix.unitaryGroup I ℂ) : Uᴴ ∈ Matrix.unitaryGroup I ℂ := by
  apply mem_of_mul_conjTranspose
  rw [Matrix.conjTranspose_conjTranspose]
  exact conjTranspose_mul_of_mem hU

theorem hsq_smul (c : ℂ) (A : Matrix I I ℂ) :
    hsq (c • A) = Complex.normSq c * hsq A :=
  hsNormSq_smul (asModel I) c A

theorem nrm_smul (c : ℂ) (A : Matrix I I ℂ) : nrm (c • A) = ‖c‖ * nrm A := by
  rw [nrm, hsq_smul, Real.sqrt_mul (Complex.normSq_nonneg c),
    Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg c)]
  rfl

theorem hsq_conjTranspose (A : Matrix I I ℂ) : hsq Aᴴ = hsq A :=
  hsNormSq_conjTranspose (asModel I) A

theorem nrm_conjTranspose (A : Matrix I I ℂ) : nrm Aᴴ = nrm A := by
  rw [nrm, hsq_conjTranspose]
  rfl

variable [Nonempty I]

theorem hsq_mul_left {U : Matrix I I ℂ} (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (A : Matrix I I ℂ) : hsq (U * A) = hsq A :=
  hsNormSq_mul_left (asModel I) hU Fintype.card_pos A

omit [Nonempty I] in
theorem hsq_mul_right {U : Matrix I I ℂ} (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (A : Matrix I I ℂ) : hsq (A * U) = hsq A :=
  hsNormSq_mul_right (asModel I) hU A

theorem nrm_mul_left {U : Matrix I I ℂ} (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (A : Matrix I I ℂ) : nrm (U * A) = nrm A := by
  rw [nrm, hsq_mul_left hU]
  rfl

omit [Nonempty I] in
theorem nrm_mul_right {U : Matrix I I ℂ} (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (A : Matrix I I ℂ) : nrm (A * U) = nrm A := by
  rw [nrm, hsq_mul_right hU]
  rfl

theorem hsq_of_mem {U : Matrix I I ℂ} (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    hsq U = 1 := by
  have h : (∑ i, ∑ j, Complex.normSq (U i j)) = (Fintype.card I : ℝ) :=
    sum_normSq_of_unitary (asModel I) hU
  rw [hsq, h]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem nrm_one : nrm (1 : Matrix I I ℂ) = 1 := by
  rw [nrm, hsq_of_mem (Submonoid.one_mem _), Real.sqrt_one]

omit [Nonempty I] in
/-- Scaling by a number of absolute value at most one does not increase the norm. -/
theorem nrm_smul_le {c : ℂ} (hc : ‖c‖ ≤ 1) (A : Matrix I I ℂ) :
    nrm (c • A) ≤ nrm A := by
  rw [nrm_smul]
  exact mul_le_of_le_one_left (nrm_nonneg A) hc

/-- Multiplying by `w - 1`, with `w` unitary, at most doubles the norm. -/
theorem nrm_sub_one_mul_le {w : Matrix I I ℂ} (hw : w ∈ Matrix.unitaryGroup I ℂ)
    (A : Matrix I I ℂ) : nrm ((w - 1) * A) ≤ 2 * nrm A := by
  rw [Matrix.sub_mul, Matrix.one_mul]
  refine (nrm_sub_le _ _).trans ?_
  rw [nrm_mul_left hw]
  linarith

omit [Nonempty I] in
theorem nrm_mul_sub_one_le {w : Matrix I I ℂ} (hw : w ∈ Matrix.unitaryGroup I ℂ)
    (A : Matrix I I ℂ) : nrm (A * (w - 1)) ≤ 2 * nrm A := by
  rw [Matrix.mul_sub, Matrix.mul_one]
  refine (nrm_sub_le _ _).trans ?_
  rw [nrm_mul_right hw]
  linarith

/-! ## Two unitaries up to a scalar -/

/-- The squared distance from `A` to `c • B`, for unitary `A` and `B`. -/
theorem hsq_sub_smul {A B : Matrix I I ℂ} (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (hB : B ∈ Matrix.unitaryGroup I ℂ) (c : ℂ) :
    hsq (A - c • B)
      = 1 - 2 * (((starRingEnd ℂ) c) * normTrace (asModel I) (A * Bᴴ)).re
        + Complex.normSq c := by
  have hBs : Bᴴ ∈ Matrix.unitaryGroup I ℂ := conjTranspose_mem hB
  have hABs : A * Bᴴ ∈ Matrix.unitaryGroup I ℂ := Submonoid.mul_mem _ hA hBs
  have hexp : (A - c • B) * Bᴴ = A * Bᴴ - c • (1 : Matrix I I ℂ) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, mul_conjTranspose_of_mem hB]
  rw [← hsq_mul_right hBs, hexp]
  exact hsNormSq_sub_smul_one (asModel I) hABs Fintype.card_pos c

/-- No scalar brings `B` closer to `A` than the trace defect. -/
theorem one_sub_normSq_le {A B : Matrix I I ℂ} (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (hB : B ∈ Matrix.unitaryGroup I ℂ) (c : ℂ) :
    1 - Complex.normSq (normTrace (asModel I) (A * Bᴴ)) ≤ hsq (A - c • B) := by
  rw [hsq_sub_smul hA hB]
  set z : ℂ := normTrace (asModel I) (A * Bᴴ)
  have h := Complex.normSq_nonneg (c - z)
  have hexp : Complex.normSq (c - z)
      = Complex.normSq c + Complex.normSq z - 2 * (((starRingEnd ℂ) c) * z).re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  linarith

/-- With `c` the normalized trace the defect is attained. -/
theorem hsq_sub_normTrace_smul {A B : Matrix I I ℂ}
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (hB : B ∈ Matrix.unitaryGroup I ℂ) :
    hsq (A - normTrace (asModel I) (A * Bᴴ) • B)
      = 1 - Complex.normSq (normTrace (asModel I) (A * Bᴴ)) := by
  rw [hsq_sub_smul hA hB]
  set z : ℂ := normTrace (asModel I) (A * Bᴴ)
  have hexp : (((starRingEnd ℂ) z) * z).re = Complex.normSq z := by
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [hexp]
  ring

theorem norm_normTrace_le_one {A B : Matrix I I ℂ}
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (hB : B ∈ Matrix.unitaryGroup I ℂ) :
    ‖normTrace (asModel I) (A * Bᴴ)‖ ≤ 1 := by
  have h : Complex.normSq (normTrace (asModel I) (A * Bᴴ)) ≤ 1 :=
    normSq_normTrace_le_one (asModel I)
      (Submonoid.mul_mem _ hA (conjTranspose_mem hB)) Fintype.card_pos
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (normTrace (asModel I) (A * Bᴴ))]

end Unitary

/-! ## Projections -/

section Projection

variable {I : Type} [Fintype I]

/-- A self-adjoint idempotent matrix. -/
structure IsProj (P : Matrix I I ℂ) : Prop where
  herm : Pᴴ = P
  idem : P * P = P

variable [DecidableEq I]

/-- The reflection `2P - 1` of a projection is unitary. -/
theorem IsProj.reflection_mem {P : Matrix I I ℂ} (h : IsProj P) :
    P + P - 1 ∈ Matrix.unitaryGroup I ℂ := by
  apply mem_of_mul_conjTranspose
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, h.herm]
  have hexp : (P + P - 1) * (P + P - 1)
      = (P * P + P * P + (P * P + P * P)) - (P + P + (P + P)) + 1 := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one]
    abel
  rw [hexp, h.idem, sub_self, zero_add]

/-- Multiplying by a projection on the left does not increase the norm. -/
theorem IsProj.nrm_mul_le [Nonempty I] {P : Matrix I I ℂ} (h : IsProj P)
    (A : Matrix I I ℂ) : nrm (P * A) ≤ nrm A := by
  have hsplit : (2 : ℂ) • (P * A) = A + (P + P - 1) * A := by
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, two_smul]
    abel
  have h1 : nrm ((2 : ℂ) • (P * A)) = 2 * nrm (P * A) := by
    rw [nrm_smul]
    norm_num
  have h2 : nrm (A + (P + P - 1) * A) ≤ nrm A + nrm A := by
    refine (nrm_add_le _ _).trans_eq ?_
    rw [nrm_mul_left h.reflection_mem]
  rw [← hsplit, h1] at h2
  linarith

/-- Multiplying by a projection on the right does not increase the norm. -/
theorem IsProj.nrm_mul_right_le [Nonempty I] {P : Matrix I I ℂ} (h : IsProj P)
    (A : Matrix I I ℂ) : nrm (A * P) ≤ nrm A := by
  have h1 : nrm (A * P) = nrm (P * Aᴴ) := by
    rw [← nrm_conjTranspose (A * P), Matrix.conjTranspose_mul, h.herm]
  rw [h1, ← nrm_conjTranspose A]
  exact h.nrm_mul_le _

/-- Conjugating a projection by a unitary gives a projection. -/
theorem IsProj.conj {P U : Matrix I I ℂ} (h : IsProj P)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) : IsProj (U * P * Uᴴ) where
  herm := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, h.herm, Matrix.mul_assoc]
  idem := by
    calc U * P * Uᴴ * (U * P * Uᴴ) = U * P * (Uᴴ * U) * P * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (P * P) * Uᴴ := by
          rw [conjTranspose_mul_of_mem hU, Matrix.mul_one, Matrix.mul_assoc U P P]
      _ = U * P * Uᴴ := by rw [h.idem]

end Projection

/-! ## Kronecker products -/

section Kronecker

variable {I J : Type} [Fintype I] [Fintype J]

theorem hsq_kronecker (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    hsq (A ⊗ₖ B) = hsq A * hsq B := by
  have hsum : (∑ p : I × J, ∑ q : I × J, Complex.normSq ((A ⊗ₖ B) p q))
      = (∑ i, ∑ j, Complex.normSq (A i j)) * (∑ k, ∑ l, Complex.normSq (B k l)) := by
    calc (∑ p : I × J, ∑ q : I × J, Complex.normSq ((A ⊗ₖ B) p q))
        = ∑ i, ∑ k, ∑ j, ∑ l, Complex.normSq (A i j) * Complex.normSq (B k l) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Matrix.kronecker_apply, Complex.normSq_mul]
      _ = ∑ i, ∑ k, (∑ j, Complex.normSq (A i j)) * (∑ l, Complex.normSq (B k l)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          exact (Finset.sum_mul_sum _ _ _ _).symm
      _ = _ := (Finset.sum_mul_sum _ _ _ _).symm
  rw [hsq, hsq, hsq, hsum, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm]

theorem nrm_kronecker (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    nrm (A ⊗ₖ B) = nrm A * nrm B := by
  rw [nrm, hsq_kronecker, Real.sqrt_mul (hsq_nonneg A)]
  rfl

omit [Fintype I] [Fintype J] in
theorem sub_kron (A B : Matrix I I ℂ) (C : Matrix J J ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.kronecker_apply, Matrix.sub_apply, sub_mul]

omit [Fintype I] [Fintype J] in
theorem kron_sub (A : Matrix I I ℂ) (B C : Matrix J J ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.kronecker_apply, Matrix.sub_apply, mul_sub]

variable [DecidableEq I] [DecidableEq J]

theorem kronecker_mem {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (hB : B ∈ Matrix.unitaryGroup J ℂ) :
    A ⊗ₖ B ∈ Matrix.unitaryGroup (I × J) ℂ := by
  apply mem_of_mul_conjTranspose
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    mul_conjTranspose_of_mem hA, mul_conjTranspose_of_mem hB,
    Matrix.one_kronecker_one]

/-- `A ⊗ 1` and `1 ⊗ B` commute. -/
theorem kronecker_one_comm (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    (A ⊗ₖ (1 : Matrix J J ℂ)) * ((1 : Matrix I I ℂ) ⊗ₖ B)
      = ((1 : Matrix I I ℂ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix J J ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

end Kronecker

end GroupApproximation.WreathHyp
