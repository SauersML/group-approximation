import GroupApproximation.TwoTapes.Diagonal
import GroupApproximation.TwoTapes.Null
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.NoncommRing

/-!
# The active space of a tuple of symmetries

A symmetry is a matrix `V` with `V = V*` and `V² = 1`.  A finite tuple of symmetries is the identity
off the span of its minus eigenspaces.  `exists_active` gives an isometry `J` onto that span, of
dimension at most the sum of the ranks of `V s - 1`.  `corner J` embeds matrices on the active space
into all matrices by the identity on the complement; it is multiplicative.
-/

namespace GroupApproximation
namespace TwoTapes

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

section Corner

theorem corner_ring_identity {R : Type*} [Ring R] (X Y P : R) :
    (X + (1 - P)) * (Y + (1 - P)) =
      X * Y + (X - X * P) + (Y - P * Y) + (1 - P - (P - P * P)) := by
  noncomm_ring

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- Extend a matrix on the active space by the identity on the orthogonal complement. -/
def corner (J : Matrix n k ℂ) (hJ : Jᴴ * J = 1) : Matrix k k ℂ →* Matrix n n ℂ where
  toFun a := J * a * Jᴴ + (1 - J * Jᴴ)
  map_one' := by rw [Matrix.mul_one, add_sub_cancel]
  map_mul' a b := by
    have h1 : J * a * Jᴴ * (J * b * Jᴴ) = J * (a * b) * Jᴴ := by
      calc J * a * Jᴴ * (J * b * Jᴴ) = J * a * (Jᴴ * J) * b * Jᴴ := by
            simp only [Matrix.mul_assoc]
        _ = J * (a * b) * Jᴴ := by rw [hJ, Matrix.mul_one, Matrix.mul_assoc J a b]
    have h2 : J * a * Jᴴ * (J * Jᴴ) = J * a * Jᴴ := by
      calc J * a * Jᴴ * (J * Jᴴ) = J * a * (Jᴴ * J) * Jᴴ := by simp only [Matrix.mul_assoc]
        _ = J * a * Jᴴ := by rw [hJ, Matrix.mul_one]
    have h3 : J * Jᴴ * (J * b * Jᴴ) = J * b * Jᴴ := by
      calc J * Jᴴ * (J * b * Jᴴ) = J * (Jᴴ * J) * b * Jᴴ := by simp only [Matrix.mul_assoc]
        _ = J * b * Jᴴ := by rw [hJ, Matrix.mul_one]
    have h4 : J * Jᴴ * (J * Jᴴ) = J * Jᴴ := by
      calc J * Jᴴ * (J * Jᴴ) = J * (Jᴴ * J) * Jᴴ := by simp only [Matrix.mul_assoc]
        _ = J * Jᴴ := by rw [hJ, Matrix.mul_one]
    rw [corner_ring_identity, h1, h2, h3, h4]
    simp only [sub_self, add_zero, sub_zero]

theorem corner_apply (J : Matrix n k ℂ) (hJ : Jᴴ * J = 1) (a : Matrix k k ℂ) :
    corner J hJ a = J * a * Jᴴ + (1 - J * Jᴴ) := rfl

theorem corner_sub (J : Matrix n k ℂ) (hJ : Jᴴ * J = 1) (a b : Matrix k k ℂ) :
    corner J hJ a - corner J hJ b = J * (a - b) * Jᴴ := by
  rw [corner_apply, corner_apply, Matrix.mul_sub, Matrix.sub_mul]
  abel

omit [DecidableEq n] in
theorem frobSq_corner {J : Matrix n k ℂ} (hJ : Jᴴ * J = 1) (a : Matrix k k ℂ) :
    frobSq (J * a * Jᴴ) = frobSq a := by
  rw [frobSq_mul_right_of_isometry hJ, frobSq_mul_left_of_isometry hJ]

end Corner

section Rank

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem rank_add_le (A B : Matrix n n ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have h : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [DecidableEq n] in
theorem rank_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

omit [DecidableEq n] in
/-- A matrix that factors through a space of dimension `k` has rank at most `k`. -/
theorem rank_le_of_factor {k : Type*} [Fintype k] {J : Matrix n k ℂ} {A : Matrix n n ℂ}
    (h : J * Jᴴ * A = A) : A.rank ≤ Fintype.card k := by
  rw [← h, Matrix.mul_assoc]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

theorem card_eigenvalues_ne_zero {x : Matrix n n ℂ} (hx : x.IsHermitian) :
    (Finset.univ.filter fun i ↦ hx.eigenvalues i ≠ 0).card = x.rank := by
  rw [hx.rank_eq_card_non_zero_eigs, Fintype.card_subtype]

theorem abs_eigenvalues_le {x : Matrix n n ℂ} (hx : x.IsHermitian) (i : n) :
    ‖(hx.eigenvalues i : ℂ)‖ ≤ ‖x‖ := by
  have h := norm_dg hx.eigenvectorUnitary.2 hx.eigenvectorUnitary.2
    fun i ↦ (hx.eigenvalues i : ℂ)
  rw [← eq_dg hx] at h
  rw [h]
  exact norm_le_pi_norm (fun i ↦ (hx.eigenvalues i : ℂ)) i

theorem dg_injective {U W : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (hW : W ∈ Matrix.unitaryGroup n ℂ) {v w : n → ℂ} (h : dg U v W = dg U w W) : v = w := by
  refine sub_eq_zero.mp (norm_eq_zero.mp ?_)
  rw [← norm_dg hU hW, ← dg_sub, h, sub_self, norm_zero]

omit [DecidableEq n] in
theorem frobSq_eq_zero {m : Type*} [Fintype m] {A : Matrix m n ℂ} (h : frobSq A = 0) : A = 0 := by
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖A i j‖).mp h i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖A i j‖).mp h1 j
    (Finset.mem_univ _)
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)

end Rank

section Symmetry

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem symmetry_mem {V : Matrix n n ℂ} (hsa : star V = V) (hsq : V * V = 1) :
    V ∈ Matrix.unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, hsa, hsq]

theorem symmetry_sub_one_isHermitian {V : Matrix n n ℂ} (hsa : star V = V) :
    (V - 1).IsHermitian := by
  show (V - 1)ᴴ = V - 1
  rw [← star_eq_conjTranspose, star_sub, hsa, star_one]

theorem symmetry_sub_one_sq {V : Matrix n n ℂ} (hsq : V * V = 1) :
    (V - 1) * (V - 1) = (-2 : ℂ) • (V - 1) := by
  have h : (V - 1) * (V - 1) = V * V - V - V + 1 := by noncomm_ring
  rw [h, hsq, smul_sub, neg_smul, neg_smul, two_smul, two_smul]
  abel

/-- For a symmetry the squared Hilbert--Schmidt norm of `V - 1` counts the minus eigenvalues. -/
theorem frobSq_symmetry_sub_one {V : Matrix n n ℂ} (hsa : star V = V) (hsq : V * V = 1) :
    frobSq (V - 1) = 4 * (V - 1).rank := by
  have hE := symmetry_sub_one_isHermitian hsa
  have hsq' := symmetry_sub_one_sq hsq
  have hU := hE.eigenvectorUnitary.2
  -- every eigenvalue is `0` or `-2`
  have heig : ∀ i, hE.eigenvalues i * hE.eigenvalues i = -2 * hE.eigenvalues i := by
    have h1 : dg hE.eigenvectorUnitary.1 ((fun i ↦ (hE.eigenvalues i : ℂ)) *
        fun i ↦ (hE.eigenvalues i : ℂ)) hE.eigenvectorUnitary.1 =
        dg hE.eigenvectorUnitary.1 (fun i ↦ (-2 : ℂ) * (hE.eigenvalues i : ℂ))
          hE.eigenvectorUnitary.1 := by
      rw [← dg_mul _ _ _ _ hU, ← eq_dg hE, hsq']
      conv_lhs => rw [eq_dg hE]
      unfold dg
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    intro i
    have h2 := congrFun (dg_injective hU hU h1) i
    simp only [Pi.mul_apply] at h2
    exact_mod_cast h2
  have h3 : ((frobSq (V - 1) : ℝ) : ℂ) =
      ((∑ i, -2 * hE.eigenvalues i : ℝ) : ℂ) := by
    rw [frobSq_eq_trace, hE.eq, hsq', trace_smul, hE.trace_eq_sum_eigenvalues, smul_eq_mul,
      Finset.mul_sum]
    push_cast
    rfl
  have h4 : frobSq (V - 1) = ∑ i, -2 * hE.eigenvalues i := by exact_mod_cast h3
  rw [h4, ← card_eigenvalues_ne_zero hE, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h0 : hE.eigenvalues i = 0
  · simp [h0]
  · have h5 : hE.eigenvalues i = -2 := mul_right_cancel₀ h0 (heig i)
    rw [if_pos h0, h5]
    norm_num

end Symmetry

/-- **The active space.** -/
theorem exists_active {ι : Type*} [Fintype ι] {n : Type} [Fintype n] [DecidableEq n]
    (V : ι → Matrix n n ℂ) (hsa : ∀ s, star (V s) = V s) (hsq : ∀ s, V s * V s = 1) :
    ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (J : Matrix n k ℂ), Jᴴ * J = 1 ∧
      (∀ s, J * Jᴴ * (V s - 1) = V s - 1) ∧ Fintype.card k ≤ ∑ s, (V s - 1).rank := by
  classical
  let X : Matrix n n ℂ := ∑ s, (V s - 1)
  have hX : X.IsHermitian := by
    show Xᴴ = X
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun s _ ↦ symmetry_sub_one_isHermitian (hsa s)
  let U : Matrix n n ℂ := hX.eigenvectorUnitary.1
  have hU : U ∈ Matrix.unitaryGroup n ℂ := hX.eigenvectorUnitary.2
  let ξ : n → ℝ := hX.eigenvalues
  let J : Matrix n {i // ξ i ≠ 0} ℂ := U.submatrix id Subtype.val
  have hJ : Jᴴ * J = 1 := by
    show (U.submatrix id Subtype.val)ᴴ * U.submatrix id Subtype.val = 1
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ id _ Function.bijective_id,
      ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU]
    exact submatrix_one _ Subtype.val_injective
  have hP : J * Jᴴ = dg U (fun i ↦ if ξ i ≠ 0 then 1 else 0) U := by
    ext a b
    unfold dg
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have h1 : ∀ i, (U * diagonal fun i ↦ if ξ i ≠ 0 then (1 : ℂ) else 0) a i * (star U) i b =
        if ξ i ≠ 0 then U a i * star (U b i) else 0 := by
      intro i
      rw [mul_diagonal, star_apply]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, ← Finset.sum_filter,
      Finset.sum_subtype (Finset.univ.filter fun i ↦ ξ i ≠ 0) (p := fun i ↦ ξ i ≠ 0)
        (fun i ↦ by simp)]
    rfl
  have hQ : 1 - J * Jᴴ = dg U (fun i ↦ if ξ i ≠ 0 then 0 else 1) U := by
    rw [hP, ← dg_one hU, dg_sub]
    congr 1
    ext i
    simp only [Pi.sub_apply, Pi.one_apply]
    split_ifs <;> simp
  have hXQ : X * (1 - J * Jᴴ) = 0 := by
    rw [hQ]
    conv_lhs => rw [eq_dg hX]
    rw [dg_mul _ _ _ _ hU]
    have h0 : ((fun i ↦ (hX.eigenvalues i : ℂ)) * fun i ↦ if ξ i ≠ 0 then (0 : ℂ) else 1) = 0 := by
      ext i
      simp only [Pi.mul_apply, Pi.zero_apply]
      split_ifs with h
      · rw [mul_zero]
      · rw [show hX.eigenvalues i = 0 from not_not.mp h]; simp
    rw [h0]
    unfold dg
    rw [show diagonal (0 : n → ℂ) = 0 from diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
  -- each summand is killed as well, because the summands are all negative
  have hzero : ∑ s, frobSq ((V s - 1) * (1 - J * Jᴴ)) = 0 := by
    have h1 : ((∑ s, frobSq ((V s - 1) * (1 - J * Jᴴ)) : ℝ) : ℂ) = 0 := by
      push_cast
      have h2 : ∀ s, ((frobSq ((V s - 1) * (1 - J * Jᴴ)) : ℝ) : ℂ) =
          (-2 : ℂ) • trace ((1 - J * Jᴴ)ᴴ * ((V s - 1) * (1 - J * Jᴴ))) := by
        intro s
        rw [frobSq_eq_trace, conjTranspose_mul, (symmetry_sub_one_isHermitian (hsa s)).eq,
          Matrix.mul_assoc, ← Matrix.mul_assoc (V s - 1) (V s - 1), symmetry_sub_one_sq (hsq s),
          Matrix.smul_mul, Matrix.mul_smul, trace_smul]
      rw [Finset.sum_congr rfl fun s _ ↦ h2 s, ← Finset.smul_sum, ← trace_sum, ← Matrix.mul_sum,
        ← Matrix.sum_mul]
      show (-2 : ℂ) • trace ((1 - J * Jᴴ)ᴴ * (X * (1 - J * Jᴴ))) = 0
      rw [hXQ, Matrix.mul_zero, trace_zero, smul_zero]
    exact_mod_cast h1
  refine ⟨{i // ξ i ≠ 0}, inferInstance, inferInstance, J, hJ, fun s ↦ ?_, ?_⟩
  · have h1 : (V s - 1) * (1 - J * Jᴴ) = 0 := frobSq_eq_zero
      ((Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ frobSq_nonneg _).mp hzero s
        (Finset.mem_univ _))
    have h2 := congrArg conjTranspose h1
    rw [conjTranspose_mul, (symmetry_sub_one_isHermitian (hsa s)).eq, conjTranspose_sub,
      conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero,
      Matrix.sub_mul, Matrix.one_mul] at h2
    exact (sub_eq_zero.mp h2).symm
  · calc Fintype.card {i // ξ i ≠ 0} = X.rank := by
          rw [← card_eigenvalues_ne_zero hX, Fintype.card_subtype]
      _ ≤ ∑ s, (V s - 1).rank := rank_sum_le _ _

end

end TwoTapes
end GroupApproximation
