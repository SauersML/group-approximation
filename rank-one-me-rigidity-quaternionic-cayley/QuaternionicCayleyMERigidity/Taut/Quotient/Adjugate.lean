/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Minors.Frames
public import QuaternionicCayleyMERigidity.Taut.Stokes.Algebra

/-!
# The adjugate is bounded by the minors of one order less

In an orthonormal basis the entries of the adjugate of `A` are, up to signs, the minors of `A` of order
`N - 1`, where `N` is the dimension. So the norm of the adjugate is at most a constant times
`minorNorm (N - 1) A`.
-/

set_option autoImplicit false

@[expose] public section

open Module
open scoped RealInnerProductSpace Matrix

namespace QuaternionicCayleyMERigidity.Lib.Taut.Quotient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An entry of the adjugate in an orthonormal basis is a minor in orthonormal frames. -/
theorem abs_inner_adj_le {k : ℕ} (b : OrthonormalBasis (Fin (k + 1)) ℝ E) (A : E →L[ℝ] E)
    (i j : Fin (k + 1)) : |⟪b i, Stokes.adj A (b j)⟫| ≤ minorNorm k A := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis (A : E →ₗ[ℝ] E)
  have hM : ∀ p q, M p q = ⟪b p, A (b q)⟫ := by
    intro p q
    change LinearMap.toMatrix b.toBasis b.toBasis (A : E →ₗ[ℝ] E) p q = _
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    rfl
  have h1 : LinearMap.toMatrix b.toBasis b.toBasis
      ((A + (innerSL ℝ (b i)).smulRight (b j) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      M + Matrix.vecMulVec (Pi.single j 1) (Pi.single i 1) := by
    ext p q
    rw [Matrix.add_apply, hM, Matrix.vecMulVec_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    change ⟪b p, A (b q) + ⟪b i, b q⟫ • b j⟫ = _
    rw [inner_add_right, inner_smul_right, b.inner_eq_ite, b.inner_eq_ite, Pi.single_apply,
      Pi.single_apply, mul_comm]
    simp only [eq_comm (a := i)]
  have h2 : (A + (innerSL ℝ (b i)).smulRight (b j) : E →L[ℝ] E).det =
      A.det + ⟪b i, Stokes.adj A (b j)⟫ := Stokes.det_add_smulRight A _ _
  have h3 : (A + (innerSL ℝ (b i)).smulRight (b j) : E →L[ℝ] E).det =
      A.det + M.adjugate i j := by
    have h4 : (A + (innerSL ℝ (b i)).smulRight (b j) : E →L[ℝ] E).det =
        (M + Matrix.vecMulVec (Pi.single j 1) (Pi.single i 1)).det := by
      rw [← h1]
      exact (LinearMap.det_toMatrix b.toBasis _).symm
    have h5 : M.det = A.det := LinearMap.det_toMatrix b.toBasis _
    rw [h4, Stokes.det_add_vecMulVec, h5, Matrix.mulVec_single_one, single_one_dotProduct]
    rfl
  have h6 : ⟪b i, Stokes.adj A (b j)⟫ = M.adjugate i j := add_left_cancel (h2.symm.trans h3)
  rw [h6, Matrix.adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul]
  have h7 : M.submatrix j.succAbove i.succAbove =
      Matrix.of fun p q => ⟪(b ∘ j.succAbove) p, A ((b ∘ i.succAbove) q)⟫ := by
    ext p q
    rw [Matrix.submatrix_apply, hM]
    rfl
  rw [h7]
  exact abs_minor_le A (b.orthonormal.comp _ Fin.succAbove_right_injective)
    (b.orthonormal.comp _ Fin.succAbove_right_injective)

/-- **The adjugate is bounded by the minors of order `N - 1`.** -/
theorem exists_norm_adj_le {k : ℕ} (hk : finrank ℝ E = k + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : E →L[ℝ] E, ‖Stokes.adj A‖ ≤ C * minorNorm k A := by
  let b : OrthonormalBasis (Fin (k + 1)) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hk)
  refine ⟨∑ _i : Fin (k + 1), ∑ _j : Fin (k + 1), 1, by positivity, fun A => ?_⟩
  have h0 : 0 ≤ minorNorm k A := minorNorm_nonneg k A
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h1 : ∀ i, |⟪b i, Stokes.adj A x⟫| ≤ ∑ _j : Fin (k + 1), minorNorm k A * ‖x‖ := by
    intro i
    have h2 : ⟪b i, Stokes.adj A x⟫ = ∑ j, ⟪b j, x⟫ * ⟪b i, Stokes.adj A (b j)⟫ := by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, inner_smul_right, OrthonormalBasis.repr_apply_apply]
    rw [h2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, mul_comm]
    refine mul_le_mul (abs_inner_adj_le b A i j) ?_ (abs_nonneg _) h0
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1 j, one_mul]
  calc ‖Stokes.adj A x‖ = ‖∑ i, b.repr (Stokes.adj A x) i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ i, ‖b.repr (Stokes.adj A x) i • b i‖ := norm_sum_le _ _
    _ = ∑ i, |⟪b i, Stokes.adj A x⟫| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, b.orthonormal.1 i, mul_one, OrthonormalBasis.repr_apply_apply,
          Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin (k + 1), ∑ _j : Fin (k + 1), minorNorm k A * ‖x‖ :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = (∑ _i : Fin (k + 1), ∑ _j : Fin (k + 1), 1) * minorNorm k A * ‖x‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        ring

end QuaternionicCayleyMERigidity.Lib.Taut.Quotient
