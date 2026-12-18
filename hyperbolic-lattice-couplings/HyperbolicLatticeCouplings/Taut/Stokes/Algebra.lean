/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Stokes.Statement
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Instances.Matrix

/-!
# The adjugate of a linear map, and the determinant as a coefficient

For linear maps of a real vector space of finite dimension:

* `comp_adj`, `adj_comp_self`, `adj_comp`: the rules `A ∘ adj A = adj A ∘ A = det A • id` and
  `adj (A ∘ B) = adj B ∘ adj A`;
* `det_add_smulRight`: `det (A + φ ⊗ w) = det A + φ (adj A w)`;
* `exists_det_eq_sum`: finitely many numbers `t` as small as one likes, and weights `c t`, such that
  `det A = ∑ c t * det (1 + t A)` for *all* `A`. This is Lagrange's interpolation for the polynomial
  `det (1 + t A)`, whose highest coefficient is `det A`. It carries statements about maps near the
  identity to all maps.
-/

set_option autoImplicit false

@[expose] public section

open Set Polynomial
open scoped Matrix

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Stokes

/-! ### Matrices -/

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `det (A + u vᵀ) = det A + vᵀ (adj A) u`, first for a regular matrix. -/
theorem det_add_vecMulVec_of_ne_zero (A : Matrix n n ℝ) (u v : n → ℝ) (hA : A.det ≠ 0) :
    (A + Matrix.vecMulVec u v).det = A.det + v ⬝ᵥ (A.adjugate *ᵥ u) := by
  have hw : A *ᵥ ((A.det)⁻¹ • (A.adjugate *ᵥ u)) = u := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hA, one_smul]
  have hfac : A + Matrix.vecMulVec u v =
      A * (1 + Matrix.vecMulVec ((A.det)⁻¹ • (A.adjugate *ᵥ u)) v) := by
    rw [mul_add, mul_one, Matrix.mul_vecMulVec, hw]
  rw [hfac, Matrix.det_mul, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul, mul_add,
    mul_one, mul_inv_cancel_left₀ hA]

/-- `det (A + u vᵀ) = det A + vᵀ (adj A) u`. Both sides are continuous along the line `A + s • 1`,
and `A + s • 1` is regular except for finitely many `s`. -/
theorem det_add_vecMulVec (A : Matrix n n ℝ) (u v : n → ℝ) :
    (A + Matrix.vecMulVec u v).det = A.det + v ⬝ᵥ (A.adjugate *ᵥ u) := by
  have hfin : {s : ℝ | (-A).charpoly.IsRoot s}.Finite :=
    Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (-A)).ne_zero
  have hdense : Dense {s : ℝ | (A + s • (1 : Matrix n n ℝ)).det ≠ 0} := by
    refine (hfin.countable.dense_compl ℝ).mono ?_
    intro s hs
    rw [Set.mem_ofPred_eq]
    intro h
    refine hs ?_
    have hscalar : Matrix.scalar n s - -A = A + s • (1 : Matrix n n ℝ) := by
      rw [sub_neg_eq_add, add_comm, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Matrix.eval_charpoly, hscalar, h]
  have hline : Continuous fun s : ℝ ↦ A + s • (1 : Matrix n n ℝ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hf : Continuous fun s : ℝ ↦ (A + s • (1 : Matrix n n ℝ) + Matrix.vecMulVec u v).det :=
    (hline.add continuous_const).matrix_det
  have hg : Continuous fun s : ℝ ↦ (A + s • (1 : Matrix n n ℝ)).det +
      v ⬝ᵥ ((A + s • (1 : Matrix n n ℝ)).adjugate *ᵥ u) :=
    hline.matrix_det.add
      (continuous_const.dotProduct (hline.matrix_adjugate.matrix_mulVec continuous_const))
  have h := congrFun (Continuous.ext_on hdense hf hg fun s hs ↦
    det_add_vecMulVec_of_ne_zero _ u v hs) 0
  simpa only [zero_smul, add_zero] using h

end Matrices

/-! ### Linear maps -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The matrix of a linear map in the basis that is used in the definition of `adj`. -/
abbrev mat (A : E →L[ℝ] E) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E) (A : E →ₗ[ℝ] E)

theorem mat_injective : Function.Injective (mat : (E →L[ℝ] E) → _) := fun _ _ h ↦
  ContinuousLinearMap.coe_injective
    ((LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E)).injective h)

theorem det_mat (A : E →L[ℝ] E) : (mat A).det = A.det :=
  LinearMap.det_toMatrix _ _

theorem mat_adj (A : E →L[ℝ] E) : mat (adj A) = (mat A).adjugate := by
  rw [mat, adj, LinearMap.coe_toContinuousLinearMap, LinearMap.toMatrix_toLin]

theorem mat_comp (A B : E →L[ℝ] E) : mat (A.comp B) = mat A * mat B := by
  rw [mat, ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix_comp _ (Module.finBasis ℝ E)]

theorem mat_smul_id (r : ℝ) :
    mat (r • ContinuousLinearMap.id ℝ E) =
      r • (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) := by
  rw [mat, ContinuousLinearMap.toLinearMap_smul, map_smul, ContinuousLinearMap.coe_id,
    LinearMap.toMatrix_id]

/-- `A ∘ adj A = det A • id`. -/
theorem comp_adj (A : E →L[ℝ] E) : A.comp (adj A) = A.det • ContinuousLinearMap.id ℝ E := by
  apply mat_injective
  rw [mat_comp, mat_adj, Matrix.mul_adjugate, mat_smul_id, det_mat]

/-- `adj A ∘ A = det A • id`. -/
theorem adj_comp_self (A : E →L[ℝ] E) :
    (adj A).comp A = A.det • ContinuousLinearMap.id ℝ E := by
  apply mat_injective
  rw [mat_comp, mat_adj, Matrix.adjugate_mul, mat_smul_id, det_mat]

/-- `adj (A ∘ B) = adj B ∘ adj A`. -/
theorem adj_comp (A B : E →L[ℝ] E) : adj (A.comp B) = (adj B).comp (adj A) := by
  apply mat_injective
  rw [mat_comp, mat_adj, mat_adj, mat_adj, mat_comp, Matrix.adjugate_mul_distrib]

theorem apply_adj_apply (A : E →L[ℝ] E) (w : E) : A (adj A w) = A.det • w := by
  have h := congrArg (fun B : E →L[ℝ] E ↦ B w) (comp_adj A)
  simpa using h

/-- **The determinant of a sum with a map of rank one**: `det (A + φ ⊗ w) = det A + φ (adj A w)`. -/
theorem det_add_smulRight (A : E →L[ℝ] E) (φ : E →L[ℝ] ℝ) (w : E) :
    (A + φ.smulRight w).det = A.det + φ (adj A w) := by
  have h1 : mat (A + φ.smulRight w) = mat A +
      Matrix.vecMulVec ((Module.finBasis ℝ E).repr w)
        ((φ : E →ₗ[ℝ] ℝ) ∘ Module.finBasis ℝ E) := by
    have h : ((A + φ.smulRight w : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        (A : E →ₗ[ℝ] E) + (φ : E →ₗ[ℝ] ℝ).smulRight w := rfl
    rw [mat, h, map_add, LinearMap.toMatrix_smulRight]
  have h2 : φ (adj A w) = ((φ : E →ₗ[ℝ] ℝ) ∘ Module.finBasis ℝ E) ⬝ᵥ
      ((mat A).adjugate *ᵥ (Module.finBasis ℝ E).repr w) := by
    rw [← mat_adj, mat, LinearMap.toMatrix_mulVec_repr]
    have h := congrArg φ ((Module.finBasis ℝ E).sum_repr (adj A w))
    rw [← h, map_sum]
    simp only [dotProduct, map_smul, smul_eq_mul, Function.comp_apply, ContinuousLinearMap.coe_coe]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [← det_mat, h1, det_add_vecMulVec, ← h2, det_mat]

theorem continuous_mat : Continuous (mat : (E →L[ℝ] E) → _) :=
  ((LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E)).toLinearMap ∘ₗ
    ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional

theorem continuous_adj : Continuous (adj : (E →L[ℝ] E) → (E →L[ℝ] E)) := by
  have h : Continuous ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := E)).toLinearMap ∘ₗ
      (Matrix.toLin (Module.finBasis ℝ E) (Module.finBasis ℝ E)).toLinearMap) :=
    LinearMap.continuous_of_finiteDimensional _
  exact h.comp (continuous_mat (E := E)).matrix_adjugate

/-- The trace is continuous on the space of linear maps. -/
theorem continuous_trace :
    Continuous fun A : E →L[ℝ] E ↦ LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) :=
  (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional

/-- The `j`-th coordinate in the fixed basis. -/
def coord (j : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord j)

theorem coord_apply (j : Fin (Module.finrank ℝ E)) (v : E) :
    coord j v = (Module.finBasis ℝ E).repr v j := rfl

theorem sum_coord_smul (v : E) : ∑ j, coord j v • Module.finBasis ℝ E j = v :=
  (Module.finBasis ℝ E).sum_repr v

theorem trace_eq_sum_coord (B : E →L[ℝ] E) :
    LinearMap.trace ℝ E (B : E →ₗ[ℝ] E) = ∑ j, coord j (B (Module.finBasis ℝ E j)) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ E), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

/-- The identity behind Stokes' formula: the product rule for the coordinates of a field, summed
against the adjugate. -/
theorem sum_apply_adj (A B : E →L[ℝ] E) (φ : E →L[ℝ] ℝ) (v : E) (t : ℝ) :
    ∑ j, (coord j v • φ + t • (coord j).comp (B.comp A)) (adj A (Module.finBasis ℝ E j)) =
      φ (adj A v) + t * (A.det * LinearMap.trace ℝ E (B : E →ₗ[ℝ] E)) := by
  have h1 : ∑ j, coord j v * φ (adj A (Module.finBasis ℝ E j)) = φ (adj A v) := by
    conv_rhs => rw [← sum_coord_smul v]
    simp only [map_sum, map_smul, smul_eq_mul]
  have h2 : ∀ j, coord j (B (A (adj A (Module.finBasis ℝ E j)))) =
      A.det * coord j (B (Module.finBasis ℝ E j)) := by
    intro j
    rw [apply_adj_apply, map_smul, map_smul, smul_eq_mul]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, h2]
  rw [Finset.sum_add_distrib, h1, trace_eq_sum_coord, Finset.mul_sum, Finset.mul_sum]

/-- **The determinant is a fixed combination of the determinants of maps near the identity.** -/
theorem exists_det_eq_sum (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℝ) (c : ℝ → ℝ), (∀ t ∈ s, 0 < t ∧ t < ε) ∧
      ∀ A : E →L[ℝ] E, A.det = ∑ t ∈ s, c t * (ContinuousLinearMap.id ℝ E + t • A).det := by
  obtain ⟨s, hs, hcard⟩ := (Set.Ioo_infinite hε).exists_subset_card_eq (Module.finrank ℝ E + 1)
  refine ⟨s, fun t ↦ (∏ j ∈ s.erase t, (t - j))⁻¹, fun t ht ↦ hs (Finset.mem_coe.2 ht), fun A ↦ ?_⟩
  set P : ℝ[X] := Matrix.det ((X : ℝ[X]) • (mat A).map C +
    (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ).map C) with hP
  have hnat : P.natDegree ≤ Module.finrank ℝ E := by
    have h := Polynomial.natDegree_det_X_add_C_le (mat A) 1
    rw [Fintype.card_fin] at h
    exact h
  have hdeg : P.degree < s.card := by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    rw [hcard]
    exact_mod_cast Nat.lt_succ_of_le hnat
  have hcoeff : P.coeff (s.card - 1) = A.det := by
    have h := Polynomial.coeff_det_X_add_C_card (mat A) 1
    rw [Fintype.card_fin] at h
    rw [hcard, Nat.add_sub_cancel, hP, h, det_mat]
  have heval : ∀ t : ℝ, P.eval t = (ContinuousLinearMap.id ℝ E + t • A).det := by
    intro t
    have hmat : mat (ContinuousLinearMap.id ℝ E + t • A) = t • mat A + 1 := by
      rw [mat, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
        map_smul, ContinuousLinearMap.coe_id, LinearMap.toMatrix_id, add_comm]
    rw [← det_mat, hmat, hP, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    refine congrArg Matrix.det ?_
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
  have h := Lagrange.coeff_eq_sum (s := s) (v := (id : ℝ → ℝ)) (Function.injective_id.injOn) hdeg
  rw [hcoeff] at h
  rw [h]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [id_eq, heval, div_eq_inv_mul]

end HyperbolicLatticeCouplings.Lib.Taut.Stokes
