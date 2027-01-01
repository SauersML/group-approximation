/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Trace
public import QuaternionicCayleyMERigidity.Taut.Cayley.Nine

set_option autoImplicit false

/-!
# The projections to the lines and the maps `T`

For nine symmetric anticommuting involutions in dimension 16, `P u = (1 + ∑ i, ⟨S i u, u⟩ S i) / 2`
is a projection of rank 8 that fixes the unit vector `u`, and the linear map `T` with
`T (u uᵀ) = (P u - u uᵀ) / 7` preserves the identity, the trace and positivity.
-/

@[expose] public section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Cayley

open Matrix

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-! ## General facts -/

omit [DecidableEq n] in
/-- The rank of a projection is its trace. -/
theorem rank_eq_of_trace {P : Matrix n n ℝ} (hP : P * P = P) {d : ℕ} (h : trace P = d) :
    P.rank = d := by
  classical
  have h1 : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P * Matrix.toLin' P = Matrix.toLin' P
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP]
  have h2 := ((LinearMap.isProj_range_iff_isIdempotentElem _).2 h1).trace
  rw [Matrix.trace_toLin'_eq, h, Matrix.toLin'_apply'] at h2
  rw [← Matrix.finrank_range_mulVecLin]
  exact_mod_cast h2.symm

omit [DecidableEq n] in
/-- `P - u uᵀ` is positive for a projection `P` that fixes the unit vector `u`. -/
theorem posSemidef_sub {P : Matrix n n ℝ} (hs : Pᵀ = P) (hP : P * P = P) {u : n → ℝ}
    (hu : u ⬝ᵥ u = 1) (hf : P *ᵥ u = u) : (P - vecMulVec u u).PosSemidef := by
  have h : (P - vecMulVec u u)ᴴ * (P - vecMulVec u u) = P - vecMulVec u u := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, hs, transpose_vecMulVec,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP, mul_vecMulVec, hf, vecMulVec_mul,
      ← mulVec_transpose, hs, hf, vecMulVec_mul_vecMulVec, hu, one_smul]
    abel
  rw [← h]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq n] in
/-- A linear map is positive as soon as it maps `u uᵀ` to a positive matrix for all unit vectors
`u`. -/
theorem posSemidef_of_unit (T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ)
    (hT : ∀ u : n → ℝ, u ⬝ᵥ u = 1 → (T (vecMulVec u u)).PosSemidef) (A : Matrix n n ℝ)
    (hA : A.PosSemidef) : (T A).PosSemidef := by
  obtain ⟨m, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.1 hA
  rw [map_sum]
  refine posSemidef_sum _ fun i _ => ?_
  rw [star_trivial]
  rcases (dotProduct_self_nonneg' (v i)).eq_or_lt with h0 | hpos
  · rw [dotProduct_self_eq_zero.1 h0.symm, vecMulVec_zero, map_zero]
    exact PosSemidef.zero
  · have hr : √(v i ⬝ᵥ v i) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hsq : √(v i ⬝ᵥ v i) * √(v i ⬝ᵥ v i) = v i ⬝ᵥ v i := Real.mul_self_sqrt hpos.le
    obtain ⟨r, hrdef⟩ : ∃ r, r = √(v i ⬝ᵥ v i) := ⟨_, rfl⟩
    rw [← hrdef] at hr hsq
    have h1 : (r⁻¹ • v i) ⬝ᵥ (r⁻¹ • v i) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hsq]
      field_simp
    have h2 : vecMulVec (v i) (v i) = (r * r) • vecMulVec (r⁻¹ • v i) (r⁻¹ • v i) := by
      rw [smul_vecMulVec, vecMulVec_smul, smul_smul, smul_smul]
      have h3 : r * r * r⁻¹ * r⁻¹ = 1 := by field_simp
      rw [h3, one_smul]
    rw [h2, map_smul]
    exact (hT _ h1).smul (mul_self_nonneg r)

variable [Fintype ι]

/-! ## The Cayley plane -/

section Nine

variable {S : ι → Matrix n n ℝ}

theorem cayleyMap_apply (S : ι → Matrix n n ℝ) (A : Matrix n n ℝ) :
    cayleyMap S A = (1 / 7 : ℝ) •
      ((1 / 2 : ℝ) • (trace A • (1 : Matrix n n ℝ) + ∑ i, trace (S i * A) • S i) - A) := rfl

/-- `T (u uᵀ) = (P u - u uᵀ) / 7` for unit vectors `u`. -/
theorem cayleyMap_vecMulVec (S : ι → Matrix n n ℝ) {u : n → ℝ} (hu : u ⬝ᵥ u = 1) :
    cayleyMap S (vecMulVec u u) = (1 / 7 : ℝ) • (lineProj S u - vecMulVec u u) := by
  have h : ∀ i, trace (S i * vecMulVec u u) = u ⬝ᵥ S i *ᵥ u := fun i => by
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rw [cayleyMap_apply, trace_vecMulVec, hu, one_smul]
  simp only [h]
  rfl

namespace IsSymmSystem

variable (hS : IsSymmSystem S) (hι : Fintype.card ι = 9) (hn : Fintype.card n = 16)
include hS hι

theorem trace_zero (i : ι) : trace (S i) = 0 := by
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by rw [hι]; norm_num) i
  exact hS.trace_eq_zero (Ne.symm hj)

theorem trace_moment (u : n → ℝ) : trace (moment S u) = 0 := by
  rw [moment, trace_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [trace_smul, hS.trace_zero hι, smul_zero]

include hn

/-- `P u` is a projection of rank 8 that fixes the unit vector `u`. -/
theorem isLineProj {u : n → ℝ} (hu : u ⬝ᵥ u = 1) : IsLineProj (lineProj S u) u 8 := by
  have hM := hS.moment_sq hι hn u
  rw [hu, one_pow, one_smul] at hM
  have hP : lineProj S u * lineProj S u = lineProj S u := by
    rw [lineProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hM]
    module
  refine ⟨?_, hP, ?_, rank_eq_of_trace hP ?_⟩
  · rw [lineProj, transpose_smul, transpose_add, transpose_one, hS.moment_symm]
  · rw [lineProj, smul_mulVec, add_mulVec, one_mulVec, hS.moment_mulVec hι hn, hu]
    module
  · rw [lineProj, trace_smul, trace_add, trace_one, hS.trace_moment hι, hn, smul_eq_mul]
    norm_num

/-- The map `T` of the Cayley plane preserves the identity, the trace and positivity. -/
theorem bistochastic : Det.Bistochastic (cayleyMap S) where
  one := by
    rw [cayleyMap_apply, trace_one, hn]
    simp only [Matrix.mul_one, hS.trace_zero hι, zero_smul, Finset.sum_const_zero, add_zero,
      Nat.cast_ofNat]
    module
  trace A _ := by
    rw [cayleyMap_apply, trace_smul, trace_sub, trace_smul, trace_add, trace_smul, trace_one, hn,
      trace_sum]
    simp only [trace_smul, hS.trace_zero hι, smul_eq_mul, mul_zero, Finset.sum_const_zero,
      add_zero]
    push_cast
    ring
  pos := posSemidef_of_unit _ fun u hu => by
    have h := hS.isLineProj hι hn hu
    rw [cayleyMap_vecMulVec S hu]
    exact (posSemidef_sub h.symm h.idem hu h.fix).smul (by norm_num : (0 : ℝ) ≤ 1 / 7)

end IsSymmSystem

end Nine

/-! ## The statements -/

theorem cayleyMatrices : CayleyMatrices := fun _ hS =>
  ⟨fun _ hu => ⟨hS.isLineProj (Fintype.card_fin 9) (Fintype.card_fin 16) hu,
    cayleyMap_vecMulVec _ hu⟩,
    hS.bistochastic (Fintype.card_fin 9) (Fintype.card_fin 16)⟩

end QuaternionicCayleyMERigidity.Lib.Taut.Cayley
