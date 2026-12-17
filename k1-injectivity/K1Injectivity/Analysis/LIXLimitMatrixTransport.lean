/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.CStarMatrixBlockInclusion
public import K1Injectivity.Analysis.LIXEndpointStatement
public import K1Injectivity.Analysis.LIXLimitCompletion

/-! # Transporting a null-homotopy of `diag (u, 1)` along a ⋆-homomorphism -/

@[expose] public section

-- Some types are compared after unfolding their definitions.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity

namespace LIX

universe u

noncomputable local instance instSpectralPartialOrder (D : Type u) [CStarAlgebra D] :
    PartialOrder D := CStarAlgebra.spectralOrder D

local instance instSpectralStarOrderedRing (D : Type u) [CStarAlgebra D] :
    StarOrderedRing D := CStarAlgebra.spectralOrderedRing D

noncomputable section

variable {B C : Type u} [CStarAlgebra B] [CStarAlgebra C]

/-! ### `M_n(−)` is functorial in unital ⋆-homomorphisms -/

/-- Entrywise application of a unital ⋆-homomorphism, bundled as a unital ⋆-homomorphism of the
`n × n` matrix algebras. -/
def matrixHom (n : ℕ) (f : B →⋆ₐ[ℂ] C) : CStarMat n B →⋆ₐ[ℂ] CStarMat n C where
  toFun M := M.map f
  map_one' := CStarMatrix.ext fun i j => by
    rw [CStarMatrix.map_apply, CStarMatrix.one_apply, CStarMatrix.one_apply]
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h, map_one]
    · rw [ite_eq_right h, ite_eq_right h, map_zero]
  map_mul' M N := CStarMatrix.ext fun i j => by
    rw [CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, CStarMatrix.map_apply, CStarMatrix.map_apply]
  map_zero' := CStarMatrix.ext fun i j => by
    rw [CStarMatrix.map_apply, CStarMatrix.zero_apply, CStarMatrix.zero_apply, map_zero]
  map_add' M N := CStarMatrix.ext fun i j => by
    rw [CStarMatrix.map_apply, CStarMatrix.add_apply, CStarMatrix.add_apply,
      CStarMatrix.map_apply, CStarMatrix.map_apply, map_add]
  commutes' r := by
    show (algebraMap ℂ (CStarMat n B) r).map f = algebraMap ℂ (CStarMat n C) r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    refine CStarMatrix.ext fun i j => ?_
    rw [CStarMatrix.map_apply, CStarMatrix.smul_apply, CStarMatrix.smul_apply, map_smul]
    congr 1
    rw [CStarMatrix.one_apply, CStarMatrix.one_apply]
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h, map_one]
    · rw [ite_eq_right h, ite_eq_right h, map_zero]
  map_star' M := CStarMatrix.ext fun i j => by
    rw [CStarMatrix.map_apply, CStarMatrix.star_apply, CStarMatrix.star_apply,
      CStarMatrix.map_apply, map_star]

@[simp] theorem matrixHom_apply (n : ℕ) (f : B →⋆ₐ[ℂ] C) (M : CStarMat n B) :
    matrixHom n f M = M.map f := rfl

@[simp] theorem matrixHom_apply_entry (n : ℕ) (f : B →⋆ₐ[ℂ] C) (M : CStarMat n B)
    (i j : Fin n) : matrixHom n f M i j = f (M i j) := rfl

/-! ### Transport of `U₀` -/

/-- A null-homotopy in `M_n(B)` transports to one in `M_n(C)` along any unital
⋆-homomorphism `f : B →⋆ₐ[ℂ] C`. -/
theorem matrixHom_mem_unitaryComponentOne (n : ℕ) (f : B →⋆ₐ[ℂ] C)
    {v : unitary (CStarMat n B)} (hv : v ∈ unitaryComponentOne (CStarMat n B)) :
    unitaryHom (matrixHom n f) v ∈ unitaryComponentOne (CStarMat n C) :=
  unitaryHom_mem_unitaryComponentOne (matrixHom n f) hv

/-! ### `diag (u, 1)` -/

/-- The block sum `diag (u, 1)` commutes with the entrywise map: this is `blockOne_map` at
`n = 1`, `m = 2`, read through the `1 × 1` identification. -/
theorem matrixHom_diagOne (f : B →⋆ₐ[ℂ] C) (u : unitary B) :
    unitaryHom (matrixHom 2 f) (diagOne u) = diagOne (unitaryHom f u) := by
  refine Subtype.ext (CStarMatrix.ext fun i j => ?_)
  show f (((diagOne u : unitary (CStarMat 2 B)) : CStarMat 2 B) i j)
      = ((diagOne (unitaryHom f u) : unitary (CStarMat 2 C)) : CStarMat 2 C) i j
  rw [coe_diagOne_apply, coe_diagOne_apply, coe_unitaryHom]
  by_cases hi : (i : ℕ) = 0
  · rw [ite_eq_left hi, ite_eq_left hi]
    by_cases hj : (j : ℕ) = 0
    · rw [ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj, map_zero]
  · rw [ite_eq_right hi, ite_eq_right hi]
    by_cases hj : (j : ℕ) = 0
    · rw [ite_eq_left hj, ite_eq_left hj, map_zero]
    · rw [ite_eq_right hj, ite_eq_right hj, map_one]

/-- **The positive half of the LIX witness, transported.**  If `diag (u, 1)` is null-homotopic
in `M₂(B)` then so is `diag (f u, 1)` in `M₂(C)`, for any unital ⋆-homomorphism `f`. -/
theorem diagOne_mem_unitaryComponentOne_map (f : B →⋆ₐ[ℂ] C) {u : unitary B}
    (hu : diagOne u ∈ unitaryComponentOne (CStarMat 2 B)) :
    diagOne (unitaryHom f u) ∈ unitaryComponentOne (CStarMat 2 C) := by
  rw [← matrixHom_diagOne f u]
  exact matrixHom_mem_unitaryComponentOne 2 f hu

end

/-! ### The witness in the inductive limit -/

namespace CStarTower

noncomputable section

variable {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)] (T : CStarTower A)

/-- **The LIX witness, assembled in the limit.**  A unitary `u` of the stage `A k` which

* is null-homotopic in no later stage, and
* has `diag (u, 1)` null-homotopic already in `M₂(A k)`

produces a unitary `v` of the inductive limit with `v ∉ U₀` and `diag (v, 1) ∈ U₀(M₂)` — exactly
the hypothesis of `not_k1Inj_of_witness`. -/
theorem exists_unitary_witness {k : ℕ} (u : unitary (A k))
    (hstage : ∀ (j : ℕ) (hj : k ≤ j),
      unitaryHom (T.climbHom hj) u ∉ unitaryComponentOne (A j))
    (hdiag : diagOne u ∈ unitaryComponentOne (CStarMat 2 (A k))) :
    ∃ v : unitary T.Limit, v ∉ unitaryComponentOne T.Limit ∧
      diagOne v ∈ unitaryComponentOne (CStarMat 2 T.Limit) :=
  ⟨unitaryHom (T.limIota k) u, T.notMem_unitaryComponentOne_limit hstage,
    diagOne_mem_unitaryComponentOne_map (T.limIota k) hdiag⟩

end

end CStarTower

end LIX

end K1Injectivity
