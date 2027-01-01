/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Det.Instances
public import QuaternionicCayleyMERigidity.Taut.Model.Scalar
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The map `T` for the real, complex and quaternionic hyperbolic spaces, in coordinates

Let `K` be the real numbers, the complex numbers or the quaternions, of real dimension `δ`. For
`ξ` in `K ^ m` let `P_ξ v = ξ * hdot ξ v`; for a unit vector this is the orthogonal projection to the
`K`-line through `ξ`. In every real orthonormal basis of `K ^ m` there is a linear map `T` on
matrices that keeps positivity, the trace and the identity, with
`(δ - 1) T (ξ ξᵀ) = P_ξ - ξ ξᵀ` for all `ξ` (`exists_lineMap`).

The proof: let `e_0 = 1, e_1, ..., e_(δ-1)` be a real orthonormal basis of `K`. Then `P_ξ` is the sum
of the `(ξ e_a) (ξ e_a)ᵀ`, and `ξ ↦ ξ e_a` is an isometry.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Matrix

namespace QuaternionicCayleyMERigidity.Lib.Taut.Det

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The coordinates of a vector in an orthonormal basis. -/
def coords (b : OrthonormalBasis ι ℝ E) (x : E) : ι → ℝ := fun i => inner ℝ (b i) x

theorem repr_eq_coords (b : OrthonormalBasis ι ℝ E) (x : E) :
    ⇑(b.toBasis.repr x) = coords b x := by
  funext i
  rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, coords]

variable [DecidableEq ι]

theorem toMatrix_entry (b : OrthonormalBasis ι ℝ E) (f : E →ₗ[ℝ] E) (i j : ι) :
    LinearMap.toMatrix b.toBasis b.toBasis f i j = inner ℝ (b i) (f (b j)) := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]

theorem toMatrix_mulVec_coords (b : OrthonormalBasis ι ℝ E) (f : E →ₗ[ℝ] E) (x : E) :
    LinearMap.toMatrix b.toBasis b.toBasis f *ᵥ coords b x = coords b (f x) := by
  rw [← repr_eq_coords, LinearMap.toMatrix_mulVec_repr, repr_eq_coords]

/-- The matrix of `v ↦ ⟪x, v⟫ x`. -/
theorem toMatrix_rankOne (b : OrthonormalBasis ι ℝ E) (x : E) :
    LinearMap.toMatrix b.toBasis b.toBasis (InnerProductSpace.rankOne ℝ x x : E →L[ℝ] E) =
      vecMulVec (coords b x) (coords b x) := by
  ext i j
  rw [toMatrix_entry, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
    inner_smul_right, vecMulVec_apply, real_inner_comm (b j) x]
  exact mul_comm _ _

/-- The matrix of a linear isometry is orthogonal. -/
theorem transpose_mul_self_of_isometry (b : OrthonormalBasis ι ℝ E) (L : E →ₗᵢ[ℝ] E) :
    (LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap)ᵀ *
      LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap = 1 := by
  ext i j
  have h : ∀ k ∈ (Finset.univ : Finset ι),
      (LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap)ᵀ i k *
        LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap k j =
      inner ℝ (L.toLinearMap (b i)) (b k) * inner ℝ (b k) (L.toLinearMap (b j)) := by
    intro k _
    rw [transpose_apply, toMatrix_entry, toMatrix_entry,
      real_inner_comm (L.toLinearMap (b i)) (b k)]
  rw [Matrix.mul_apply, Finset.sum_congr rfl h, b.sum_inner_mul_inner]
  refine (L.inner_map_map (b i) (b j)).trans ?_
  rw [b.inner_eq_ite, Matrix.one_apply]

end Coordinates

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {m : ℕ}

/-- Multiplication by a scalar of norm one from the right, as a linear isometry of `K ^ m`. -/
def rmulIsometry (c : K) (hc : ‖c‖ = 1) : V K m →ₗᵢ[ℝ] V K m where
  toFun x := rmul x c
  map_add' x y := by
    ext i
    exact add_mul (x i) (y i) c
  map_smul' r x := by
    ext i
    exact smul_mul_assoc r (x i) c
  norm_map' x := by
    change ‖rmul x c‖ = ‖x‖
    rw [norm_rmul, hc, mul_one]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the multiplication by a scalar of norm one from the right. -/
def rmulMatrix (b : OrthonormalBasis ι ℝ (V K m)) (c : K) (hc : ‖c‖ = 1) : Matrix ι ι ℝ :=
  LinearMap.toMatrix b.toBasis b.toBasis (rmulIsometry c hc).toLinearMap

theorem rmulMatrix_mulVec (b : OrthonormalBasis ι ℝ (V K m)) (c : K) (hc : ‖c‖ = 1)
    (ξ : V K m) : rmulMatrix b c hc *ᵥ coords b ξ = coords b (rmul ξ c) :=
  toMatrix_mulVec_coords b (rmulIsometry c hc).toLinearMap ξ

theorem inner_rmul_right (ξ y : V K m) (c : K) :
    inner ℝ y (rmul ξ c) = inner ℝ c (hdot ξ y) := by
  rw [real_inner_comm (rmul ξ c) y, inner_rmul_left]

/-- The projection to the line of `ξ` in an orthonormal basis `e` of the scalars. -/
theorem toMatrix_line (b : OrthonormalBasis ι ℝ (V K m)) {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℝ K) (ξ : V K m) (P : V K m →ₗ[ℝ] V K m)
    (hP : ∀ v, P v = rmul ξ (hdot ξ v)) :
    LinearMap.toMatrix b.toBasis b.toBasis P =
      ∑ a, vecMulVec (coords b (rmul ξ (e a))) (coords b (rmul ξ (e a))) := by
  ext i j
  rw [toMatrix_entry, hP, inner_rmul_right, ← e.sum_inner_mul_inner, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [vecMulVec_apply, coords, coords, inner_rmul_right, inner_rmul_right,
    real_inner_comm (e a) (hdot ξ (b j))]
  exact mul_comm _ _

/-- **The map `T` for the three scalar rings.** -/
theorem exists_lineMap (b : OrthonormalBasis ι ℝ (V K m)) :
    ∃ T : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ, Bistochastic T ∧
      ∀ (ξ : V K m) (P : V K m →ₗ[ℝ] V K m), (∀ v, P v = rmul ξ (hdot ξ v)) →
        ((Module.finrank ℝ K : ℝ) - 1) •
            T (LinearMap.toMatrix b.toBasis b.toBasis
              (InnerProductSpace.rankOne ℝ ξ ξ : V K m →L[ℝ] V K m)) =
          LinearMap.toMatrix b.toBasis b.toBasis P -
            LinearMap.toMatrix b.toBasis b.toBasis
              (InnerProductSpace.rankOne ℝ ξ ξ : V K m →L[ℝ] V K m) := by
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank ℝ K = d + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℝ) (M := K)).ne'
  have h0 : Orthonormal ℝ (({0} : Set (Fin (d + 1))).restrict fun _ => (1 : K)) :=
    ⟨fun _ => norm_one, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨e, he⟩ := h0.exists_orthonormalBasis_extension_of_card_eq
    (by rw [hd, Fintype.card_fin])
  have he0 : e 0 = 1 := he 0 rfl
  have hn : ∀ a, ‖e a‖ = 1 := e.orthonormal.1
  obtain ⟨T, hT, hK⟩ := exists_bistochastic
    (J := fun a : Fin d => rmulMatrix b (e a.succ) (hn a.succ))
    fun a => transpose_mul_self_of_isometry b (rmulIsometry (e a.succ) (hn a.succ))
  refine ⟨T, hT, fun ξ P hP => ?_⟩
  have h1 := hK (LinearMap.toMatrix b.toBasis b.toBasis
    (InnerProductSpace.rankOne ℝ ξ ξ : V K m →L[ℝ] V K m))
  rw [meanHess] at h1
  have h2 := add_left_cancel h1
  have h3 : (Module.finrank ℝ K : ℝ) - 1 = 1 + (Fintype.card (Fin d) : ℝ) - 1 := by
    rw [hd, Fintype.card_fin]
    push_cast
    ring
  rw [h3, h2, toMatrix_line b e ξ P hP, Fin.sum_univ_succ, he0, rmul_one, toMatrix_rankOne,
    add_sub_cancel_left]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conj_vecMulVec, rmulMatrix_mulVec]

end QuaternionicCayleyMERigidity.Lib.Taut.Det
