/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Ported from github.com/constantterm/gln (Apache-2.0), commit 9924a353b78b2920c20fdf585ae0e302d6206451,
file GaussianModel/Foundations/Existence/VonNeumannAlgebra/Matrix.lean. Changes: module system, namespace, Lean 4.37.
-/
module

public import RankOneMERigidity.Dimension.Polar

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section
namespace RankOneMERigidity.Lib.Dim
open Filter Topology Matrix
open scoped ComplexOrder
variable {N : Type} [TracialVonNeumannAlgebra N] {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def mτ : Matrix ι ι N →ₗ[ℂ] ℂ := τ ∘ₗ traceLinearMap ι ℂ N

theorem mτ_apply (f : Matrix ι ι N) : mτ f = ∑ i, τ (f i i) := map_sum τ ..
theorem mτ_comm (f : Matrix ι κ N) (g : Matrix κ ι N) : mτ (f * g) = mτ (g * f) := by
  simp only [mτ_apply, Matrix.mul_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => τ_comm _ _

theorem mτ_star_mul (f : Matrix ι κ N) : mτ (fᴴ * f) = (∑ p : κ × ι, ‖f p.2 p.1‖₂ ^ 2 : ℝ) := by
  simp [mτ_apply, Matrix.mul_apply, τ_star_mul_self, Fintype.sum_prod_type]

theorem mτ_pos {f : Matrix ι κ N} (h : f ≠ 0) : 0 < mτ (fᴴ * f) := by
  rw [mτ_star_mul, Complex.zero_lt_real]
  obtain ⟨i, j, h⟩ : ∃ i j, f i j ≠ 0 := by simpa [← Matrix.ext_iff] using h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨(j, i), by simp, sq_pos_iff.2 (by simpa)⟩

theorem tendsto_mτ_iff {α : Type*} {l : Filter α} {f : α → Matrix ι κ N} :
    Tendsto (fun a => mτ ((f a)ᴴ * f a)) l (𝓝 0) ↔ ∀ i j, Tendsto (fun a => ‖f a i j‖₂) l (𝓝 0) := by
  simp only [mτ_star_mul]
  rw [← Complex.ofReal_zero, tendsto_ofReal_iff]
  refine ⟨fun h i j => squeeze_zero (by simp) (fun a => Real.le_sqrt_of_sq_le ?_) (Real.sqrt_zero ▸ h.sqrt), fun h => ?_⟩
  · exact Finset.single_le_sum (f := fun p : κ × ι => ‖f a p.2 p.1‖₂ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (j, i))
  · simpa using tendsto_finsetSum .univ fun (p : κ × ι) _ => (h p.2 p.1).pow 2

instance [DecidableEq ι] : TracialVonNeumannAlgebra (CStarMatrix ι ι N) where
  τ := mτ (ι := ι) (N := N)
  τ_comm := mτ_comm (ι := ι) (κ := ι) (N := N)
  τ_pos := mτ_pos (ι := ι) (κ := ι) (N := N)
  ball_complete x b t := by
    choose y e using fun i j => TracialVonNeumannAlgebra.ball_complete (x · i j) (fun n => CStarMatrix.norm_entry_le_norm.trans (b n))
      (tendsto_τ_iff.2 ((tendsto_mτ_iff (ι := ι) (κ := ι) (N := N) (f := fun p : ℕ × ℕ => x p.1 - x p.2)).1 t i j))
    exact ⟨.ofMatrix (.of y), (tendsto_mτ_iff (f := fun n => .of fun i j => x n i j - y i j)).2 fun i j => tendsto_τ_iff.1 (e i j)⟩

variable {f : Matrix ι κ N} {g : Matrix ι μ N} {p q : Matrix ι ι N}

theorem conjTranspose_mul_self_mul_eq_zero_iff {y : Matrix μ ι N} : yᴴ * y * f = 0 ↔ y * f = 0 :=
  ⟨fun h => not_not.1 fun k => (mτ_pos k).ne' (by rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc yᴴ, h]; simp),
    fun h => by rw [Matrix.mul_assoc, h, Matrix.mul_zero]⟩

theorem exists_matrixRangeProjection (f : Matrix ι κ N) : ∃ p : Matrix ι ι N, IsStarProjection p ∧ ∀ y : Matrix ι ι N, y * p = 0 ↔ y * f = 0 := by
  classical
  obtain ⟨p, h, e⟩ : ∃ p : Matrix ι ι N, IsStarProjection p ∧ ∀ y : Matrix ι ι N, y * p = 0 ↔ y * (f * fᴴ) = 0 :=
    exists_supp (CStarMatrix.ofMatrix (f * fᴴ))
  refine ⟨p, h, fun y => (e y).trans ?_⟩
  rw [← conjTranspose_eq_zero, ← conjTranspose_eq_zero (M := y * f)]; simp only [conjTranspose_mul, conjTranspose_mul_self_mul_eq_zero_iff]

def matrixRangeProjection (f : Matrix ι κ N) : Matrix ι ι N := (exists_matrixRangeProjection f).choose

def mrank (f : Matrix ι κ N) : ℝ := (mτ (matrixRangeProjection f)).re

theorem isProj_matrixRangeProjection (f : Matrix ι κ N) : IsStarProjection (matrixRangeProjection f) := (exists_matrixRangeProjection f).choose_spec.1
@[simp] theorem star_matrixRangeProjection (f : Matrix ι κ N) : (matrixRangeProjection f)ᴴ = matrixRangeProjection f := (isProj_matrixRangeProjection f).2

theorem mul_matrixRangeProjection_eq_zero {y : Matrix μ ι N} : y * matrixRangeProjection f = 0 ↔ y * f = 0 := by
  rw [← conjTranspose_mul_self_mul_eq_zero_iff, ← conjTranspose_mul_self_mul_eq_zero_iff (f := f)]; exact (exists_matrixRangeProjection f).choose_spec.2 _

theorem mul_matrixRangeProjection_eq : p * matrixRangeProjection f = matrixRangeProjection f ↔ p * f = f := by
  classical simpa [Matrix.sub_mul, sub_eq_zero] using mul_matrixRangeProjection_eq_zero (y := (p - 1 : Matrix ι ι N)) (μ := ι) (f := f)

@[simp] theorem matrixRangeProjection_mul (f : Matrix ι κ N) : matrixRangeProjection f * f = f := mul_matrixRangeProjection_eq.1 (isProj_matrixRangeProjection f).1
@[simp] theorem mul_matrixRangeProjection (f : Matrix ι κ N) : f * matrixRangeProjection fᴴ = f := conjTranspose_injective (by simp)

theorem matrixRangeProjection_mul_eq_zero {y : Matrix κ μ N} : matrixRangeProjection fᴴ * y = 0 ↔ f * y = 0 := by
  rw [← conjTranspose_eq_zero, ← conjTranspose_eq_zero (M := f * y)]; simp only [conjTranspose_mul, star_matrixRangeProjection, mul_matrixRangeProjection_eq_zero]

omit [Fintype κ] in
theorem matrixRangeProjection_mul_of (h : ∀ y : Matrix ι ι N, y * g = 0 → y * f = 0) : matrixRangeProjection g * f = f := by
  classical simpa [Matrix.sub_mul, sub_eq_zero] using h (matrixRangeProjection g - 1)

theorem proj_antisymm (h : IsStarProjection p) (k : IsStarProjection q) (a : p * q = q) (b : q * p = p) : p = q := by
  rw [← h.2.star_eq, ← b, star_mul, h.2, k.2, a]

theorem matrixRangeProjection_proj (h : IsStarProjection p) : matrixRangeProjection p = p := proj_antisymm (isProj_matrixRangeProjection p) h (matrixRangeProjection_mul p) (mul_matrixRangeProjection_eq.2 h.1)

theorem matrixRangeProjection_congr (h : ∀ y : Matrix ι ι N, y * f = 0 ↔ y * g = 0) : matrixRangeProjection f = matrixRangeProjection g :=
  proj_antisymm (isProj_matrixRangeProjection f) (isProj_matrixRangeProjection g) (mul_matrixRangeProjection_eq.2 (matrixRangeProjection_mul_of fun y => (h y).1)) (mul_matrixRangeProjection_eq.2 (matrixRangeProjection_mul_of fun y => (h y).2))

@[simp] theorem matrixRangeProjection_mul_matrixRangeProjection (f : Matrix ι κ N) (g : Matrix κ μ N) : matrixRangeProjection (f * matrixRangeProjection g) = matrixRangeProjection (f * g) :=
  matrixRangeProjection_congr (by simp [← Matrix.mul_assoc, mul_matrixRangeProjection_eq_zero])

@[simp] theorem mrank_mul_matrixRangeProjection (f : Matrix ι κ N) (g : Matrix κ μ N) : mrank (f * matrixRangeProjection g) = mrank (f * g) := by simp [mrank]
theorem mrank_proj (h : IsStarProjection p) : mrank p = (mτ p).re := by rw [mrank, matrixRangeProjection_proj h]
@[simp] theorem mrank_matrixRangeProjection (f : Matrix ι κ N) : mrank (matrixRangeProjection f) = mrank f := mrank_proj (isProj_matrixRangeProjection f)

theorem mrank_eq_rank [DecidableEq ι] (f : Matrix ι ι N) : mrank f = rank (CStarMatrix.ofMatrix f) :=
  congrArg (tr (N := CStarMatrix ι ι N)) (supp_eq (N := CStarMatrix ι ι N) (isProj_matrixRangeProjection f) fun _ => (mul_matrixRangeProjection_eq_zero (μ := ι) (f := f)).symm).symm

@[simp] theorem mrank_nonneg (f : Matrix ι κ N) : 0 ≤ mrank f := by classical rw [← mrank_matrixRangeProjection, mrank_eq_rank]; exact rank_nonneg _

@[simp] theorem mrank_eq_zero : mrank f = 0 ↔ f = 0 := by
  classical
  have : matrixRangeProjection f = 0 ↔ f = 0 := by simpa using mul_matrixRangeProjection_eq_zero (y := (1 : Matrix ι ι N)) (f := f)
  rw [← mrank_matrixRangeProjection, mrank_eq_rank, rank_eq_zero]; exact this

@[simp] theorem mrank_star (f : Matrix ι κ N) : mrank fᴴ = mrank f := by
  classical
  have key {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι] [DecidableEq κ] {a : Matrix μ ι N} {b : Matrix μ κ N}
      (h : aᴴ * a = 1) (k : bᴴ * b = 1) (f : Matrix ι κ N) : mrank (a * f * bᴴ) = mrank f := by
    have z {κ : Type} [Fintype κ] [DecidableEq κ] {b : Matrix μ κ N} (k : bᴴ * b = 1) (y : Matrix μ κ N) : y * bᴴ = 0 ↔ y = 0 :=
      ⟨fun e => by simpa [Matrix.mul_assoc, k] using congrArg (· * b) e, by simp +contextual⟩
    have p : IsStarProjection (a * matrixRangeProjection f * aᴴ) :=
      ⟨by simp only [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, h, Matrix.one_mul, ← Matrix.mul_assoc (matrixRangeProjection f) (matrixRangeProjection f), (isProj_matrixRangeProjection f).1.eq],
        by simp [IsSelfAdjoint, star_eq_conjTranspose, Matrix.mul_assoc]⟩
    rw [mrank, matrixRangeProjection_congr (g := a * matrixRangeProjection f * aᴴ) (by simp [← Matrix.mul_assoc, z h, z k, mul_matrixRangeProjection_eq_zero]), matrixRangeProjection_proj p, mτ_comm,
      ← Matrix.mul_assoc, h, Matrix.one_mul, mrank]
  have a : (fromRows 1 0 : Matrix (ι ⊕ κ) ι N)ᴴ * (fromRows 1 0 : Matrix (ι ⊕ κ) ι N) = 1 := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  have b : (fromRows 0 1 : Matrix (ι ⊕ κ) κ N)ᴴ * (fromRows 0 1 : Matrix (ι ⊕ κ) κ N) = 1 := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  have s (f : Matrix (ι ⊕ κ) (ι ⊕ κ) N) : mrank fᴴ = mrank f := by rw [mrank_eq_rank, mrank_eq_rank]; exact rank_star (CStarMatrix.ofMatrix f)
  rw [← key a b f, ← key b a, ← s]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem mrank_sub_proj [DecidableEq ι] (h : matrixRangeProjection f * g = g) : mrank ((1 - matrixRangeProjection g) * f) = mrank f - mrank g := by
  have e : matrixRangeProjection g * matrixRangeProjection f = matrixRangeProjection g := by simpa using congrArg (·ᴴ) (mul_matrixRangeProjection_eq.2 h)
  rw [← mrank_mul_matrixRangeProjection, sub_mul, one_mul, e, mrank_proj ((isProj_matrixRangeProjection g).sub_of_mul_eq_left (isProj_matrixRangeProjection f) e)]; simp [mrank]

theorem mrank_mono (h : matrixRangeProjection f * g = g) : mrank g ≤ mrank f := by classical exact sub_nonneg.1 (mrank_sub_proj h ▸ mrank_nonneg _)
theorem mrank_mul_le_left (f : Matrix ι κ N) (g : Matrix κ μ N) : mrank (f * g) ≤ mrank f := mrank_mono (by simp [← Matrix.mul_assoc])

theorem mrank_mul_le_right (f : Matrix ι κ N) (g : Matrix κ μ N) : mrank (f * g) ≤ mrank g := by
  simpa only [← conjTranspose_mul, mrank_star] using mrank_mul_le_left gᴴ fᴴ

theorem mrank_exact [DecidableEq κ] (g : Matrix μ ι N) (f : Matrix ι κ N) : mrank (f * (1 - matrixRangeProjection (g * f)ᴴ)) = mrank f - mrank (g * f) := by
  rw [← mrank_star, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, star_matrixRangeProjection, mrank_sub_proj (by simp [← Matrix.mul_assoc]), mrank_star, mrank_star]

end RankOneMERigidity.Lib.Dim
