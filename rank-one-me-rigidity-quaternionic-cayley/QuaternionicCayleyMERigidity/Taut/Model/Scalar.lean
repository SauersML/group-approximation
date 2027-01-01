/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The scalars of the hyperbolic spaces: real numbers, complex numbers, quaternions

The three scalar rings are treated at once. `IsHypScalar K` says that `K` is a finite dimensional
real division ring with an involution such that `star a * a = ‖a‖ ^ 2`. By a theorem of Frobenius
there are no others than the three; this is not used.

`V K n` is the space of columns of length `n` over `K`. The scalars act on it from the right
(`rmul`), and `hdot x y = ∑ i, star (x i) * y i` is the product with values in `K`. Its real part is
the real inner product of `V K n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open scoped RealInnerProductSpace Quaternion

namespace QuaternionicCayleyMERigidity.Lib.Taut

/-- The real numbers, the complex numbers and the quaternions, described by what they have in
common: a real division ring of finite dimension with an involution and `star a * a = ‖a‖ ^ 2`. -/
class IsHypScalar (K : Type*) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] : Prop
    extends IsScalarTower ℝ K K, SMulCommClass ℝ K K, StarModule ℝ K, Module.Finite ℝ K where
  star_mul_self_eq : ∀ a : K, star a * a = (‖a‖ ^ 2) • (1 : K)

instance : IsHypScalar ℝ where
  star_mul_self_eq a := by simp [sq]

instance : IsHypScalar ℂ where
  star_mul_self_eq a := by
    rw [Complex.star_def, Complex.conj_mul', Complex.real_smul, mul_one]
    push_cast
    rfl

instance : IsHypScalar ℍ[ℝ] where
  star_smul r a := by
    rw [star_trivial r]
    exact Quaternion.star_smul r a
  star_mul_self_eq a := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq,
      ← Quaternion.coe_mul_eq_smul, mul_one]

section Scalar

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]

theorem smul_one_injective : Function.Injective fun r : ℝ => r • (1 : K) :=
  smul_left_injective ℝ one_ne_zero

theorem norm_star_eq (a : K) : ‖star a‖ = ‖a‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have h := congrArg norm (IsHypScalar.star_mul_self_eq a)
    rw [norm_mul, norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by positivity), sq] at h
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 ha) h

instance (priority := 100) : NormedStarGroup K := ⟨fun a => (norm_star_eq a).le⟩

theorem mul_star_self_eq (a : K) : a * star a = (‖a‖ ^ 2) • (1 : K) := by
  have h := IsHypScalar.star_mul_self_eq (star a)
  rwa [star_star, norm_star_eq] at h

/-- The real inner product of `K` is the real part of `star a * b`. -/
theorem star_mul_add_star_mul (a b : K) :
    star a * b + star b * a = (2 * ⟪a, b⟫) • (1 : K) := by
  have h := IsHypScalar.star_mul_self_eq (a + b)
  have h' : star a * b + star b * a =
      star (a + b) * (a + b) - star a * a - star b * b := by
    rw [star_add, add_mul, mul_add, mul_add]
    abel
  rw [h', h, IsHypScalar.star_mul_self_eq a, IsHypScalar.star_mul_self_eq b, norm_add_sq_real]
  module

/-- The real part of `a` is `⟪1, a⟫`. -/
theorem add_star_eq (a : K) : a + star a = (2 * ⟪(1 : K), a⟫) • (1 : K) := by
  have h := star_mul_add_star_mul (1 : K) a
  rwa [star_one, one_mul, mul_one] at h

theorem inner_one_star_mul (a b : K) : ⟪(1 : K), star a * b⟫ = ⟪a, b⟫ := by
  have h := add_star_eq (star a * b)
  rw [star_mul, star_star, star_mul_add_star_mul a b] at h
  have h' := smul_one_injective (K := K) h
  linarith

theorem inner_one_star (a : K) : ⟪(1 : K), star a⟫ = ⟪(1 : K), a⟫ := by
  have h := inner_one_star_mul a 1
  rw [mul_one] at h
  rw [h, real_inner_comm]

theorem abs_inner_one_le (a : K) : |⟪(1 : K), a⟫| ≤ ‖a‖ := by
  have h := abs_real_inner_le_norm (1 : K) a
  rwa [norm_one, one_mul] at h

theorem norm_one_sub_sq (a : K) : ‖1 - a‖ ^ 2 = 1 - 2 * ⟪(1 : K), a⟫ + ‖a‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_one, one_pow]

theorem one_sub_norm_le (a : K) : 1 - ‖a‖ ≤ ‖1 - a‖ := by
  have h := norm_sub_norm_le (1 : K) a
  rwa [norm_one] at h

theorem norm_one_sub_le (a : K) : ‖1 - a‖ ≤ 1 + ‖a‖ := by
  have h := norm_sub_le (1 : K) a
  rwa [norm_one] at h

theorem one_sub_ne_zero {a : K} (ha : ‖a‖ < 1) : 1 - a ≠ 0 := by
  have h := one_sub_norm_le a
  exact norm_pos_iff.1 (by linarith)

end Scalar

/-- Columns of length `n` over `K`, with the Euclidean norm. -/
abbrev V (K : Type*) (n : ℕ) : Type _ := EuclideanSpace K (Fin n)

section Vectors

variable {K : Type*} [NormedDivisionRing K] {n : ℕ}

/-- Multiplication of a column by a scalar from the right. -/
def rmul (x : V K n) (c : K) : V K n := WithLp.toLp 2 fun i => x i * c

@[simp] theorem rmul_apply (x : V K n) (c : K) (i : Fin n) : rmul x c i = x i * c := rfl

theorem norm_rmul (x : V K n) (c : K) : ‖rmul x c‖ = ‖x‖ * ‖c‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp only [rmul_apply, norm_mul, mul_pow]
  rw [← Finset.sum_mul, Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Real.sqrt_sq (norm_nonneg c)]

@[simp] theorem rmul_one (x : V K n) : rmul x 1 = x := by
  ext i
  simp

theorem rmul_rmul (x : V K n) (c d : K) : rmul (rmul x c) d = rmul x (c * d) := by
  ext i
  simp [mul_assoc]

@[simp] theorem zero_rmul (c : K) : rmul (0 : V K n) c = 0 := by
  ext i
  simp

variable [StarRing K]

/-- The product of two columns with values in `K`, conjugate linear in the first one. -/
def hdot (x y : V K n) : K := ∑ i, star (x i) * y i

theorem star_hdot (x y : V K n) : star (hdot x y) = hdot y x := by
  simp [hdot, star_sum, star_mul]

theorem hdot_add_right (x y z : V K n) : hdot x (y + z) = hdot x y + hdot x z := by
  simp [hdot, mul_add, Finset.sum_add_distrib]

theorem hdot_add_left (x y z : V K n) : hdot (x + y) z = hdot x z + hdot y z := by
  simp [hdot, add_mul, Finset.sum_add_distrib]

theorem hdot_rmul_right (x y : V K n) (c : K) : hdot x (rmul y c) = hdot x y * c := by
  simp [hdot, Finset.sum_mul, mul_assoc]

theorem hdot_rmul_left (x y : V K n) (c : K) : hdot (rmul x c) y = star c * hdot x y := by
  simp [hdot, Finset.mul_sum, mul_assoc]

@[simp] theorem hdot_zero_right (x : V K n) : hdot x 0 = 0 := by simp [hdot]

@[simp] theorem hdot_zero_left (x : V K n) : hdot 0 x = 0 := by simp [hdot]

@[simp] theorem hdot_neg_right (x y : V K n) : hdot x (-y) = -hdot x y := by
  simp [hdot]

@[simp] theorem hdot_neg_left (x y : V K n) : hdot (-x) y = -hdot x y := by
  simp [hdot]

variable [InnerProductSpace ℝ K] [IsHypScalar K]

theorem hdot_smul_right (r : ℝ) (x y : V K n) : hdot x (r • y) = r • hdot x y := by
  simp only [hdot, PiLp.smul_apply, mul_smul_comm, Finset.smul_sum]

theorem hdot_smul_left (r : ℝ) (x y : V K n) : hdot (r • x) y = r • hdot x y := by
  simp only [hdot, PiLp.smul_apply, star_smul, star_trivial, smul_mul_assoc, Finset.smul_sum]

theorem hdot_self (x : V K n) : hdot x x = (‖x‖ ^ 2) • (1 : K) := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => IsHypScalar.star_mul_self_eq (x i)

/-- The real part of `hdot x y` is the real inner product. -/
theorem inner_one_hdot (x y : V K n) : ⟪(1 : K), hdot x y⟫ = ⟪x, y⟫ := by
  rw [hdot, inner_sum, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => inner_one_star_mul (x i) (y i)

/-- The inequality of Cauchy and Schwarz for the product with values in `K`. -/
theorem norm_hdot_le (x y : V K n) : ‖hdot x y‖ ≤ ‖x‖ * ‖y‖ := by
  calc ‖hdot x y‖ ≤ ∑ i, ‖star (x i) * y i‖ := norm_sum_le _ _
    _ = ∑ i, ‖x i‖ * ‖y i‖ := by simp only [norm_mul, norm_star_eq]
    _ ≤ √(∑ i, ‖x i‖ ^ 2) * √(∑ i, ‖y i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = ‖x‖ * ‖y‖ := by rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]

/-- `rmul x` is adjoint to `hdot x`. -/
theorem inner_rmul_left (x y : V K n) (c : K) : ⟪rmul x c, y⟫ = ⟪c, hdot x y⟫ := by
  rw [← inner_one_hdot, hdot_rmul_left, inner_one_star_mul]

theorem abs_inner_le_norm_hdot (x y : V K n) : |⟪x, y⟫| ≤ ‖hdot x y‖ := by
  rw [← inner_one_hdot]
  exact abs_inner_one_le _

/-- The real dimension of `K ^ n`. -/
theorem finrank_V : Module.finrank ℝ (V K n) = n * Module.finrank ℝ K := by
  rw [(WithLp.linearEquiv 2 ℝ (Fin n → K)).finrank_eq, Module.finrank_pi_fintype]
  simp

end Vectors

end QuaternionicCayleyMERigidity.Lib.Taut
