/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Model.Scalar
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.Group.Subgroup.Actions

/-!
# The group of the hyperbolic form and its action on the closed unit ball

On columns of length `n + 1` over `K` there is the form
`form X Y = star (X 0) * Y 0 - ∑ i, star (X (i + 1)) * Y (i + 1)`. The group `hypGroup K n` consists
of the invertible matrices that preserve it: `O(n,1)`, `U(n,1)` or `Sp(n,1)`. A point `x` of the
closed unit ball of `K ^ n` stands for the line through `lift x = (1, x)`, and `g` acts by
`frac g x = (c + d x) * (a + b x)⁻¹`, where `a, b, c, d` are the blocks of `g`.

The formula `one_sub_hdot_frac` contains everything that is needed later: the distance, the Busemann
functions and the volume are built from `1 - hdot x y`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open scoped RealInnerProductSpace Matrix

namespace QuaternionicCayleyMERigidity.Lib.Taut

section Form

variable {K : Type*} [NormedDivisionRing K] {n : ℕ}

/-- The column `(1, x)`. -/
def lift (x : V K n) : Fin (n + 1) → K := Fin.cons 1 fun i => x i

@[simp] theorem lift_zero (x : V K n) : lift x 0 = 1 := rfl

@[simp] theorem lift_succ (x : V K n) (i : Fin n) : lift x i.succ = x i := rfl

theorem lift_ne_zero (x : V K n) : lift x ≠ 0 := fun h => by
  have h0 := congrFun h 0
  simp at h0

/-- The point of `K ^ n` on the line through `X`. -/
noncomputable def proj (X : Fin (n + 1) → K) : V K n :=
  WithLp.toLp 2 fun i => X i.succ * (X 0)⁻¹

@[simp] theorem proj_apply (X : Fin (n + 1) → K) (i : Fin n) :
    proj X i = X i.succ * (X 0)⁻¹ := rfl

@[simp] theorem proj_lift (x : V K n) : proj (lift x) = x := by
  ext i
  simp

/-- Multiplication of a column of length `n + 1` by a scalar from the right. -/
def colMul (X : Fin (n + 1) → K) (c : K) : Fin (n + 1) → K := fun i => X i * c

@[simp] theorem colMul_apply (X : Fin (n + 1) → K) (c : K) (i : Fin (n + 1)) :
    colMul X c i = X i * c := rfl

theorem proj_colMul (X : Fin (n + 1) → K) {c : K} (hc : c ≠ 0) :
    proj (colMul X c) = proj X := by
  ext i
  simp only [proj_apply, colMul_apply, mul_inv_rev]
  rw [mul_assoc, ← mul_assoc c, mul_inv_cancel₀ hc, one_mul]

theorem colMul_lift_proj (X : Fin (n + 1) → K) (h : X 0 ≠ 0) :
    colMul (lift (proj X)) (X 0) = X := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [mul_assoc, inv_mul_cancel₀ h]

theorem mulVec_colMul (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (X : Fin (n + 1) → K) (c : K) :
    A *ᵥ colMul X c = colMul (A *ᵥ X) c := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

variable [StarRing K]

/-- The hyperbolic form on columns of length `n + 1`. -/
def form (X Y : Fin (n + 1) → K) : K :=
  star (X 0) * Y 0 - ∑ i : Fin n, star (X i.succ) * Y i.succ

theorem form_lift (x y : V K n) : form (lift x) (lift y) = 1 - hdot x y := by
  simp [form, hdot]

theorem form_colMul (X Y : Fin (n + 1) → K) (c d : K) :
    form (colMul X c) (colMul Y d) = star c * form X Y * d := by
  simp only [form, colMul_apply, star_mul, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]

variable (K n) in
/-- `O(n,1)`, `U(n,1)` or `Sp(n,1)`: the invertible matrices that preserve the hyperbolic form. -/
def hypGroup : Subgroup (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ where
  carrier := {g | ∀ X Y, form (g.1 *ᵥ X) (g.1 *ᵥ Y) = form X Y}
  one_mem' X Y := by simp
  mul_mem' {g h} hg hh X Y := by
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg, hh]
  inv_mem' {g} hg X Y := by
    rw [← hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec,
      Matrix.one_mulVec]

theorem form_mulVec (g : hypGroup K n) (X Y : Fin (n + 1) → K) :
    form (g.1.1 *ᵥ X) (g.1.1 *ᵥ Y) = form X Y := g.2 X Y

/-- The denominator `a + b x` of the action. -/
def den (g : hypGroup K n) (x : V K n) : K := (g.1.1 *ᵥ lift x) 0

/-- The action by fractional maps, `x ↦ (c + d x) * (a + b x)⁻¹`, on all of `K ^ n` (without meaning
where the denominator is `0`). -/
noncomputable def frac (g : hypGroup K n) (x : V K n) : V K n := proj (g.1.1 *ᵥ lift x)

theorem mulVec_lift_ne_zero (g : hypGroup K n) (x : V K n) : g.1.1 *ᵥ lift x ≠ 0 := fun h => by
  apply lift_ne_zero x
  have h' : g.1⁻¹.1 *ᵥ (g.1.1 *ᵥ lift x) = lift x := by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  rw [← h', h, Matrix.mulVec_zero]

@[simp] theorem frac_one (x : V K n) : frac (1 : hypGroup K n) x = x := by
  simp [frac]

@[simp] theorem den_one (x : V K n) : den (1 : hypGroup K n) x = 1 := by
  simp [den]

end Form

section Action

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

theorem form_self (X : Fin (n + 1) → K) :
    form X X = (‖X 0‖ ^ 2 - ∑ i : Fin n, ‖X i.succ‖ ^ 2) • (1 : K) := by
  rw [form, IsHypScalar.star_mul_self_eq, sub_smul, Finset.sum_smul]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => IsHypScalar.star_mul_self_eq _)

theorem sq_mulVec (g : hypGroup K n) (X : Fin (n + 1) → K) :
    ‖(g.1.1 *ᵥ X) 0‖ ^ 2 - ∑ i : Fin n, ‖(g.1.1 *ᵥ X) i.succ‖ ^ 2 =
      ‖X 0‖ ^ 2 - ∑ i : Fin n, ‖X i.succ‖ ^ 2 := by
  have h := form_mulVec g X X
  rw [form_self, form_self] at h
  exact smul_one_injective (K := K) h

theorem den_ne_zero (g : hypGroup K n) {x : V K n} (hx : ‖x‖ ≤ 1) : den g x ≠ 0 := by
  intro h
  have h1 := sq_mulVec g (lift x)
  have h2 : (g.1.1 *ᵥ lift x) 0 = 0 := h
  have h3 : ∑ i : Fin n, ‖lift x i.succ‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  have h4 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
  rw [h2, h3, lift_zero, norm_zero, norm_one] at h1
  have h5 : ∑ i : Fin n, ‖(g.1.1 *ᵥ lift x) i.succ‖ ^ 2 = 0 :=
    le_antisymm (by nlinarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at h5
  apply mulVec_lift_ne_zero g x
  funext i
  refine Fin.cases h2 (fun j => ?_) i
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h5 j (Finset.mem_univ j)))

theorem mulVec_lift (g : hypGroup K n) {x : V K n} (hx : ‖x‖ ≤ 1) :
    g.1.1 *ᵥ lift x = colMul (lift (frac g x)) (den g x) :=
  (colMul_lift_proj _ (den_ne_zero g hx)).symm

/-- The formula behind everything: how `1 - hdot x y` changes under the group. -/
theorem one_sub_hdot_frac (g : hypGroup K n) {x y : V K n} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    star (den g x) * (1 - hdot (frac g x) (frac g y)) * den g y = 1 - hdot x y := by
  rw [← form_lift, ← form_colMul, ← mulVec_lift g hx, ← mulVec_lift g hy, form_mulVec, form_lift]

theorem norm_one_sub_hdot_frac (g : hypGroup K n) {x y : V K n} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖den g x‖ * ‖1 - hdot (frac g x) (frac g y)‖ * ‖den g y‖ = ‖1 - hdot x y‖ := by
  rw [← one_sub_hdot_frac g hx hy, norm_mul, norm_mul, norm_star_eq]

theorem one_sub_norm_sq_frac (g : hypGroup K n) {x : V K n} (hx : ‖x‖ ≤ 1) :
    ‖den g x‖ ^ 2 * (1 - ‖frac g x‖ ^ 2) = 1 - ‖x‖ ^ 2 := by
  have h := one_sub_hdot_frac g hx hx
  have h1 : ∀ z : V K n, 1 - hdot z z = (1 - ‖z‖ ^ 2) • (1 : K) := fun z => by
    rw [hdot_self, sub_smul, one_smul]
  rw [h1, h1, mul_smul_comm, mul_one, smul_mul_assoc, IsHypScalar.star_mul_self_eq, smul_smul] at h
  have h2 := smul_one_injective (K := K) h
  rw [mul_comm]
  exact h2

theorem norm_frac_lt (g : hypGroup K n) {x : V K n} (hx : ‖x‖ < 1) : ‖frac g x‖ < 1 := by
  have h := one_sub_norm_sq_frac g hx.le
  have h1 : 0 < ‖den g x‖ ^ 2 := by
    have := norm_pos_iff.2 (den_ne_zero g hx.le)
    positivity
  have h2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h3 : 0 < 1 - ‖frac g x‖ ^ 2 := by
    rw [← h] at h2
    exact (pos_iff_pos_of_mul_pos h2).1 h1
  nlinarith [norm_nonneg (frac g x)]

theorem norm_frac_eq (g : hypGroup K n) {x : V K n} (hx : ‖x‖ = 1) : ‖frac g x‖ = 1 := by
  have h := one_sub_norm_sq_frac g hx.le
  have h1 : ‖den g x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (den_ne_zero g hx.le))
  rw [hx, one_pow, sub_self] at h
  have h2 : 1 - ‖frac g x‖ ^ 2 = 0 := (mul_eq_zero.1 h).resolve_left h1
  have h3 : ‖frac g x‖ ^ 2 = 1 := by linarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3

theorem norm_frac_le (g : hypGroup K n) {x : V K n} (hx : ‖x‖ ≤ 1) : ‖frac g x‖ ≤ 1 := by
  rcases hx.lt_or_eq with h | h
  · exact (norm_frac_lt g h).le
  · exact (norm_frac_eq g h).le

theorem den_mul (g h : hypGroup K n) {x : V K n} (hx : ‖x‖ ≤ 1) :
    den (g * h) x = den g (frac h x) * den h x := by
  have h1 : (g * h).1.1 *ᵥ lift x = colMul (g.1.1 *ᵥ lift (frac h x)) (den h x) := by
    rw [← mulVec_colMul, ← mulVec_lift h hx, Matrix.mulVec_mulVec]
    rfl
  rw [den, h1]
  rfl

theorem frac_mul (g h : hypGroup K n) {x : V K n} (hx : ‖x‖ ≤ 1) :
    frac (g * h) x = frac g (frac h x) := by
  have h1 : (g * h).1.1 *ᵥ lift x = colMul (g.1.1 *ᵥ lift (frac h x)) (den h x) := by
    rw [← mulVec_colMul, ← mulVec_lift h hx, Matrix.mulVec_mulVec]
    rfl
  rw [frac, h1, proj_colMul _ (den_ne_zero h hx)]
  rfl

end Action

end QuaternionicCayleyMERigidity.Lib.Taut
