/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

set_option autoImplicit false

/-!
# Products of vectors that multiply the norms

`W` and `V` are Euclidean spaces with a bilinear product `mul k v` in `V`, for `k` in `W` and `v` in
`V`, such that `‖mul k v‖ = ‖k‖ ‖v‖`, with a unit vector `one` of `W` that acts as the identity. The
adjoint product `star x y` in `W`, with `⟪star x y, k⟫ = ⟪mul k x, y⟫`, also multiplies the norms.
For octonions, `W = V = ℝ^8`, and `star x y` is the product of `y` and the conjugate of `x`.

No associative law is assumed. All that is used of the octonions follows from the two rules for the
norms (A. Hurwitz, 1898).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane

/-- A bilinear product with a unit that multiplies the norms, together with its adjoint product. -/
structure Comp (W V : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- the product -/
  mul : W →L[ℝ] V →L[ℝ] V
  /-- the adjoint product -/
  star : V →L[ℝ] V →L[ℝ] W
  /-- the unit -/
  one : W
  norm_one : ‖one‖ = 1
  one_mul : ∀ v, mul one v = v
  norm_mul : ∀ k v, ‖mul k v‖ = ‖k‖ * ‖v‖
  inner_star : ∀ x y k, ⟪star x y, k⟫ = ⟪mul k x, y⟫
  norm_star : ∀ x y, ‖star x y‖ = ‖x‖ * ‖y‖

namespace Comp

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : Comp W V)

theorem inner_one_one : ⟪A.one, A.one⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, A.norm_one, one_pow]

theorem mul_add_fst (k k' : W) (v : V) : A.mul (k + k') v = A.mul k v + A.mul k' v :=
  congrArg (fun f : V →L[ℝ] V => f v) (map_add A.mul k k')

theorem mul_smul_fst (r : ℝ) (k : W) (v : V) : A.mul (r • k) v = r • A.mul k v :=
  congrArg (fun f : V →L[ℝ] V => f v) (map_smul A.mul r k)

theorem star_add_fst (x x' y : V) : A.star (x + x') y = A.star x y + A.star x' y :=
  congrArg (fun f : V →L[ℝ] W => f y) (map_add A.star x x')

theorem star_smul_fst (r : ℝ) (x y : V) : A.star (r • x) y = r • A.star x y :=
  congrArg (fun f : V →L[ℝ] W => f y) (map_smul A.star r x)

theorem inner_mul_left (k : W) (v v' : V) :
    ⟪A.mul k v, A.mul k v'⟫ = ‖k‖ ^ 2 * ⟪v, v'⟫ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (A.mul k v),
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two v, ← map_add,
    A.norm_mul, A.norm_mul, A.norm_mul]
  ring

theorem inner_mul_right (k k' : W) (v : V) :
    ⟪A.mul k v, A.mul k' v⟫ = ⟪k, k'⟫ * ‖v‖ ^ 2 := by
  have h : A.mul k v + A.mul k' v = A.mul (k + k') v := (A.mul_add_fst k k' v).symm
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (A.mul k v),
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two k, h,
    A.norm_mul, A.norm_mul, A.norm_mul]
  ring

theorem inner_mul_add (k k' : W) (v v' : V) :
    ⟪A.mul k v, A.mul k' v'⟫ + ⟪A.mul k' v, A.mul k v'⟫ = 2 * ⟪k, k'⟫ * ⟪v, v'⟫ := by
  have h := A.inner_mul_left (k + k') v v'
  have h1 := A.inner_mul_left k v v'
  have h2 := A.inner_mul_left k' v v'
  rw [A.mul_add_fst, A.mul_add_fst, inner_add_left, inner_add_right, inner_add_right,
    norm_add_sq_real] at h
  linear_combination h - h1 - h2

theorem inner_mul_self (k : W) (v : V) : ⟪A.mul k v, v⟫ = ⟪k, A.one⟫ * ‖v‖ ^ 2 := by
  have h := A.inner_mul_right k A.one v
  rwa [A.one_mul] at h

/-! ### Conjugation -/

/-- The conjugate of `k`: the reflection that fixes `one`. -/
def conj (k : W) : W := (2 * ⟪k, A.one⟫) • A.one - k

theorem conj_add (k k' : W) : A.conj (k + k') = A.conj k + A.conj k' := by
  simp only [conj, inner_add_left]
  module

theorem conj_sub (k k' : W) : A.conj (k - k') = A.conj k - A.conj k' := by
  simp only [conj, inner_sub_left]
  module

theorem conj_smul (r : ℝ) (k : W) : A.conj (r • k) = r • A.conj k := by
  simp only [conj, real_inner_smul_left]
  module

theorem conj_one : A.conj A.one = A.one := by
  rw [conj, A.inner_one_one]
  module

theorem inner_conj_one (k : W) : ⟪A.conj k, A.one⟫ = ⟪k, A.one⟫ := by
  rw [conj, inner_sub_left, real_inner_smul_left, A.inner_one_one]
  ring

theorem conj_conj (k : W) : A.conj (A.conj k) = k := by
  have h := A.inner_conj_one k
  rw [conj, h, conj]
  module

theorem inner_conj_left (k k' : W) : ⟪A.conj k, k'⟫ = ⟪k, A.conj k'⟫ := by
  rw [conj, conj, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm k' A.one]
  ring

theorem inner_conj_eq (k k' : W) :
    ⟪A.conj k, k'⟫ = 2 * ⟪k, A.one⟫ * ⟪k', A.one⟫ - ⟪k, k'⟫ := by
  rw [conj, inner_sub_left, real_inner_smul_left, real_inner_comm k' A.one]

theorem norm_conj_sq (k : W) : ‖A.conj k‖ ^ 2 = ‖k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, A.inner_conj_left, A.conj_conj, real_inner_self_eq_norm_sq]

theorem inner_mul_conj (k : W) (v v' : V) : ⟪A.mul k v, v'⟫ = ⟪v, A.mul (A.conj k) v'⟫ := by
  have h := A.inner_mul_add k A.one v v'
  rw [A.one_mul, A.one_mul] at h
  have e : A.mul (A.conj k) v' = (2 * ⟪k, A.one⟫) • v' - A.mul k v' := by
    rw [conj, map_sub, map_smul]
    change (2 * ⟪k, A.one⟫) • A.mul A.one v' - A.mul k v' = _
    rw [A.one_mul]
  rw [e, inner_sub_right, real_inner_smul_right]
  linear_combination h

theorem mul_conj_mul (k : W) (v : V) : A.mul (A.conj k) (A.mul k v) = ‖k‖ ^ 2 • v := by
  refine ext_inner_right ℝ fun w => ?_
  rw [A.inner_mul_conj, A.conj_conj, A.inner_mul_left, real_inner_smul_left]

theorem mul_mul_conj (k : W) (v : V) : A.mul k (A.mul (A.conj k) v) = ‖k‖ ^ 2 • v := by
  have h := A.mul_conj_mul (A.conj k) v
  rwa [A.conj_conj, A.norm_conj_sq] at h

/-! ### The adjoint product -/

theorem conj_star (x y : V) : A.conj (A.star x y) = A.star y x := by
  refine ext_inner_right ℝ fun k => ?_
  rw [A.inner_conj_left, A.inner_star, A.inner_star, A.inner_mul_conj, A.conj_conj,
    real_inner_comm]

theorem star_self (x : V) : A.star x x = ‖x‖ ^ 2 • A.one := by
  refine ext_inner_right ℝ fun k => ?_
  rw [A.inner_star, A.inner_mul_self, real_inner_smul_left, real_inner_comm k A.one]
  ring

theorem inner_star_one (x y : V) : ⟪A.star x y, A.one⟫ = ⟪x, y⟫ := by
  rw [A.inner_star, A.one_mul]

end Comp

end QuaternionicCayleyMERigidity.Lib.Taut.Plane
